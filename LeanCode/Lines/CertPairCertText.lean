module

public meta import Tammes.MainBlkText
public import Tammes.MainBlkText
public import Lines.CertPairPathK

/-! # Paired certificates as compressed data

`pair_certs C T PT "…"` reads a text (deflate, base 64) with several blocks, one block for a map with a tree of certificates. The block number `k` declares the certificate `ck : Cert C T PT Exk`
(see Lines/CertPairHeadK.lean) and its parts: the code `Fk` of the map, the edges `ELk`, the numbers of the sides `SDk`, the numerals `Pk`, the symmetries `AUk`, all these together `Mk : MapC C`, the exits `Exk`; a
large tree is cut into parts, one kernel evaluation (`hrk_j`) for each part `j`. If no block has exits, `certs` is the list of all certificates.

`pair_certs_paths C T cn cd "…"`: the same with path rows (`c0 = cn / cd`); before each block the text has the paths of the map (labels and constant). `pk : CertP C T cn cd Exk` contains `ck` and the paths.

This program only writes numerals and asks the kernel; it is not trusted. -/

public meta section
open Lean Elab Command

namespace Lines.Pair.CertText
open Tammes.Text (num declare listE)
open Tammes.CertK.Blk.Text (nat unzig fits raw)

def ln : Name := `Lines.Pair
def rs : Name := `Tammes.CertK.Row
def natL (a : Array Nat) : Expr := listE (mkConst ``Nat) (a.map nat)
def natE : Expr := mkConst ``Nat
def pairT : Expr := mkApp2 (mkConst ``Prod [0, 0]) natE natE
def pairE (a b : Nat) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) natE natE (nat a) (nat b)
def pairL (a : Array (Nat × Nat)) : Expr := listE pairT (a.map fun p => pairE p.1 p.2)
def listT (t : Expr) : Expr := mkApp (mkConst ``List [0]) t
def sum (l c : Nat) (f : Nat → Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:c] do s := s ||| f (c - 1 - i) <<< (l * (c - 1 - i))
  return s
/-- the theorem `x : e = true`, checked by the kernel; the time is printed if the option is set -/
def thmB (x : String) (e : Expr) (time : Bool) : CommandElabM Unit := do
  let n := (← getCurrNamespace) ++ Name.mkSimple x
  let t ← IO.monoMsNow
  liftCoreM <| addDecl <| .thmDecl { name := n, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``Bool.true), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true) }
  if time then logInfo m!"{x}: {(← IO.monoMsNow) - t} ms"

register_option pairs.time : Bool := { defValue := false, descr := "print the time of every kernel check" }

/-- the tree at the position `p` with the next row `r`, the box `X` and the exits: (tree, position, row, exits with their boxes) -/
partial def tree (g : Nat → Nat) (E : Nat) (im : Nat → Nat → Nat) (rows : Array Expr) (p r : Nat) (X : Array Nat) (L : Array (Nat × Array Nat)) : Expr × Nat × Nat × Array (Nat × Array Nat) :=
  let ty := ln ++ `Tr
  match g p with
  | 0 => (mkApp (mkConst (ty ++ `X)) rows[r]!, p + 1, r + 1, L)
  | 1 =>
    let e := g (p + 1); let s := g (p + 2); let cut := g (p + 3) + 256 * g (p + 4); let k := g (p + 5)
    let J := ((List.range k).map fun i => g (p + 6 + i)).toArray
    let f := X[e]!
    let lo := f % 4096 + 4096 * cut; let hi := cut + 4096 * (f / 4096)
    let A := X.set! e (if s == 1 then hi else lo)
    let r1 := if s == 1 then lo else hi
    let O := J.foldl (fun (Y : Array Nat) j => Y.set! (im j e) r1) (X.set! e r1)
    let (a, p1, r1, L) := tree g E im rows (p + 6 + k) r A L
    let (o, p2, r2, L) := tree g E im rows p1 r1 O L
    (mkAppN (mkConst (ty ++ `S)) #[nat e, nat s, nat cut, natL J, a, o], p2, r2, L)
  | _ => let i := g (p + 1) + 256 * g (p + 2); (mkApp (mkConst (ty ++ `L)) (nat i), p + 3, r, L.push (i, X))

/-- the theorem `x : a = b` by reflexivity -/
def thmE (x : String) (ty a b : Expr) : CommandElabM Unit := do
  liftCoreM <| addDecl <| .thmDecl { name := (← getCurrNamespace) ++ Name.mkSimple x, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) ty a b, value := mkApp2 (mkConst ``Eq.refl [1]) ty a }

/-- the declarations of all blocks; `PT`: the path rows, or `cp = (cn, cd)`: the text has the paths of every map -/
def certsCmd (C T : Ident) (PT : Option Ident) (cp : Nat × Nat) (t : String) : CommandElabM Unit := do
  let time := pairs.time.get (← getOptions)
  let B := raw t
  let g (i : Nat) : Nat := (B.get! i).toNat
  let tC ← liftTermElabM <| Term.elabTerm C none
  let tT ← liftTermElabM <| Term.elabTerm T none
  let tP0 ← match PT with
    | some x => liftTermElabM <| Term.elabTerm x none
    | none => pure (mkConst ``Nat)
  let ns ← getCurrNamespace
  let c (x : String) (k : Nat) : Expr := mkConst (ns ++ Name.mkSimple s!"{x}{k}")
  let trip := mkApp2 (mkConst ``Prod [0, 0]) natE pairT
  let cf (x : Name) : Expr := mkApp (mkConst (ln ++ `Cq ++ x)) tC
  let mut p := 0
  let mut k := 0
  let mut ex := false
  while p < B.size do
    -- the paths: number; for each path the number of the labels, the labels, the constant (2 bytes)
    let mut ps : Array (Array Nat × Nat) := #[]
    if PT.isNone then
      let m := g p
      p := p + 1
      for _ in [0:m] do
        let l := g p
        ps := ps.push (((List.range l).toArray.map fun i => g (p + 1 + i)), g (p + 1 + l) + 256 * g (p + 2 + l))
        p := p + 3 + l
    let tP := if PT.isNone then c "PT" k else tP0
    -- the map
    let n := g p; let E := g (p + 1); let H := 2 * n - 2
    let f := p + 2
    declare natE s!"F{k}" (nat (sum 6 (3 * H) fun i => g (f + i)))
    let e0 := f + 3 * H
    let ed := ((List.range E).map fun e => (g (e0 + 2 * e), g (e0 + 2 * e + 1))).toArray
    declare (listT pairT) s!"EL{k}" (pairL ed)
    let nA := g (e0 + 2 * E)
    let a0 := e0 + 2 * E + 1
    let au := ((List.range nA).map fun j => (sum 8 n fun i => g (a0 + j * (n + E) + i), sum 8 E fun i => g (a0 + j * (n + E) + n + i))).toArray
    declare (listT pairT) s!"AU{k}" (pairL au)
    p := a0 + nA * (n + E)
    -- the numerals
    let id (x u : Nat) : Nat × Nat :=
      let a := x % n; let b := u % n; let z := if (x < n) == (u < n) then 0 else n
      let e := if a < b then (a, b + z) else (b, a + z)
      let s := if a < b then (if x < n then 0 else 1) else (if u < n then 1 else 0)
      ((ed.idxOf? e).getD 0, s)
    if PT.isNone then
      let rows := ps.map fun (l, b) => Id.run do
        let mut K := 0
        for i in [0:l.size] do
          let u := if i + 1 < l.size then l[i + 1]! else (if l[0]! < n then l[0]! + n else l[0]! - n)
          K := K + 2 ^ (20 * (id l[i]! u).1)
        return mkApp4 (mkConst ``Prod.mk [0, 0]) natE pairT (nat K) (pairE b 1)
      declare (listT trip) s!"PT{k}" (listE trip rows)
      declare (listT (listT natE)) s!"LP{k}" (listE (listT natE) (ps.map fun q => natL q.1))
    let S := (List.range H).toArray.map fun j =>
      let x := g (f + 3 * j); let y := g (f + 3 * j + 1); let z := g (f + 3 * j + 2)
      #[id x y, id y z, id z x]
    let nm (s : Nat × Nat) : Nat := s.1 + E * s.2
    declare (listT trip) s!"SD{k}" (listE trip (S.map fun s => mkApp4 (mkConst ``Prod.mk [0, 0]) natE pairT (nat (nm s[0]!)) (pairE (nm s[1]!) (nm s[2]!))))
    let G := (List.range H).toArray.map fun j =>
      let s := S[j]!
      mkAppN (mkConst (ln ++ `Fq ++ `mk)) (s.map (fun s => nat (20 * s.1)) ++ s.map (fun s => nat (20 * nm s)) ++ s.map (fun s => nat (64 + 24 * s.1)) ++ #[nat (48 * j)])
    let mu := (List.range n).toArray.map fun u => sum 20 E fun i => (if ed[i]!.1 == u then 1 else 0) + (if ed[i]!.2 % n == u then 1 else 0)
    declare (listT natE) s!"MU{k}" (natL mu)
    let ty := mkConst (ln ++ `Mq)
    declare ty s!"P{k}" (mkAppN (mkConst (ln ++ `Mq ++ `mk)) #[listE (mkConst (ln ++ `Fq)) G, c "MU" k, nat (sum 20 E fun _ => 1), nat (sum 20 E fun i => 64 + 24 * i), nat (sum 48 H fun _ => 2 ^ 35 - 1),
      nat (sum 20 n fun _ => 32767), nat (1 + 2 ^ (20 * E)), nat (20 * E), nat E, nat H, nat n])
    thmE s!"hP{k}" ty (c "P" k) (mkApp3 (mkConst (ln ++ `Cq ++ `P)) tC (mkApp3 (mkConst (ln ++ `mkGS)) (cf `E) (nat 0) (c "SD" k)) (c "MU" k))
    thmB s!"hd{k}" (mkAppN (mkConst (ln ++ `headF)) #[tC, c "F" k, c "EL" k, c "SD" k, c "MU" k]) time
    thmB s!"hA{k}" (mkAppN (mkConst (ln ++ `autsF)) #[cf `n, c "F" k, c "EL" k, c "AU" k]) (time && nA != 0)
    let tM := mkApp (mkConst (ln ++ `MapC)) tC
    let rfl (a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) natE a
    declare tM s!"M{k}" (mkAppN (mkConst (ln ++ `MapC ++ `mk)) #[tC, c "F" k, c "EL" k, c "SD" k, c "MU" k, c "P" k, c "AU" k, nat E, nat nA, c "hP" k, c "hd" k, c "hA" k, rfl (nat E), rfl (nat nA)])
    -- the exits
    let nL := g p
    let pL := p + 1
    if nL != 0 then ex := true
    declare (listT natE) s!"Ex{k}" (natL ((List.range nL).toArray.map fun i => num B (pL + 3 * E * i) (pL + 3 * E * (i + 1))))
    p := pL + 3 * E * nL
    let np := g p + 256 * g (p + 1)
    p := p + 2
    -- the rows
    let R := num B p (p + 3); let nq := g (p + 3); let len := num B (p + 4) (p + 8); let pt := p + 8
    let pw := pt + len
    let p0 := pw + 2 * n * R; let pn := p0 + 3 * E * R; let pq := pn + 2 * E * R; let pb := pq + 2 * E * R; let pa := pb + 2 * E * R; let pm := pa + 3 * E * R; let pk := pm + 5 * H * R
    let pp := pk + H * R
    let col (o c pl r c' : Nat) : Nat := Id.run do
      let mut v := 0
      for i in [0:pl] do v := v ||| g (o + (i * c + c') * R + r) <<< (8 * i)
      return v
    let mut rows : Array Expr := #[]
    for r in [0:R] do
      let w := (List.range n).toArray.map fun v => unzig (col pw n 2 r v)
      let mut Wt := 0
      for v in [0:n] do Wt := Wt ||| (← fits (w[v]! + 16384).toNat 15 "w") <<< (20 * v)
      let mut A := 0; let mut b := 0; let mut b' := 0; let mut nn := 0; let mut q := 0; let mut X : Array Nat := #[]; let mut Al : Array Nat := #[]
      let sgn (c : Int) : Nat := if 0 ≤ c then 1 <<< 19 else 0
      for i in [0:E] do
        let e := E - 1 - i
        let (u, v) := ed[e]!
        let n0 := unzig (col p0 E 3 r e); let a := w[u]! + w[v % n]! + n0; let q1 := unzig (col pq E 2 r e); let b1 := unzig (col pb E 2 r e)
        let a1 := unzig (col pa E 3 r e); let b2 := (a1 >>> 1) - b1
        A := A <<< 20 ||| (← fits a.natAbs 17 "W") ||| sgn a
        b := b <<< 20 ||| (← fits b1.natAbs 14 "b") ||| sgn b1
        b' := b' <<< 20 ||| (← fits b2.natAbs 14 "b'") ||| sgn b2
        nn := nn <<< 20 ||| (← fits (col pn E 2 r e) 14 "n")
        q := q <<< 20 ||| (← fits q1.natAbs 14 "q") ||| sgn q1
        if n0 < 0 || q1 < 0 then X := X.push (20 * e)
        if a1 % 2 != 0 then Al := Al.push e
      let mut M := 0
      for i in [0:H] do
        let f := H - 1 - i
        M := M <<< 48 ||| (← fits (col pm H 5 r f) 35 "m") ||| (← fits (g (pk + f * R + r)) 3 "grid") <<< 40
      let Q := (List.range nq).toArray.map fun j => col pp nq 2 r j
      let rw := mkAppN (mkConst (rs ++ `Rw ++ `mk)) #[nat Wt, nat A, nat (b ||| b' <<< (20 * E)), nat nn, nat q, nat M, natL X.reverse]
      rows := rows.push (mkAppN (mkConst (ln ++ `Rq ++ `mk)) #[rw, natL Al.reverse, natL (if Q.all (· == 0) then #[] else Q)])
    -- the parts
    let im (j e : Nat) : Nat := g (a0 + j * (n + E) + n + e)
    let mut trs : Array Expr := #[]; let mut W : Array (Array Nat) := (Array.range np).map fun _ => (Array.range E).map fun _ => 12582912
    let mut q := pt; let mut r0 := 0
    for j in [0:np] do
      let (t, q', r', L) := tree g E im rows q r0 W[j]! #[]
      trs := trs.push t; q := q'; r0 := r'
      for (i, X) in L do if j + 1 + i < np then W := W.set! (j + 1 + i) X
    unless q == pw && r0 == R do throwError "tree: {q} bytes, {r0} rows; expected {pw}, {R}"
    p := pp + 2 * nq * R
    let one := mkApp3 (mkConst (ln ++ `one)) tT tP (c "P" k)
    let cW (j : Nat) : Expr := if j == np then c "Ex" k else c s!"W{k}_" j
    let tCh (j : Nat) : Expr := mkAppN (mkConst (ln ++ `Chn)) #[one, nat E, nat nA, c "AU" k, c "Ex" k, nat (np + nL - j), cW j]
    declare (tCh np) s!"ch{k}_{np}" (mkAppN (mkConst (ln ++ `Chn ++ `nil)) #[one, nat E, nat nA, c "AU" k, c "Ex" k, nat nL, rfl (nat nL)])
    for i in [0:np] do
      let j := np - 1 - i
      let Z := nat (sum 24 E fun e => W[j]![e]!)
      declare (listT natE) s!"W{k}_{j}" (mkApp3 (mkConst ``List.cons [0]) natE Z (cW (j + 1)))
      declare (mkConst (ln ++ `Tr)) s!"tr{k}_{j}" trs[j]!
      thmB s!"hr{k}_{j}" (mkAppN (mkConst (ln ++ `run)) #[one, nat E, nat nA, nat (np + nL - j - 1), c "AU" k, cW (j + 1), c s!"tr{k}_" j, Z]) time
      declare (tCh j) s!"ch{k}_{j}" (mkAppN (mkConst (ln ++ `Chn ++ `cons)) #[one, nat E, nat nA, c "AU" k, c "Ex" k, nat (np + nL - j - 1), cW (j + 1), Z, c s!"tr{k}_" j, c s!"ch{k}_" (j + 1), c s!"hr{k}_" j])
    declare (mkAppN (mkConst (ln ++ `Cert)) #[tC, tT, tP, c "Ex" k]) s!"c{k}" (mkAppN (mkConst (ln ++ `Cert ++ `mk)) #[tC, tT, tP, c "Ex" k, c "M" k, nat (np + nL), cW 1, c s!"ch{k}_" 0])
    if PT.isNone then
      thmB s!"hQ{k}" (mkAppN (mkConst (ln ++ `pathsQ)) #[cf `n, c "EL" k, nat cp.1, nat cp.2, c "LP" k, c "PT" k]) (time && ps.size != 0)
      declare (mkAppN (mkConst (ln ++ `CertP)) #[tC, tT, nat cp.1, nat cp.2, c "Ex" k]) s!"p{k}" (mkAppN (mkConst (ln ++ `CertP ++ `mk)) #[tC, tT, nat cp.1, nat cp.2, c "Ex" k, c "PT" k, c "c" k, c "LP" k, c "hQ" k])
    k := k + 1
  unless ex do
    let nl := mkApp (mkConst ``List.nil [0]) natE
    let (ty, x) := if PT.isNone then (mkAppN (mkConst (ln ++ `CertP)) #[tC, tT, nat cp.1, nat cp.2, nl], "p") else (mkAppN (mkConst (ln ++ `Cert)) #[tC, tT, tP0, nl], "c")
    declare (listT ty) "certs" (listE ty ((List.range k).toArray.map fun i => c x i))

elab "pair_certs " C:ident T:ident PT:ident t:str : command => certsCmd C T PT (0, 0) t.getString
elab "pair_certs_paths " C:ident T:ident cn:num cd:num t:str : command => certsCmd C T none (cn.getNat, cd.getNat) t.getString
end Lines.Pair.CertText
end
