module

public meta import Lines.CertPairCertText
public import Lines.CertPairCertText

/-! # Parts of a large tree in modules of their own

`pair_parts C T H "…"`: subtrees of the tree of one map. The map, its symmetries and paths are those of the certificate `H.p0` (module with the upper part of the tree, `pair_certs_paths`); the exits of the
upper part are the starts of these subtrees. The block number `k` declares the exits `Exk` and the chain of boxes `chk_0 : Chn .. Exk _ (start :: _)`. `Lines/CertPairPart.lean` puts the parts together. -/

public meta section
open Lean Elab Command

namespace Lines.Pair.CertText
open Tammes.Text (num declare listE)
open Tammes.CertK.Blk.Text (nat unzig fits raw)

def partsCmd (C T Hd : Ident) (t : String) : CommandElabM Unit := do
  let time := pairs.time.get (← getOptions)
  let B := raw t
  let g (i : Nat) : Nat := (B.get! i).toNat
  let tT ← liftTermElabM <| Term.elabTerm T none
  let ns ← getCurrNamespace
  let c (x : String) (k : Nat) : Expr := mkConst (ns ++ Name.mkSimple s!"{x}{k}")
  let hP := mkConst (Hd.getId ++ `P0); let hAU := mkConst (Hd.getId ++ `AU0); let tP := mkConst (Hd.getId ++ `PT0)
  let rfl (a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) natE a
  let mut p := 0
  let mut k := 0
  while p < B.size do
    -- the paths and the map: only read
    let m := g p
    p := p + 1
    for _ in [0:m] do p := p + 3 + g p
    let n := g p; let E := g (p + 1); let H := 2 * n - 2
    let f := p + 2
    let e0 := f + 3 * H
    let ed := ((List.range E).map fun e => (g (e0 + 2 * e), g (e0 + 2 * e + 1))).toArray
    let nA := g (e0 + 2 * E)
    let a0 := e0 + 2 * E + 1
    p := a0 + nA * (n + E)
    -- the exits
    let nL := g p
    let pL := p + 1
    declare (listT natE) s!"Ex{k}" (natL ((List.range nL).toArray.map fun i => num B (pL + 3 * E * i) (pL + 3 * E * (i + 1))))
    p := pL + 3 * E * nL
    let np := g p + 256 * g (p + 1)
    p := p + 2
    -- the rows
    let R := num B p (p + 3); let nq := g (p + 3); let len := num B (p + 4) (p + 8); let pt := p + 8
    let pw := pt + len
    let Z0 := (Array.range E).map fun e => num B (pw + 2 * n * R + 3 * E * R + 2 * E * R + 2 * E * R + 2 * E * R + 3 * E * R + 5 * H * R + H * R + 2 * nq * R + 3 * e) (pw + 2 * n * R + 3 * E * R + 2 * E * R + 2 * E * R + 2 * E * R + 3 * E * R + 5 * H * R + H * R + 2 * nq * R + 3 * e + 3)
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
    let mut trs : Array Expr := #[]; let mut W : Array (Array Nat) := (Array.range np).map fun _ => Z0
    let mut q := pt; let mut r0 := 0
    for j in [0:np] do
      let (t, q', r', L) := tree g E im rows q r0 W[j]! #[]
      trs := trs.push t; q := q'; r0 := r'
      for (i, X) in L do if j + 1 + i < np then W := W.set! (j + 1 + i) X
    unless q == pw && r0 == R do throwError "tree: {q} bytes, {r0} rows; expected {pw}, {R}"
    p := pp + 2 * nq * R + 3 * E
    let one := mkApp3 (mkConst (ln ++ `one)) tT tP (hP)
    let cW (j : Nat) : Expr := if j == np then c "Ex" k else c s!"W{k}_" j
    let tCh (j : Nat) : Expr := mkAppN (mkConst (ln ++ `Chn)) #[one, nat E, nat nA, hAU, c "Ex" k, nat (np + nL - j), cW j]
    declare (tCh np) s!"ch{k}_{np}" (mkAppN (mkConst (ln ++ `Chn ++ `nil)) #[one, nat E, nat nA, hAU, c "Ex" k, nat nL, rfl (nat nL)])
    for i in [0:np] do
      let j := np - 1 - i
      let Z := nat (sum 24 E fun e => W[j]![e]!)
      declare (listT natE) s!"W{k}_{j}" (mkApp3 (mkConst ``List.cons [0]) natE Z (cW (j + 1)))
      declare (mkConst (ln ++ `Tr)) s!"tr{k}_{j}" trs[j]!
      thmB s!"hr{k}_{j}" (mkAppN (mkConst (ln ++ `run)) #[one, nat E, nat nA, nat (np + nL - j - 1), hAU, cW (j + 1), c s!"tr{k}_" j, Z]) time
      declare (tCh j) s!"ch{k}_{j}" (mkAppN (mkConst (ln ++ `Chn ++ `cons)) #[one, nat E, nat nA, hAU, c "Ex" k, nat (np + nL - j - 1), cW (j + 1), Z, c s!"tr{k}_" j, c s!"ch{k}_" (j + 1), c s!"hr{k}_" j])
    k := k + 1

elab "pair_parts " C:ident T:ident H:ident t:str : command => partsCmd C T H t.getString
end Lines.Pair.CertText
end
