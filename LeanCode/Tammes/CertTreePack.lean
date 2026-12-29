import Lean
import Tammes.CertTreeK

/-! # The trees of tables are computed at compile time

`dil_rows n rows` declares `dl`, the rows with the extreme values of the neighbours. `tree_table (K₁ n₁ S₁ rows₁ drows₁) …` declares the parts of a tree: first the table with `K₁` parts (`n₁ = S₁ = 1`),
where nodes fail the next one with `n₂` parts of the depths and `S₂` parts of the places, and so on; `W0, W1, …`: the trees below the first `n₂` parts of the depths,
`B0`: the first block, `m2_0, …`: the masks above. Not trusted: the kernel checks everything (`trOK`). -/

namespace Tammes.CertK.Blk
open Lean Meta Elab Command

private partial def natVal (e : Expr) : MetaM Nat := do
  match (← whnf e) with
  | .lit (.natVal n) => return n
  | e => match (← Meta.evalNat e) with
    | some n => return n
    | none => throwError "not a numeral {e}"
private partial def readL (e : Expr) (a : Array Nat) : MetaM (Array Nat) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``List.cons, #[_, x, l]) => readL l (a.push (← natVal x))
  | _ => return a
private def natE : Expr := mkConst ``Nat
private def rowsOf (t : Term) : CommandElabM (Array Nat) := liftTermElabM do readL (← Term.elabTerm t (some (mkApp (mkConst ``List [.zero]) natE))) #[]
private def decl (nm : Name) (t v : Expr) : CommandElabM Expr := do
  let nm := (← getCurrNamespace) ++ nm
  liftCoreM <| addDecl (.defnDecl { name := nm, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe })
  modifyEnv fun env => addNoncomputable env nm
  return mkConst nm
/-- numbers of `b` bits, first one lowest -/
private partial def join (b : Nat) (a : Array Nat) (i j : Nat) : Nat :=
  if j ≤ i then 0 else if j = i + 1 then a[i]! else let k := (i + j) / 2; join b a i k + (join b a k j) <<< (b * (k - i))
private def ent (n r : Nat) : Array Int := ((List.range (1 + 21 * n)).map fun j => (((r >>> (40 * j)) % 1099511627776 : Nat) : Int) - 274877906944).toArray

elab "dil_rows " n:num rows:term : command => do
  let n := n.getNat
  let R := (← rowsOf rows).map (ent n)
  let mut cs : Array Expr := #[]
  for a in [0:R.size] do
    let mut fs : Array Nat := #[274877906944]
    for i in [0:n] do
      let mut u := R[a]![1 + 21 * i + 7]!
      let mut l := R[a]![1 + 21 * i + 8]!
      for a' in [a - 1:min R.size (a + 2)] do
        for i' in [i - 1:min n (i + 2)] do
          u := max u (R[a']![1 + 21 * i' + 7]!)
          l := min l (R[a']![1 + 21 * i' + 8]!)
      for c in [0:21] do
        fs := fs.push ((274877906944 : Int) + (if c = 7 then u else if c = 8 then l else 0)).toNat
    cs := cs.push (← decl (.mkSimple s!"d{a}") natE (mkRawNatLit (join 40 fs 0 fs.size)))
  let _ ← decl `dl (mkApp (mkConst ``List [.zero]) natE) (cs.toList.foldr (fun a l => mkApp3 (mkConst ``List.cons [.zero]) natE a l) (mkApp (mkConst ``List.nil [.zero]) natE))

/-- a part of the tiles -/
private structure Pt where
  (i n S d : Nat)
  A : Array Nat
private def Pt.half (w : Pt) (j : Nat) : Pt := { w with i := 2 * w.i + j, n := 2 * w.n }
private def Pt.sub (w : Pt) (j : Nat) : Pt :=
  if w.d = 0 then { w with S := 2 * w.S, d := if j = 3 then 1 else 0, A := #[0, 1, 2].map fun t => 2 * w.A[t]! + (if j = t then 1 else 0) }
  else { w with S := 2 * w.S, d := if j = 3 then 0 else 1, A := #[0, 1, 2].map fun t => 2 * w.A[t]! + 1 - (if j = t then 1 else 0) }
private structure Stage where
  (K n S : Nat)
  /-- the eight functions of (level, place) -/
  F : Array (Array (Array Nat))
  deriving Inhabited
private structure Mem where
  sd : Std.HashMap (List Nat) Expr := {}
  on : Std.HashMap Nat (Expr × Expr × Expr) := {}
  msk : Std.HashMap (List Nat) Expr := {}
  cnt : Nat := 0
  pass : Bool := false
  lanes : Nat := 0
  blocks : Nat := 0
private abbrev TM := StateRefT Mem CommandElabM
private def new (pre : String) (t v : Expr) : TM Expr := do
  let k := (← get).cnt
  modify fun s => { s with cnt := k + 1 }
  decl (.mkSimple s!"{pre}{k}") t v
private def setPass : TM Unit := modify fun m => { m with pass := true }
private def pl (d A h i : Nat) : Nat := if d = 0 then A * h + i else (A + 1) * h - i

private def sideE (j : Nat) (s : Stage) (w : Pt) (v : Nat) : TM Expr := do
  let key := [j, v, w.i, w.d, w.A[v]!]
  if let some e := (← get).sd[key]? then return e
  let h := s.K / w.S; let q := s.K / w.n; let k0 := w.i * q
  let mut es : Array Expr := #[]
  for c in [0:8] do
    let mut a : Array Nat := Array.mkEmpty ((q + 1) * (h + 1) * (h + 2) / 2)
    for k in [k0:k0 + q + 1] do
      let r := (s.F[c]!)[k]!
      for p in [0:h + 1] do
        for p' in [0:h + 1 - p] do
          a := a.push r[pl w.d w.A[v]! h (if v = 0 then p else if v = 1 then p' else h - p - p')]!
    es := es.push (← new "t" natE (mkRawNatLit (join 36 a 0 a.size)))
  let e ← new "s" (mkConst ``Sd) (mkAppN (mkConst ``Sd.mk) es)
  modify fun m => { m with sd := m.sd.insert key e }
  return e
private def blockE (j : Nat) (s : Stage) (w : Pt) : TM Expr := do
  let h := s.K / w.S; let q := s.K / w.n; let L := (q + 1) * ((h + 1) * (h + 2) / 2)
  let a ← sideE j s w 0; let b ← sideE j s w 1; let c ← sideE j s w 2
  let (o, i, u) ← match (← get).on[L]? with
    | some x => pure x
    | none => do
      let o := (2 ^ (36 * L) - 1) / 68719476735
      let x := (← new "o" natE (mkRawNatLit o), ← new "h" natE (mkRawNatLit (34359738368 * o)), ← new "u" natE (mkRawNatLit (34359869440 * o)))
      modify fun m => { m with on := m.on.insert L x }
      pure x
  modify fun m => { m with lanes := m.lanes + L, blocks := m.blocks + 1 }
  new "k" (mkConst ``Bk) (mkAppN (mkConst ``Bk.mk) #[a, b, c, o, i, u])
/-- the lanes of the part `v` in the block of `w` -/
private def maskE (j : Nat) (s : Stage) (w v : Pt) : TM Expr := do
  let h := s.K / w.S; let q := s.K / w.n; let h' := s.K / v.S; let q' := s.K / v.n; let a := v.i * q' - w.i * q
  let lo := #[0, 1, 2].map fun t => v.A[t]! * h'
  -- the places in the frame of `w`
  let key := [j, w.d, a, q', h'] ++ ([0, 1, 2].map fun t => lo[t]! - w.A[t]! * h)
  if let some e := (← get).msk[key]? then return e
  let mut b : Array Nat := #[]
  for k in [0:q + 1] do
    for p in [0:h + 1] do
      for p' in [0:h + 1 - p] do
        let ok := a ≤ k && k ≤ a + q' && ([p, p', h - p - p'].zipIdx.all fun (x, t) => let y := pl w.d w.A[t]! h x; lo[t]! ≤ y && y ≤ lo[t]! + h')
        b := b.push (if ok then 34359738368 else 0)
  let e ← if j = 0 then decl (.mkSimple s!"m{v.n}_{v.i}") natE (mkRawNatLit (join 36 b 0 b.size)) else new "x" natE (mkRawNatLit (join 36 b 0 b.size))
  modify fun m => { m with msk := m.msk.insert key e }
  return e

private def trE : Expr := mkConst ``Tr
mutual
/-- evaluate the part `w` in the table `j`, then go on -/
private partial def evalAt (S : Array Stage) (j : Nat) (w : Pt) : TM Expr := do
  let B ← blockE j S[j]! w
  let t ← if j + 1 < S.size then split S j w w else if (← get).pass then pure (mkApp2 (mkConst ``Tr.tst) (mkRawNatLit 0) (mkConst ``Tr.no)) else pure (mkConst ``Tr.no)
  return mkApp2 (mkConst ``Tr.ev) B t
/-- the part `v` of the block `w` of the table `j` -/
private partial def split (S : Array Stage) (j : Nat) (w v : Pt) : TM Expr := do
  let nx := S[j + 1]!
  let go (v' : Pt) : TM Expr := do
    let m ← maskE j S[j]! w v'
    let t ← split S j w v'
    return mkApp2 (mkConst ``Tr.tst) m t
  if v.n < nx.n then
    let a ← go (v.half 0); let b ← go (v.half 1)
    return mkApp2 (mkConst ``Tr.sw) a b
  else if v.S < nx.S then
    let a ← go (v.sub 0); let b ← go (v.sub 1); let c ← go (v.sub 2); let d ← go (v.sub 3)
    return mkApp4 (mkConst ``Tr.st) a b c d
  else
    if j = 0 then
      decl (.mkSimple s!"W{v.i}") trE (← evalAt S (j + 1) v)
    else evalAt S (j + 1) v
end

syntax stg := "(" num num num term:max term:max ")"
def treeTable (s : Array Syntax) (test : Bool) : CommandElabM Unit := do
  let off : Int := 262144
  let mut S : Array Stage := #[]
  for x in s do
    match (⟨x⟩ : TSyntax `stg) with
    | `(stg| ($K $n $S' $rows $drows)) =>
      let N := K.getNat + 1
      let R := (← rowsOf rows).map (ent N)
      let D := (← rowsOf drows).map (ent N)
      let U (d : Array Int) (i : Nat) : Int := min 4095 (max 0 (d[1 + 21 * i + 7]! / 64))
      let Lo (d : Array Int) (i : Nat) : Int := min 3072 (max 0 (-((-d[1 + 21 * i + 8]!) / 64)))
      let f (c k i : Nat) : Nat := (match c with
        | 0 => off + R[k]![1 + 21 * i + 5]! | 1 => off - R[k]![1 + 21 * i + 6]! | 2 => off + R[k]![1 + 21 * i + 7]! | 3 => off - R[k]![1 + 21 * i + 8]!
        | 4 => off + R[k]![1 + 21 * i + 9]! | 5 => off + R[k]![1 + 21 * i + 11]! | 6 => off - R[k]![1 + 21 * i + 12]!
        | _ => U D[k]! i + 262144 * (4095 - Lo D[k]! i)).toNat
      S := S.push ⟨K.getNat, n.getNat, S'.getNat, ((List.range 8).map fun c => ((List.range R.size).map fun k => ((List.range N).map fun i => f c k i).toArray).toArray).toArray⟩
    | _ => throwUnsupportedSyntax
  let go : TM Unit := do
    let B ← blockE 0 S[0]! ⟨0, 1, 1, 0, #[0, 0, 0]⟩
    let B ← decl `B0 (mkConst ``Bk) B
    if test then setPass
    let t ← if 1 < S.size then split S 0 ⟨0, 1, 1, 0, #[0, 0, 0]⟩ ⟨0, 1, 1, 0, #[0, 0, 0]⟩ else pure (mkApp2 (mkConst ``Tr.tst) (mkRawNatLit 0) (mkConst ``Tr.no))
    if test then
      let _ ← decl `T trE (mkApp2 (mkConst ``Tr.ev) B t)
  let ((), m) ← go.run ({} : Mem)
  logInfo m!"{m.blocks} blocks, {m.lanes} lanes, {m.sd.size} sides, {m.msk.size} masks"
elab "tree_table " s:stg* : command => treeTable (s.map (·.raw)) false
/-- for measurements only: the tree `T` in one piece, and the parts of the last table pass -/
elab "tree_test " s:stg* : command => treeTable (s.map (·.raw)) true
end Tammes.CertK.Blk
