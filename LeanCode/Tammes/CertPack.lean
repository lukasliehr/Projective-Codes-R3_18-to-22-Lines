import Lean
import Tammes.CertBoxK

/-! # The packed tables are computed at compile time

`pack_table n rows` reads the numerals of the list `rows` (`n = m + 1` nodes per row) and declares in the current namespace the numerals `p0, …, p15` (packed tables),
`q0, …, q5` (packed extreme values of the neighbours), the rows `dl` with these extreme values, `T : Tb` and `D : Db`. This program is not trusted: the kernel compares the
numbers with the functions `tbOf`, `dbOf` and the rows (`tbOK`, `dilOK`, `dbOK`). -/

namespace Tammes.CertK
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
private def decl (nm : Name) (t v : Expr) : CommandElabM Unit := do
  let nm := (← getCurrNamespace) ++ nm
  liftCoreM <| addDecl (.defnDecl { name := nm, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe })
  modifyEnv fun env => addNoncomputable env nm

private def fd (r j : Nat) : Int := (((r >>> (40 * j)) % 1099511627776 : Nat) : Int) - 274877906944
private def nd (r i c : Nat) : Int := fd r (1 + 21 * i + c)
/-- numbers of 32 bits, first one lowest, joined in a balanced way -/
private partial def join (a : Array Nat) (i j : Nat) : Nat :=
  if j ≤ i then 0 else if j = i + 1 then a[i]! else let k := (i + j) / 2; join a i k + (join a k j) <<< (32 * (k - i))

private def lanesOf (n : Nat) (s : Nat) (g : Array (Array Nat)) : Nat := Id.run do
  let mut a : Array Nat := #[]
  for r in g do
    for i in [0:n] do
      for j in [0:n - i] do
        a := a.push (r[if s = 0 then i else if s = 1 then j else n - 1 - i - j]!)
  return join a 0 a.size

elab "pack_table " n:num rows:term : command => do
  let n := n.getNat
  let R ← liftTermElabM do readL (← Term.elabTerm rows (some (mkApp (mkConst ``List [levelZero]) (mkConst ``Nat)))) #[]
  let col (c : Nat) (up : Bool) (R : Array Nat) : Array (Array Nat) := R.map fun r => ((List.range n).map fun i => ((262144 : Int) + (if up then nd r i c else - nd r i c)).toNat).toArray
  let nat := mkConst ``Nat
  let mut k := 0
  let cs := [(6, false), (7, true), (8, false), (9, true), (11, true)]
  for s in [0, 1, 2] do
    for (c, u) in cs do
      decl (.mkSimple s!"p{k}") nat (mkRawNatLit (lanesOf n s (col c u R)))
      k := k + 1
  decl `p15 nat (mkRawNatLit (lanesOf n 0 (R.map fun _ => (List.replicate n 1).toArray)))
  -- largest and smallest values of the neighbours
  let U := R.map fun r => ((List.range n).map fun i => nd r i 7).toArray
  let L := R.map fun r => ((List.range n).map fun i => nd r i 8).toArray
  let K := R.size
  let mut ds : Array Nat := #[]
  for a in [0:K] do
    let mut fs : Array Nat := #[274877906944]
    for i in [0:n] do
      let mut u := U[a]![i]!
      let mut l := L[a]![i]!
      for a' in [a - 1:min K (a + 2)] do
        for i' in [i - 1:min n (i + 2)] do
          u := max u (U[a']![i']!)
          l := min l (L[a']![i']!)
      for c in [0:21] do
        fs := fs.push ((274877906944 : Int) + (if c = 7 then u else if c = 8 then l else 0)).toNat
    let rec go (i j : Nat) (fuel : Nat) : Nat := match fuel with
      | 0 => 0
      | f + 1 => if j ≤ i then 0 else if j = i + 1 then fs[i]! else let k := (i + j) / 2; go i k f + (go k j f) <<< (40 * (k - i))
    ds := ds.push (go 0 fs.size 64)
  let consts ← ds.toList.zipIdx.mapM fun (d, i) => do
    decl (.mkSimple s!"d{i}") nat (mkRawNatLit d)
    return mkConst ((← getCurrNamespace) ++ .mkSimple s!"d{i}")
  decl `dl (mkApp (mkConst ``List [levelZero]) nat) (consts.foldr (fun a l => mkApp3 (mkConst ``List.cons [levelZero]) nat a l) (mkApp (mkConst ``List.nil [levelZero]) nat))
  k := 0
  for s in [0, 1, 2] do
    for (c, u) in [(7, true), (8, false)] do
      decl (.mkSimple s!"q{k}") nat (mkRawNatLit (lanesOf n s (col c u ds)))
      k := k + 1
  elabCommand (← `(noncomputable def $(mkIdent `T) : Tb := ⟨⟨$(mkIdent `p0), $(mkIdent `p1), $(mkIdent `p2), $(mkIdent `p3), $(mkIdent `p4)⟩,
    ⟨$(mkIdent `p5), $(mkIdent `p6), $(mkIdent `p7), $(mkIdent `p8), $(mkIdent `p9)⟩, ⟨$(mkIdent `p10), $(mkIdent `p11), $(mkIdent `p12), $(mkIdent `p13), $(mkIdent `p14)⟩, $(mkIdent `p15)⟩))
  elabCommand (← `(noncomputable def $(mkIdent `D) : Db := ⟨⟨$(mkIdent `q0), $(mkIdent `q1)⟩, ⟨$(mkIdent `q2), $(mkIdent `q3)⟩, ⟨$(mkIdent `q4), $(mkIdent `q5)⟩⟩))

end Tammes.CertK
