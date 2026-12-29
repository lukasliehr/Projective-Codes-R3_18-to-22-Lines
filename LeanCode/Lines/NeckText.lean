module

public meta import Lean.Elab.Term

/-! # Literal lists of stars

`star_words r m x`: the list of the first `m` words of the number `x`: `r` letters of 4 bits for each word, 40 bits a word, the first letter is the highest. The term is the ordinary list `[[5, 5, ..], ..] : List (List ℕ)`,
so that a long list is written quickly. Nothing is believed: the kernel sees the list and compares it with the number (`Neck.sameK`). -/

public meta section
open Lean Elab Term
namespace Lines.Count.Neck

/-- the list of the `r` letters of the word `w` -/
def wordE (r w : Nat) : Expr := Id.run do
  let nat := Lean.mkConst ``Nat
  let mut e := mkApp (Lean.mkConst ``List.nil [0]) nat
  for i in [0:r] do
    e := mkApp3 (Lean.mkConst ``List.cons [0]) nat (mkNatLit (w >>> (4 * i) % 16)) e
  return e

elab "star_words " r:num m:num x:num : term => do
  let r := r.getNat
  let x := x.getNat
  let ty := mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``Nat)
  let mut e := mkApp (Lean.mkConst ``List.nil [0]) ty
  for j in [0:m.getNat] do
    let j := m.getNat - 1 - j
    e := mkApp3 (Lean.mkConst ``List.cons [0]) ty (wordE r (x >>> (40 * j) % 1099511627776)) e
  return e
end Lines.Count.Neck
end
