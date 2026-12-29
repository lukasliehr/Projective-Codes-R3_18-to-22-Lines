module

public import Lines.PriceDegK

/-! # The case split over all lists of degrees without Mathlib, Init only

`allK (listK L Ts) k d n s []`: every list of `k` numbers with the sum `n` and the sum `s` of the degrees `d, d + 1, …` is cut by one of the inequalities `Ts` or is in `L`. The same functions as `allQ`, `listF` in
`Lines/PriceCls.lean`, `Lines/PriceCov.lean` (theorems `allK_eq`, `listK_eq` in `Lines/Price18.lean`); a module that evaluates them needs no Mathlib. -/

@[expose] public noncomputable section
namespace Lines.Price

def allK (f : List Nat → Bool) : Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, _, n, s, r => !(Nat.beq n 0 && Nat.beq s 0) || f r.reverse
  | k + 1, d, n, s, r => !(Nat.ble (d * n) s && Nat.ble s ((d + k) * n)) || (List.range (n + 1)).all fun a => allK f k (d + 1) (n - a) (s - d * a) (a :: r)
def eqK : List Nat → List Nat → Bool
  | [], [] => true
  | a :: s, b :: t => Bool.rec false (eqK s t) (Nat.beq a b)
  | _, _ => false
def dotK : List (Nat × Nat) → List Nat → Nat → Nat → Bool
  | (p, m) :: s, b :: l, x, y => dotK s l (Nat.add x (Nat.mul p b)) (Nat.add y (Nat.mul m b))
  | _, _, x, y => Nat.blt y x
def listK (L : List (List Nat)) (Ts : List (List (Nat × Nat))) (l : List Nat) : Bool := Bool.rec (L.any (eqK l)) true (Ts.any fun t => dotK t l 0 0)

end Lines.Price
