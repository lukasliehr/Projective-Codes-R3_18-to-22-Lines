import Tammes.GenList
import Tammes.GenFlip
import Tammes.GenBytes
import Tammes.GenCheck
import Mathlib.Data.Nat.SuccPred
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.GeomSum
import Tammes.MainHull

/-! # Auxiliary facts about a stored list of triangles

`dartsOf`: the darts of a list of triangles. `or_bit`: setting one bit of a number. `ofNat_lab`: the label of a vertex from its address. -/

noncomputable section
open Finset
namespace Tammes.Gen
variable {nv : ℕ} {F HH nH m : ℕ}
open Hull27 Hull27.Atlas

/-- the numbers `32 a + b` of the darts of the first `n` triangles -/
def codes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, F => (4 * byt F 0 + byt F 1 / 8) :: (4 * byt F 1 + byt F 2 / 8) :: (4 * byt F 2 + byt F 0 / 8) :: codes n (F / 256 ^ 3)

theorem or_bit {M c d : ℕ} (h : (M ||| 2 ^ c).testBit d = false) : M.testBit d = false ∧ d ≠ c := by
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at h
  refine ⟨h.1, ?_⟩
  rintro rfl
  rw [Nat.testBit_two_pow_self] at h; exact absurd h.2 (by simp)

/-- the darts of a list of triangles -/
def dartsOf (L : List (Triple nv)) : List (Fin nv × Fin nv) := L.flatMap fun f => [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]

variable [NeZero nv]

/-- the vertex with the label `8 (a + 1)` -/
theorem ofNat_lab {b a : ℕ} (h : b = 8 * a) (h1 : 1 ≤ a) (h2 : a ≤ nv) : ((Fin.ofNat nv (b / 8 - 1) : Fin nv) : ℕ) + 1 = a := by
  subst h
  rw [Fin.val_ofNat, Nat.mul_div_cancel_left _ (by norm_num), Nat.mod_eq_of_lt (by omega)]; omega

end Tammes.Gen
