import Lines.RegionTree

/-! # No lines in a region: from `Goes` for a family that is not a set of lines -/

noncomputable section
namespace Lines.LocK
open Tammes Real
open scoped RealInnerProductSpace

variable {N n : ℕ}

/-- a tree of passes without a leaf at the best configuration works for every `X`; for `X = 0` it shows that the region is empty -/
theorem none_of_goes {h : N = n + n} {c : ℝ} {q : ℕ} {M : List (Triple N)} {B : List (Rg N)} (n0 : 0 < n) (g : Goes h c (fun _ : Fin n => (0 : V)) q M B) : NoneIn h c q M B := fun Z hZ near => by
  obtain ⟨R, σ, ε, _, k⟩ := g Z hZ near
  have e := k ⟨0, n0⟩
  rw [map_zero, smul_zero] at e
  have u := hZ.1 ⟨0, n0⟩
  rw [e, norm_zero] at u
  exact zero_ne_one u

end Lines.LocK
#print axioms Lines.LocK.none_of_goes
