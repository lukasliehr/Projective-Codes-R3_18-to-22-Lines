import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # The Tammes problem: definitions for every number `N` of points

`Sep c X`: the `N` unit vectors `X` have pairwise inner products at most `c`, that is, pairwise angular distances at least `arccos c`.
`Sat c X`: every open cap of angular radius `arccos c` contains a point, that is, no further point can be added (saturated). -/

namespace Tammes
open scoped RealInnerProductSpace

abbrev V := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ}

def OnSphere (X : Fin N → V) : Prop := ∀ i, ‖X i‖ = 1

def Sep (c : ℝ) (X : Fin N → V) : Prop := OnSphere X ∧ ∀ i j, i ≠ j → ⟪X i, X j⟫ ≤ c

def Sat (c : ℝ) (X : Fin N → V) : Prop := ∀ n : V, ‖n‖ = 1 → ∃ i, c < ⟪n, X i⟫

def Congruent (Y X : Fin N → V) : Prop :=
  ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin N)), ∀ i, Y i = R (X (σ i))

theorem Sep.mono {c d : ℝ} {X : Fin N → V} (h : Sep c X) (hcd : c ≤ d) : Sep d X :=
  ⟨h.1, fun i j hij => (h.2 i j hij).trans hcd⟩

theorem Sat.mono {c d : ℝ} {X : Fin N → V} (h : Sat c X) (hcd : d ≤ c) : Sat d X :=
  fun n hn => (h n hn).imp fun _ hi => hcd.trans_lt hi

/-- `N + 1` points do not fit, so every configuration of `N` points is saturated. -/
theorem sat_of_no_more {c : ℝ} (no : ∀ X : Fin (N + 1) → V, ¬ Sep c X) {Y : Fin N → V} (hY : Sep c Y) : Sat c Y := by
  intro n hn
  by_contra h
  push_neg at h
  refine no (Fin.cons n Y) ⟨fun i => ?_, fun i j hij => ?_⟩
  · refine Fin.cases ?_ (fun k => ?_) i
    · simpa using hn
    · simpa using hY.1 k
  · revert hij
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
    · intro h0; exact absurd rfl h0
    · intro _; simpa using h l
    · intro _; simpa [real_inner_comm] using h k
    · intro hkl; simpa using hY.2 k l fun e => hkl (by rw [e])

end Tammes
