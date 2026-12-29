import Tammes.Lib

/-! # A zero of a nonlinear system near an approximate zero

`F` is approximated by the matrix `J` near `y0`, and `B` is an approximate inverse of `J`. Then `y ↦ y - B F(y)` is a contraction of the ball. -/

noncomputable section
open Finset Matrix
namespace Tammes
variable {m : ℕ}

theorem mulVec_le {A : Matrix (Fin m) (Fin m) ℝ} {a : ℝ} (hA : ∀ h, ∑ k, |A h k| ≤ a) (w : Fin m → ℝ) {b : ℝ} (hw : ∀ k, |w k| ≤ b) (b0 : 0 ≤ b) (h : Fin m) :
    |(A *ᵥ w) h| ≤ a * b := by
  calc |(A *ᵥ w) h| = |∑ k, A h k * w k| := rfl
    _ ≤ ∑ k, |A h k * w k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |A h k| * b := sum_le_sum fun k _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw k) (abs_nonneg _)
    _ = (∑ k, |A h k|) * b := (sum_mul _ _ _).symm
    _ ≤ a * b := mul_le_mul_of_nonneg_right (hA h) b0

theorem exists_zero (F : (Fin m → ℝ) → Fin m → ℝ) (B J : Matrix (Fin m) (Fin m) ℝ) (y0 : Fin m → ℝ) {r a b L s : ℝ} (r0 : 0 ≤ r) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (L0 : 0 ≤ L) (s0 : 0 ≤ s) (hF : ∀ u v, ‖u - y0‖ ≤ r → ‖v - y0‖ ≤ r → ∀ l, |F u l - F v l - (J *ᵥ (u - v)) l| ≤ L * ‖u - v‖)
    (hJ : ∀ h, ∑ k, |(1 - B * J) h k| ≤ a) (hB : ∀ h, ∑ l, |B h l| ≤ b) (hs : ∀ h, |(B *ᵥ F y0) h| ≤ s)
    (q : a + b * L < 1) (sr : s + (a + b * L) * r ≤ r) : ∃ y, ‖y - y0‖ ≤ r ∧ F y = 0 := by
  let T (u : Fin m → ℝ) := u - B *ᵥ F u
  have q0 : 0 ≤ a + b * L := by positivity
  have lip : ∀ u v, ‖u - y0‖ ≤ r → ‖v - y0‖ ≤ r → ‖T u - T v‖ ≤ (a + b * L) * ‖u - v‖ := by
    intro u v hu hv
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun h => ?_
    have e : T u - T v = (1 - B * J) *ᵥ (u - v) - B *ᵥ (F u - F v - J *ᵥ (u - v)) := by
      simp only [T, sub_mulVec, one_mulVec, mulVec_sub, ← mulVec_mulVec]; abel
    rw [e, Real.norm_eq_abs]
    have x := mulVec_le hJ (u - v) (fun k => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (u - v) k) (norm_nonneg _) h
    have y := mulVec_le hB (F u - F v - J *ᵥ (u - v)) (hF u v hu hv) (by positivity) h
    calc _ ≤ |((1 - B * J) *ᵥ (u - v)) h| + |(B *ᵥ (F u - F v - J *ᵥ (u - v))) h| := abs_sub _ _
      _ ≤ _ := by linarith
  have maps : Set.MapsTo T (Metric.closedBall y0 r) (Metric.closedBall y0 r) := by
    intro u hu
    rw [mem_closedBall_iff_norm] at hu ⊢
    have x := lip u y0 hu (by simpa using r0)
    have y : ‖T y0 - y0‖ ≤ s := by
      refine (pi_norm_le_iff_of_nonneg s0).mpr fun h => ?_
      simpa [T, Real.norm_eq_abs] using hs h
    calc ‖T u - y0‖ = ‖(T u - T y0) + (T y0 - y0)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ (a + b * L) * r + s := add_le_add (x.trans (mul_le_mul_of_nonneg_left hu q0)) y
      _ ≤ r := by linarith
  have con : ContractingWith ⟨a + b * L, q0⟩ (maps.restrict T _ _) := by
    refine ⟨by exact_mod_cast q, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact lip u v (mem_closedBall_iff_norm.mp u.2) (mem_closedBall_iff_norm.mp v.2)
  obtain ⟨y, hy, fix, _⟩ := con.exists_fixedPoint' Metric.isClosed_closedBall.isComplete maps (Metric.mem_closedBall_self r0) (edist_ne_top _ _)
  refine ⟨y, mem_closedBall_iff_norm.mp hy, ?_⟩
  have z : B *ᵥ F y = 0 := by have : y - B *ᵥ F y = y := fix; simpa using this
  have bL : 0 ≤ b * L := by positivity
  have det : (B * J).det ≠ 0 := by
    intro d
    obtain ⟨w, w0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr d
    have e : w = (1 - B * J) *ᵥ w := by rw [sub_mulVec, one_mulVec, hw, sub_zero]
    have : ‖w‖ ≤ a * ‖w‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun h => by
      conv_lhs => rw [e]
      exact mulVec_le hJ w (fun k => norm_le_pi_norm w k) (norm_nonneg _) h
    have p : 0 < ‖w‖ := norm_pos_iff.mpr w0
    nlinarith
  rw [det_mul] at det
  by_contra n
  exact left_ne_zero_of_mul det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, n, z⟩)

end Tammes
#print axioms Tammes.exists_zero
