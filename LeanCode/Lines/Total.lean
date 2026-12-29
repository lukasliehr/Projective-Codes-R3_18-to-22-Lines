import Lines.GeoPair
import Tammes.MainRow

namespace Rows
open Tammes Hull27 Lines Finset
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {Y : Fin N → V}
  {R g : Fin N → Fin N → ℝ} {c : ℝ}

/-- Normalized product deficit on a lifted edge. Each quotient edge occurs on four lifted darts. -/
noncomputable def ex (c : ℝ) (Y : Fin N → V) (x u : Fin N) : ℝ :=
  (c - ⟪Y x, Y u⟫) / (1 - c)

/-- A single uniform tile price controls the total excess on the entire lift. -/
theorem sum_ex (H : IsHullA τ T c Y R g) (sep : Sep c Y) (hc : c < 1)
    (w a q b m : ℤ) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (tile : TileBound c (2*w,a,q,b) (2*w,a,q,b) (2*w,a,q,b) m) :
    2 * Real.pi * w * N + b * (∑ x, ∑ u ∈ T.nbr x, ex c Y x u) ≤
      ((6 : ℝ)*N-12) * (m / (3*65536) : ℝ) := by
  classical
  let X := ex c Y
  let P := (m / (3*65536) : ℝ)
  let A (x u : Fin N) := (a * X x u + q * (X x u)^2)/2
  have x0 {x u} (e : T.edge x u) : 0 ≤ X x u :=
    div_nonneg (sub_nonneg.mpr (sep.2 x u (H.reg.ne e))) (by linarith)
  have ae : ∀ x u, T.edge x u → 0 ≤ A x u := by
    intro x u e
    unfold A
    have := x0 e
    have aa : 0 ≤ (a:ℝ) := by exact_mod_cast ha
    have qq : 0 ≤ (q:ℝ) := by exact_mod_cast hq
    positivity
  have sym : ∀ x u, T.edge x u → A u x = A x u := by
    intro x u _
    simp only [A,X,ex,real_inner_comm (Y u) (Y x)]
  have val {x u} (e : T.edge x u) : xs c (R x u) (g x u) = X x u := by
    unfold X ex xs
    rw [H.toMetric.prd_eq e]
  have z := H.toMetric.prices H.reg (fun _ => (w:ℝ)) A (fun _ _ => 0)
    (fun x u => P - b*X x u) ae sym (by simp) (by
      intro x u y t
      have h := tile _ _ _ _ (H.toMetric.tile H.reg sep t)
      simp only [side] at h
      rw [val t.xu, ← H.toMetric.R_tri t, val t.uy, ← H.toMetric.R_tri t.rot, val t.yx, H.toMetric.R_tri t.rot, H.toMetric.R_tri t] at h
      unfold A P phi
      push_cast at h
      linarith only [h])
  have deg : (∑ x, ((T.nbr x).card:ℝ)) + 12 = 6 * (N:ℝ) := by exact_mod_cast H.degsum
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    ← mul_sum, ← sum_mul] at z
  change _ ≤ ((6:ℝ)*N-12)*P
  change 2 * Real.pi * w * N + b * (∑ x, ∑ u ∈ T.nbr x, X x u) ≤ _
  rw [show (6:ℝ)*N-12 = ∑ x, ((T.nbr x).card:ℝ) by linarith only [deg]]
  linarith only [z]

end Rows
