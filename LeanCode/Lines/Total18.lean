import Lines.Total

/-! # The sum of all edge lengths, prices with a negative curvature -/

namespace Rows
open Tammes Hull27 Lines Finset
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {Y : Fin N → V}
  {R g : Fin N → Fin N → ℝ} {c : ℝ}

/-- the normalized deficit of an edge of the hull is less than `1 + 2 c` -/
theorem ex_lt (H : IsHullA τ T c Y R g) (h0 : 0 ≤ c) (hc : c < 1) {x u : Fin N} (e : T.edge x u) : ex c Y x u < 1 + 2 * c := by
  have p := H.toMetric.prod_lo h0 e
  unfold ex
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- `sum_ex` with a negative curvature `q`: a deficit is less than 3, so `a + 3 q ≥ 0` is enough. -/
theorem sum_exq (H : IsHullA τ T c Y R g) (sep : Sep c Y) (h0 : 0 ≤ c) (hc : c < 1)
    (w a q b m : ℤ) (ha : 0 ≤ a) (hq : 0 ≤ a + 3 * q)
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
    have qq : 0 ≤ (a:ℝ) + 3 * q := by exact_mod_cast hq
    have up : X x u < 3 := (ex_lt H h0 hc e).trans (by linarith)
    have k : 0 ≤ (a:ℝ) + q * X x u := by
      rcases le_total 0 (q:ℝ) with h | h
      · have := mul_nonneg h (x0 e); linarith
      · nlinarith
    have : a * X x u + q * (X x u)^2 = X x u * (a + q * X x u) := by ring
    rw [this]
    exact div_nonneg (mul_nonneg (x0 e) k) (by norm_num)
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
#print axioms Rows.sum_exq
