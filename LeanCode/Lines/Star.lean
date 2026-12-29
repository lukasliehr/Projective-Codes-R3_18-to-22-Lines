import Lines.Total
import Tammes.GeoClique

namespace Rows
open Tammes Hull27 Lines Finset
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {Y : Fin N → V}
  {R g : Fin N → Fin N → ℝ} {c : ℝ}

/-- Sum a corner price around a closed link. Each incident edge occurs twice and
each opposite edge occurs once. The angle multiplier may have either sign. -/
theorem sum_star (H : IsHullA τ T c Y R g) (sep : Sep c Y)
    (u : Fin N) (k b a m : ℤ)
    (tile : TileBound c (k,0,0,-b) (k,0,0,-b) (0,0,0,-a) m) :
    2 * Real.pi * k - 2*b*(∑ x ∈ T.nbr u, ex c Y u x)
      - a*(∑ x ∈ T.nbr u, ex c Y (T.turn x u) x) ≤ (T.nbr u).card * (m / 65536 : ℝ) := by
  classical
  have val {x v} (e : T.edge x v) : xs c (R x v) (g x v) = ex c Y x v := by
    unfold ex xs
    rw [H.toMetric.prd_eq e]
  have atCorner (x) (hx : x ∈ T.nbr u) :
      k * IsHull.crn T R g u x - b*(ex c Y u x + ex c Y u (T.turn x u))
        - a*ex c Y (T.turn x u) x ≤ (m / 65536 : ℝ) := by
    have t := H.reg.corner (H.reg.rev (Atlas.mem_nbr.mp hx))
    have h := tile _ _ _ _ (H.toMetric.tile H.reg sep t)
    simp only [side, Int.cast_zero, Int.cast_neg, zero_mul, add_zero, zero_add] at h
    rw [val t.xu, ← H.toMetric.R_tri t, val t.uy, ← H.toMetric.R_tri t.rot, val t.yx,
      H.toMetric.R_tri t.rot, H.toMetric.R_tri t] at h
    unfold IsHull.crn
    rw [H.toMetric.R_tri t]
    rw [show ex c Y u x = ex c Y x u by unfold ex; rw [real_inner_comm (Y u) (Y x)]]
    norm_num at h
    linarith only [h]
  have h := sum_le_sum atCorner
  simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at h
  rw [H.toIsHull.crn_sum u, H.reg.sum_turn u (ex c Y u)] at h
  linarith only [h]
#print axioms sum_star
end Rows
