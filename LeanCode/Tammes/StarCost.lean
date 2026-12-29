import Tammes.StarSum
import Tammes.MainGrid

/-! # The common cost of the faces of a hull

`cost`: the cost of a face, `2 S ∑ ω - q ∑ x² ω + (q/2) ∑ x² Ω - b - e ∑ lo (θ - an)` in units of `2^-16`: `ω` is the signed half angle at a side,
`Ω ≥ 0` the sum of the two half angles of an edge, `θ` the angle of a corner, `lo v` between 0 and 1. `cost_pos`: it is nonnegative. `ds_cost`: the sum over all faces. `face_ge`: a bound
`FB` of three sides is a lower bound of the cost of one face in terms of the ends `rho` of the sides; the two ends of an edge together are at least the weight times `Ω` (`rho_pair`). -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Tammes.Star
open Hull27 Hull27.Atlas
variable {nv : ℕ} {T : Atlas nv}

/-- coefficients of an edge: linear, quadratic, transfer -/
abbrev Ed := ℤ × ℤ × ℤ
/-- the edge in the other direction -/
def Ed.rev (E : Ed) : Ed := (E.1, E.2.1, -E.2.2)
/-- the side with the weight `m` -/
def sd (m : ℤ) (E : Ed) : ℤ × ℤ × ℤ × ℤ := (m, E.1, E.2.1, E.2.2)

/-- **The bound of a face**: three sides, and the corners marked by `true` pay `e (θ - an)` if this is positive. The corner 0 lies between the sides 2 and 0, 1 between 0 and 1, 2 between 1 and 2. -/
def FB (c0 : ℝ) (e an : ℤ) (f0 f1 f2 : ℤ × ℤ × ℤ × ℤ) (m0 m1 m2 : Bool) (M : ℤ) : Prop := ∀ R g0 g1 g2 : ℝ, Tile c0 c0 R g0 g1 g2 →
  2 ^ 16 * (side c0 f0.1 f0.2.1 f0.2.2.1 f0.2.2.2 R g0 + side c0 f1.1 f1.2.1 f1.2.2.1 f1.2.2.2 R g1 + side c0 f2.1 f2.2.1 f2.2.2.1 f2.2.2.2 R g2)
    + e * ((if m0 then max 0 (2 ^ 16 * (om R g2 + om R g0) - an) else 0) + (if m1 then max 0 (2 ^ 16 * (om R g0 + om R g1) - an) else 0)
      + if m2 then max 0 (2 ^ 16 * (om R g1 + om R g2) - an) else 0) ≤ M

variable (T) (c0 : ℝ) (R g : Fin nv → Fin nv → ℝ) (S q b e an : ℤ) (lo : Fin nv → ℝ)
/-- the signed half angle in units of `2^-16` -/
def oo (x u : Fin nv) : ℝ := 2 ^ 16 * om (R x u) (g x u)
/-- the coordinate of an edge -/
def xx (x u : Fin nv) : ℝ := xs c0 (R x u) (g x u)
/-- the angle at `x` in the face on the left of `x → u`, minus the anchor -/
def kap (x u : Fin nv) : ℝ := lo x * (oo R g x u + oo R g (T.turn x u) x - an)
/-- the share of a side -/
def shr (x u : Fin nv) : ℝ := 2 * S * oo R g x u - q * xx c0 R g x u ^ 2 * oo R g x u + q / 2 * (xx c0 R g x u ^ 2 * (oo R g x u + oo R g u x)) - b / 3 - e * kap T R g an lo x u
/-- **the cost of the face on the left of `x → u`** -/
def cost (x u : Fin nv) : ℝ := shr T c0 R g S q b e an lo x u + shr T c0 R g S q b e an lo u (T.turn x u) + shr T c0 R g S q b e an lo (T.turn x u) x
/-- what the end of a side with the weight `m` gives -/
def rho (m : ℤ) (E : Ed) (x u : Fin nv) : ℝ := m * oo R g x u + (E.1 * xx c0 R g x u + (E.2.1 - q) * xx c0 R g x u ^ 2) * oo R g x u + 2 ^ 16 * E.2.2 * xx c0 R g x u
  + q / 2 * (xx c0 R g x u ^ 2 * (oo R g x u + oo R g u x))
variable {T c0 R g S q b e an lo} {Y : Fin nv → V}

/-- the hypotheses on a hull -/
structure Hyp (T : Atlas nv) (c0 : ℝ) (Y : Fin nv → V) (R g : Fin nv → Fin nv → ℝ) (q e : ℤ) (lo : Fin nv → ℝ) : Prop where
  r : T.Regular
  M : Metric T c0 Y R g
  s : Sep c0 Y
  c1 : c0 < 1
  q0 : 0 ≤ q
  e0 : 0 ≤ e
  l0 : ∀ v, 0 ≤ lo v
  l1 : ∀ v, lo v ≤ 1

variable (H : Hyp T c0 Y R g q e lo)
include H

theorem Hyp.x0 {x u : Fin nv} (h : T.edge x u) : 0 ≤ xx c0 R g x u := by
  unfold xx xs
  rw [← H.M.prd_eq h]
  exact div_nonneg (sub_nonneg.mpr (H.s.2 _ _ (H.r.ne h))) (by linarith [H.c1])
theorem Hyp.xr {x u : Fin nv} (h : T.edge x u) : xx c0 R g u x = xx c0 R g x u := by unfold xx xs; rw [H.M.prd_rev H.r h]
theorem Hyp.conv {x u : Fin nv} (h : T.edge x u) : 0 ≤ oo R g x u + oo R g u x := by
  unfold oo; have := H.M.conv x u h; linarith
theorem Hyp.ang (x : Fin nv) : ∑ u ∈ T.nbr x, (oo R g x u + oo R g u x) = 2 * (2 ^ 16 * Real.pi) := by
  have := H.M.sum x
  unfold oo
  simp only [← mul_add]; rw [← mul_sum, this]; ring

/-- the two ends of an edge -/
theorem Hyp.rho_pair {x u : Fin nv} (h : T.edge x u) {m : ℤ} {E : Ed} (h1 : 0 ≤ E.1) (h2 : 0 ≤ E.2.1) :
    m * (oo R g x u + oo R g u x) ≤ rho c0 R g q m E x u + rho c0 R g q m E.rev u x := by
  unfold rho Ed.rev
  rw [H.xr h]
  have a := H.x0 h
  have c := H.conv h
  have h1 : (0 : ℝ) ≤ E.1 := by exact_mod_cast h1
  have h2 : (0 : ℝ) ≤ E.2.1 := by exact_mod_cast h2
  have := mul_nonneg (add_nonneg (mul_nonneg h1 a) (mul_nonneg h2 (sq_nonneg (xx c0 R g x u)))) c
  push_cast
  linarith
/-- a side on the boundary -/
theorem Hyp.rho_free {x u : Fin nv} (h : T.edge x u) : 0 ≤ rho c0 R g q 0 (0, q, 0) x u := by
  unfold rho
  have c := H.conv h
  have q0 : (0 : ℝ) ≤ q := by exact_mod_cast H.q0
  have := mul_nonneg (div_nonneg q0 (by norm_num : (0 : ℝ) ≤ 2)) (mul_nonneg (sq_nonneg (xx c0 R g x u)) c)
  push_cast; linarith

theorem Hyp.kap_le {x u y : Fin nv} (t : T.Tri x u y) : e * kap T R g an lo x u ≤ e * max 0 (2 ^ 16 * (om (R x u) (g y x) + om (R x u) (g x u)) - an) := by
  have e0 : (0 : ℝ) ≤ e := by exact_mod_cast H.e0
  refine mul_le_mul_of_nonneg_left ?_ e0
  have R1 : R y x = R x u := (H.M.R_tri t.rot).trans (H.M.R_tri t)
  unfold kap oo
  rw [t.a.next, R1, ← mul_add, add_comm (om (R x u) (g x u))]
  generalize 2 ^ 16 * (om (R x u) (g y x) + om (R x u) (g x u)) - (an : ℝ) = z
  rcases le_total 0 z with h | h
  · exact (mul_le_of_le_one_left h (H.l1 x)).trans (le_max_right _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos (H.l0 x) h).trans (le_max_left _ _)

/-- **One face.** `w0, w1, w2` the weights of the sides; the corners without mark remain. -/
theorem Hyp.face_ge {x u y : Fin nv} (t : T.Tri x u y) {w0 w1 w2 : ℤ} {E0 E1 E2 : Ed} {m0 m1 m2 : Bool} {M : ℤ}
    (h : FB c0 e an (sd (w0 - 2 * S) E0) (sd (w1 - 2 * S) E1) (sd (w2 - 2 * S) E2) m0 m1 m2 M) :
    rho c0 R g q w0 E0 x u + rho c0 R g q w1 E1 u y + rho c0 R g q w2 E2 y x - b - M - e * (if m0 then 0 else kap T R g an lo x u) - e * (if m1 then 0 else kap T R g an lo u y)
      - e * (if m2 then 0 else kap T R g an lo y x) ≤ cost T c0 R g S q b e an lo x u := by
  have h := h _ _ _ _ (H.M.tile H.r H.s t)
  have R1 : R u y = R x u := H.M.R_tri t
  have R2 : R y x = R x u := (H.M.R_tri t.rot).trans R1
  have k0 := H.kap_le (an := an) t
  have k1 := H.kap_le (an := an) t.rot
  have k2 := H.kap_le (an := an) t.rot.rot
  rw [R1] at k1; rw [R2] at k2
  have a0 : e * kap T R g an lo x u ≤ e * (if m0 then max 0 (2 ^ 16 * (om (R x u) (g y x) + om (R x u) (g x u)) - an) else 0) + e * (if m0 then 0 else kap T R g an lo x u) := by
    cases m0 <;> simp; exact k0
  have a1 : e * kap T R g an lo u y ≤ e * (if m1 then max 0 (2 ^ 16 * (om (R x u) (g x u) + om (R x u) (g u y)) - an) else 0) + e * (if m1 then 0 else kap T R g an lo u y) := by
    cases m1 <;> simp; exact k1
  have a2 : e * kap T R g an lo y x ≤ e * (if m2 then max 0 (2 ^ 16 * (om (R x u) (g u y) + om (R x u) (g y x)) - an) else 0) + e * (if m2 then 0 else kap T R g an lo y x) := by
    cases m2 <;> simp; exact k2
  generalize (if m0 then max 0 (2 ^ 16 * (om (R x u) (g y x) + om (R x u) (g x u)) - an) else (0 : ℝ)) = A0 at h a0
  generalize (if m1 then max 0 (2 ^ 16 * (om (R x u) (g x u) + om (R x u) (g u y)) - an) else (0 : ℝ)) = A1 at h a1
  generalize (if m2 then max 0 (2 ^ 16 * (om (R x u) (g u y) + om (R x u) (g y x)) - an) else (0 : ℝ)) = A2 at h a2
  have ex : xx c0 R g x u = xs c0 (R x u) (g x u) := rfl
  have eu : xx c0 R g u y = xs c0 (R x u) (g u y) := by unfold xx; rw [R1]
  have ey : xx c0 R g y x = xs c0 (R x u) (g y x) := by unfold xx; rw [R2]
  have ox : oo R g x u = 2 ^ 16 * om (R x u) (g x u) := rfl
  have ou : oo R g u y = 2 ^ 16 * om (R x u) (g u y) := by unfold oo; rw [R1]
  have oy : oo R g y x = 2 ^ 16 * om (R x u) (g y x) := by unfold oo; rw [R2]
  unfold cost shr
  rw [t.a.next]
  unfold side sd at h
  rw [← ex, ← eu, ← ey] at h
  unfold rho
  have o1 : om (R x u) (g x u) = oo R g x u / 2 ^ 16 := by rw [ox]; ring
  have o2 : om (R x u) (g u y) = oo R g u y / 2 ^ 16 := by rw [ou]; ring
  have o3 : om (R x u) (g y x) = oo R g y x / 2 ^ 16 := by rw [oy]; ring
  push_cast at h
  rw [o1, o2, o3] at h
  linarith

/-- the cost is nonnegative -/
theorem Hyp.pos (h : FB c0 e an (-(2 * S), 0, q, 0) (-(2 * S), 0, q, 0) (-(2 * S), 0, q, 0) true true true (-b)) : Cost T (cost T c0 R g S q b e an lo) where
  rot x u h := by
    unfold cost
    rw [(H.r.corner h).b.next]; ring
  pos x u k := by
    have t := H.r.corner k
    have := H.face_ge (b := b) (an := an) t (S := S) (w0 := 0) (w1 := 0) (w2 := 0) (E0 := (0, q, 0)) (E1 := (0, q, 0)) (E2 := (0, q, 0)) (m0 := true) (m1 := true) (m2 := true) (M := -b)
      (by simpa [sd] using h)
    have a := H.rho_free t.xu
    have b := H.rho_free t.uy
    have c := H.rho_free t.yx
    simp only [if_true, mul_zero, sub_zero] at this
    push_cast at this; linarith

/-- the corners of a star -/
theorem Hyp.kap_sum (v : Fin nv) : ∑ x ∈ T.nbr v, kap T R g an lo v x = lo v * (2 * (2 ^ 16 * Real.pi) - an * (T.nbr v).card) := by
  unfold kap
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, nbr_next H.r v fun x => oo R g x v, ← sum_add_distrib, H.ang, sum_const, nsmul_eq_mul]; ring

/-- **The sum of the costs of all faces**, every face three times. -/
theorem Hyp.sum : ds T (cost T c0 R g S q b e an lo) = 3 * (2 * S * (2 ^ 16 * Real.pi * nv) - e * ∑ v, lo v * (2 * (2 ^ 16 * Real.pi) - an * (T.nbr v).card))
    - b * ∑ v, ((T.nbr v).card : ℝ) := by
  have r := H.r
  have a1 : ds T (oo R g) = 2 ^ 16 * Real.pi * nv := by
    have : ds T (fun x u => oo R g x u + oo R g u x) = 2 * (2 ^ 16 * Real.pi) * nv := by
      unfold ds; rw [sum_congr rfl fun x _ => H.ang x, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [ds_add, ds_rev r (oo R g)] at this; linarith
  have a2 : ds T (fun x u => xx c0 R g x u ^ 2 * (oo R g x u + oo R g u x)) = 2 * ds T fun x u => xx c0 R g x u ^ 2 * oo R g x u := by
    have : ds T (fun x u => xx c0 R g x u ^ 2 * oo R g u x) = ds T fun x u => xx c0 R g x u ^ 2 * oo R g x u := by
      rw [← ds_rev r]; exact ds_congr fun x u k => by rw [H.xr k]
    simp only [mul_add]; rw [ds_add, this]; ring
  have a3 : ds T (kap T R g an lo) = ∑ v, lo v * (2 * (2 ^ 16 * Real.pi) - an * (T.nbr v).card) := sum_congr rfl fun v _ => H.kap_sum v
  have a4 : ds T (fun _ _ => (1 : ℝ)) = ∑ v, ((T.nbr v).card : ℝ) := by unfold ds; simp
  have e1 : ds T (shr T c0 R g S q b e an lo) = 2 * S * ds T (oo R g) - q * ds T (fun x u => xx c0 R g x u ^ 2 * oo R g x u)
      + q / 2 * ds T (fun x u => xx c0 R g x u ^ 2 * (oo R g x u + oo R g u x)) - b / 3 * ds T (fun _ _ => (1 : ℝ)) - e * ds T (kap T R g an lo) := by
    rw [← ds_mul, ← ds_mul, ← ds_mul, ← ds_mul, ← ds_mul, ← ds_sub, ← ds_add, ← ds_sub, ← ds_sub]
    exact ds_congr fun x u _ => by unfold shr; ring
  have e2 : ds T (cost T c0 R g S q b e an lo) = 3 * ds T (shr T c0 R g S q b e an lo) := ds_three r _
  rw [e2, e1, a1, a2, a3, a4]; ring

end Tammes.Star
