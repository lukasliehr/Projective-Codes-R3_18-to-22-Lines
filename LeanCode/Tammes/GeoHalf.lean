import Tammes.GeoHull
import Mathlib.Geometry.Euclidean.Triangle

/-! # The half angles of a spherical triangle

`a b c` are three unit vectors in a plane `⟪n, ·⟫ = s` with unit normal `n` and `s > 0`, `D = det3 a b c > 0`. With `u = ⟪b,c⟫`, `v = ⟪a,c⟫`,
`w = ⟪a,b⟫`:
* `cosR = D / √Γ`, `Γ = D² + 2 (1-u)(1-v)(1-w)`; this is `s`;
* `gam a b c`: the angle at `c` of the plane triangle, half of the central angle of the side `a b` at the circumcentre;
* `om R g = arctan ((1 + w - u - v) / D)`, a formula without any square root. -/

noncomputable section
open scoped RealInnerProductSpace
namespace Tammes.Half
open Real

def P (a b c : V) : ℝ := (1 - ⟪b, c⟫) * (1 - ⟪a, c⟫) * (1 - ⟪a, b⟫)
def G (a b c : V) : ℝ := det3 a b c ^ 2 + 2 * P a b c
def cosR (a b c : V) : ℝ := det3 a b c / √(G a b c)
/-- The circumradius -/
def rad (a b c : V) : ℝ := arccos (cosR a b c)
/-- Half of the central angle of the side `a b` -/
def gam (a b c : V) : ℝ := InnerProductGeometry.angle (a - c) (b - c)
def num (a b c : V) : ℝ := 1 + ⟪a, b⟫ - ⟪a, c⟫ - ⟪b, c⟫

theorem det3_rot (a b c : V) : det3 b c a = det3 a b c := by unfold det3; ring
theorem det3_swap (a b c : V) : det3 b a c = -det3 a b c := by unfold det3; ring
theorem rad_rot (a b c : V) : rad b c a = rad a b c := by
  unfold rad cosR G P
  rw [det3_rot, real_inner_comm a c, real_inner_comm a b]
  congr 4; ring

/-- The hypotheses on one face -/
structure Face (a b c : V) : Prop where
  a1 : ‖a‖ = 1
  b1 : ‖b‖ = 1
  c1 : ‖c‖ = 1
  ab : ⟪a, b⟫ < 1
  bc : ⟪b, c⟫ < 1
  ac : ⟪a, c⟫ < 1
  pos : 0 < det3 a b c

variable {a b c : V}

theorem Face.rot (F : Face a b c) : Face b c a :=
  ⟨F.b1, F.c1, F.a1, F.bc, by rw [real_inner_comm]; exact F.ac, by rw [real_inner_comm]; exact F.ab, by rw [det3_rot]; exact F.pos⟩

namespace Face
variable (F : Face a b c)
include F

theorem det_sq : det3 a b c ^ 2 = 1 - ⟪a, b⟫ ^ 2 - ⟪a, c⟫ ^ 2 - ⟪b, c⟫ ^ 2 + 2 * ⟪a, b⟫ * ⟪a, c⟫ * ⟪b, c⟫ :=
  PhysicalFace.oriented_sq a b c F.a1 F.b1 F.c1
theorem P_pos : 0 < P a b c := mul_pos (mul_pos (sub_pos.mpr F.bc) (sub_pos.mpr F.ac)) (sub_pos.mpr F.ab)
theorem G_pos : 0 < G a b c := add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos two_pos F.P_pos)
theorem cosR_pos : 0 < cosR a b c := div_pos F.pos (sqrt_pos.mpr F.G_pos)
theorem cosR_sq : cosR a b c ^ 2 * G a b c = det3 a b c ^ 2 := by
  rw [cosR, div_pow, sq_sqrt F.G_pos.le, div_mul_cancel₀ _ F.G_pos.ne']
theorem cosR_lt : cosR a b c < 1 := by
  have h := F.cosR_sq
  have g := F.G_pos
  have p := F.P_pos
  by_contra! k
  have : 1 ≤ cosR a b c ^ 2 := one_le_pow₀ k
  have e : G a b c = det3 a b c ^ 2 + 2 * P a b c := rfl
  nlinarith
theorem cos_rad : cos (rad a b c) = cosR a b c := cos_arccos (by linarith [F.cosR_pos]) F.cosR_lt.le
theorem rad_pos : 0 < rad a b c := arccos_pos.mpr F.cosR_lt
theorem rad_lt : rad a b c < π / 2 := arccos_lt_pi_div_two.mpr F.cosR_pos
theorem sin_rad_sq : sin (rad a b c) ^ 2 * G a b c = 2 * P a b c := by
  rw [sin_sq, F.cos_rad, sub_mul, F.cosR_sq, G]; ring

/-- The height of the plane is `cosR`. -/
theorem height {n : V} {s : ℝ} (hn : ‖n‖ = 1) (hs : 0 < s) (na : ⟪n, a⟫ = s) (nb : ⟪n, b⟫ = s) (nc : ⟪n, c⟫ = s) : s = cosR a b c := by
  have h := PhysicalFace.plane_identity n a b c hn F.a1 F.b1 F.c1 na nb nc
  dsimp only at h
  have e : s ^ 2 * G a b c = det3 a b c ^ 2 := by
    have d := F.det_sq
    unfold G P
    rw [d]
    linarith only [h]
  have k := F.cosR_sq
  have : s ^ 2 = cosR a b c ^ 2 := mul_right_cancel₀ F.G_pos.ne' (e.trans k.symm)
  exact (sq_eq_sq₀ hs.le F.cosR_pos.le).mp this

theorem norm_ac : ‖a - c‖ ^ 2 = 2 * (1 - ⟪a, c⟫) := by rw [norm_sub_sq_real, F.a1, F.c1]; ring
theorem norm_bc : ‖b - c‖ ^ 2 = 2 * (1 - ⟪b, c⟫) := by rw [norm_sub_sq_real, F.b1, F.c1]; ring
theorem ac_ne : a - c ≠ 0 := fun e => by
  have h := F.norm_ac
  rw [e, norm_zero] at h
  linarith [F.ac]
theorem bc_ne : b - c ≠ 0 := fun e => by
  have h := F.norm_bc
  rw [e, norm_zero] at h
  linarith [F.bc]
theorem L_pos : 0 < ‖a - c‖ * ‖b - c‖ := mul_pos (norm_pos_iff.mpr F.ac_ne) (norm_pos_iff.mpr F.bc_ne)
theorem L_sq : (‖a - c‖ * ‖b - c‖) ^ 2 = 4 * ((1 - ⟪a, c⟫) * (1 - ⟪b, c⟫)) := by rw [mul_pow, F.norm_ac, F.norm_bc]; ring
theorem cos_gam : cos (gam a b c) * (‖a - c‖ * ‖b - c‖) = num a b c := by
  rw [gam, InnerProductGeometry.cos_angle_mul_norm_mul_norm, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, F.c1,
    real_inner_comm b c, num]
  ring
theorem gam_nonneg : 0 ≤ sin (gam a b c) := sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
theorem sin_gam : sin (gam a b c) * (‖a - c‖ * ‖b - c‖) = √(G a b c) := by
  have h : (sin (gam a b c) * (‖a - c‖ * ‖b - c‖)) ^ 2 = G a b c := by
    have e := F.cos_gam
    rw [mul_pow, sin_sq, sub_mul, ← mul_pow, e, F.L_sq, one_mul, G, F.det_sq, P, num]
    ring
  rw [← h, sqrt_sq (mul_nonneg F.gam_nonneg F.L_pos.le)]
theorem sin_gam_pos : 0 < sin (gam a b c) :=
  pos_of_mul_pos_left (F.sin_gam ▸ sqrt_pos.mpr F.G_pos) F.L_pos.le
theorem gam_pos : 0 < gam a b c := (InnerProductGeometry.angle_nonneg _ _).lt_of_ne fun e => by
  have h := F.sin_gam_pos
  rw [gam, ← e, sin_zero] at h
  exact lt_irrefl _ h
theorem gam_lt : gam a b c < π := (InnerProductGeometry.angle_le_pi _ _).lt_of_ne fun e => by
  have h := F.sin_gam_pos
  rw [gam, e, sin_pi] at h
  exact lt_irrefl _ h

theorem prod : ⟪a, b⟫ = 1 - 2 * (sin (rad a b c) * sin (gam a b c)) ^ 2 := by
  have h1 := F.sin_rad_sq
  have h2 : sin (gam a b c) ^ 2 * (4 * ((1 - ⟪a, c⟫) * (1 - ⟪b, c⟫))) = G a b c := by
    rw [← F.L_sq, ← mul_pow, F.sin_gam, sq_sqrt F.G_pos.le]
  have q : 0 < (1 - ⟪a, c⟫) * (1 - ⟪b, c⟫) := mul_pos (sub_pos.mpr F.ac) (sub_pos.mpr F.bc)
  have h3 : (sin (rad a b c) * sin (gam a b c)) ^ 2 * 2 = 1 - ⟪a, b⟫ := by
    apply mul_right_cancel₀ (mul_pos two_pos q).ne'
    calc
      _ = sin (rad a b c) ^ 2 * (sin (gam a b c) ^ 2 * (4 * ((1 - ⟪a, c⟫) * (1 - ⟪b, c⟫)))) := by ring
      _ = 2 * P a b c := by rw [h2, h1]
      _ = _ := by unfold P; ring
  linarith

/-- The half angle without square roots -/
theorem om_eq : om (rad a b c) (gam a b c) = arctan (num a b c / det3 a b c) := by
  unfold om
  congr 1
  rw [F.cos_rad, cosR, ← F.sin_gam, ← F.cos_gam]
  have h1 := F.sin_gam_pos
  have h2 := F.L_pos
  have h3 := F.pos
  field_simp

theorem num_sq : det3 a b c ^ 2 + num a b c ^ 2 = 2 * ((1 - ⟪b, c⟫) * (1 - ⟪a, c⟫)) * (1 + ⟪a, b⟫) := by
  rw [F.det_sq, num]; ring

theorem gam_sum : gam a b c + gam b c a + gam c a b = π := by
  have ne1 : c ≠ a := fun e => F.ac_ne (by rw [e, sub_self])
  have ne2 : c ≠ b := fun e => F.bc_ne (by rw [e, sub_self])
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (V := V) (P := V) (p₁ := a) (p₂ := c) b ne1
  unfold EuclideanGeometry.angle at h
  simp only [vsub_eq_sub] at h
  unfold gam
  linarith

theorem one_add_pos : 0 < 1 + ⟪a, b⟫ := by
  have h := F.num_sq
  have q : 0 < (1 - ⟪b, c⟫) * (1 - ⟪a, c⟫) := mul_pos (sub_pos.mpr F.bc) (sub_pos.mpr F.ac)
  have d := pow_pos F.pos 2
  by_contra! k
  nlinarith [sq_nonneg (num a b c)]

/-- The angle at `b` is the sum of the half angles of the sides `a b` and `b c`. -/
theorem corner : angle ⟪a, c⟫ ⟪b, a⟫ ⟪b, c⟫ = om (rad a b c) (gam a b c) + om (rad b c a) (gam b c a) := by
  rw [F.om_eq, F.rot.om_eq, det3_rot a b c]
  have d := F.pos
  have hs1 := F.num_sq
  have hs2 := F.rot.num_sq
  rw [det3_rot a b c] at hs2
  have w1 := F.one_add_pos
  have w2 := F.rot.one_add_pos
  have u1 := sub_pos.mpr F.bc
  have v1 := sub_pos.mpr F.ac
  have z1 := sub_pos.mpr F.ab
  have ds := F.det_sq
  have e2 : num b c a = 1 + ⟪b, c⟫ - ⟪a, b⟫ - ⟪a, c⟫ := by rw [num, real_inner_comm a b, real_inner_comm a c]
  rw [real_inner_comm a b, real_inner_comm a c] at hs2
  rw [real_inner_comm a b]
  have e1 : num a b c = 1 + ⟪a, b⟫ - ⟪a, c⟫ - ⟪b, c⟫ := rfl
  have pq : det3 a b c ^ 2 - num a b c * num b c a = 2 * (1 - ⟪a, c⟫) * (⟪a, c⟫ - ⟪a, b⟫ * ⟪b, c⟫) := by rw [e1, e2, ds]; ring
  have sm : num a b c + num b c a = 2 * (1 - ⟪a, c⟫) := by rw [e1, e2]; ring
  generalize num a b c = p at *
  generalize num b c a = q at *
  generalize det3 a b c = D at *
  generalize ⟪a, c⟫ = v at *
  generalize ⟪a, b⟫ = w at *
  generalize ⟪b, c⟫ = u at *
  set α := arctan (p / D)
  set β := arctan (q / D)
  have lo : 0 < α + β := by
    have : -(q / D) < p / D := by rw [← neg_div, div_lt_div_iff_of_pos_right d]; linarith
    have := arctan_strictMono this
    rw [arctan_neg] at this
    linarith
  have hi : α + β < π := by linarith [arctan_lt_pi_div_two (p / D), arctan_lt_pi_div_two (q / D)]
  have sq1 (r : ℝ) : √(1 + (r / D) ^ 2) = √(D ^ 2 + r ^ 2) / D := by
    rw [show 1 + (r / D) ^ 2 = (D ^ 2 + r ^ 2) / D ^ 2 by field_simp, sqrt_div' _ (sq_nonneg _), sqrt_sq d.le]
  have r1 : 0 < √(D ^ 2 + p ^ 2) := sqrt_pos.mpr (by positivity)
  have r2 : 0 < √(D ^ 2 + q ^ 2) := sqrt_pos.mpr (by positivity)
  have root : √(D ^ 2 + p ^ 2) * √(D ^ 2 + q ^ 2) = 2 * (1 - v) * √((1 - w ^ 2) * (1 - u ^ 2)) := by
    rw [← sqrt_mul (by positivity), hs1, hs2,
      show 2 * ((1 - u) * (1 - v)) * (1 + w) * (2 * ((1 - v) * (1 - w)) * (1 + u)) = (2 * (1 - v)) ^ 2 * ((1 - w ^ 2) * (1 - u ^ 2)) by ring,
      sqrt_mul (sq_nonneg _), sqrt_sq (by linarith)]
  have r3 : 0 < √((1 - w ^ 2) * (1 - u ^ 2)) := by
    apply sqrt_pos.mpr
    rw [show (1 - w ^ 2) * (1 - u ^ 2) = ((1 - w) * (1 + w)) * ((1 - u) * (1 + u)) by ring]
    positivity
  have cs : cos (α + β) = (v - w * u) / √((1 - w ^ 2) * (1 - u ^ 2)) := by
    rw [cos_add, cos_arctan, cos_arctan, sin_arctan, sin_arctan, sq1, sq1]
    calc
      _ = (D ^ 2 - p * q) / (√(D ^ 2 + p ^ 2) * √(D ^ 2 + q ^ 2)) := by field_simp
      _ = _ := by rw [pq, root]; field_simp
  unfold angle
  rw [← cs, arccos_cos lo.le hi.le]

end Face

/-- Convexity at the edge `a b` between the faces `a b c` and `b a d` -/
theorem conv {a b c d n : V} {s : ℝ} (F : Face a b c) (H : Face b a d) (s0 : 0 < s)
    (na : ⟪n, a⟫ = s) (nb : ⟪n, b⟫ = s) (nc : ⟪n, c⟫ = s) (nd : ⟪n, d⟫ ≤ s) :
    0 ≤ om (rad a b c) (gam a b c) + om (rad b a d) (gam b a d) := by
  have sg : det3 a b d = -det3 b a d := by rw [det3_swap a b d, neg_neg]
  have opp : PhysicalFace.oriented a b c * PhysicalFace.oriented a b d < 0 := by
    change det3 a b c * det3 a b d < 0
    rw [sg]; nlinarith [mul_pos F.pos H.pos]
  have h := PhysicalFace.normal_comparison a b c d n F.a1 F.b1 s0 na nb nc nd (by linarith [F.one_add_pos]) opp
  change 0 ≤ num a b c / |det3 a b c| + num a b d / |det3 a b d| at h
  rw [sg, abs_neg, abs_of_pos F.pos, abs_of_pos H.pos] at h
  have e : num b a d = num a b d := by unfold num; rw [real_inner_comm a b]; ring
  rw [F.om_eq, H.om_eq, e]
  have k : -(num a b d / det3 b a d) ≤ num a b c / det3 a b c := by linarith
  have := arctan_strictMono.monotone k
  rw [arctan_neg] at this
  linarith

end Tammes.Half
