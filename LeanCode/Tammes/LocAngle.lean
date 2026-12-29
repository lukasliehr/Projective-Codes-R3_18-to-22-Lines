import Tammes.GeoInterface

/-! # Local uniqueness, part 1: the angle of a spherical triangle as a function of the three inner products

`x, y, z` are the inner products of a corner `a` of the face `a b c`: `x = ⟪b,c⟫` (opposite side), `y = ⟪a,b⟫`, `z = ⟪a,c⟫`.
First and second derivatives along a line in the inner products. -/

noncomputable section
namespace Tammes.Loc
open Real

/-- the Gram determinant -/
def D (x y z : ℝ) : ℝ := 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2
/-- the three functions in which all first derivatives of angles are linear -/
def S (x y z : ℝ) : ℝ := (√(D x y z))⁻¹
def P (x y z : ℝ) : ℝ := (y - x * z) / (1 - x ^ 2) * S x y z
def Q (x y z : ℝ) : ℝ := (z - x * y) / (1 - x ^ 2) * S x y z

structure Good (x y z : ℝ) : Prop where
  d : 0 < D x y z
  x : 0 < 1 - x ^ 2
  y : 0 < 1 - y ^ 2
  z : 0 < 1 - z ^ 2

theorem Good.rot {x y z : ℝ} (h : Good x y z) : Good y z x := ⟨by have := h.d; unfold D at *; linarith, h.y, h.z, h.x⟩
theorem D_rot (x y z : ℝ) : D z x y = D x y z := by unfold D; ring
theorem D_swap (x y z : ℝ) : D x z y = D x y z := by unfold D; ring
theorem S_pos {x y z : ℝ} (h : 0 < D x y z) : 0 < S x y z := inv_pos.mpr (sqrt_pos.mpr h)
theorem S_sq {x y z : ℝ} (h : 0 < D x y z) : S x y z ^ 2 * D x y z = 1 := by
  unfold S; rw [inv_pow, sq_sqrt h.le, inv_mul_cancel₀ h.ne']

variable {x y z : ℝ → ℝ} {x' y' z' s : ℝ}

theorem hasDerivAt_D (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) (hz : HasDerivAt z z' s) :
    HasDerivAt (fun t => D (x t) (y t) (z t))
      (-2 * ((x s - y s * z s) * x' + (y s - x s * z s) * y' + (z s - x s * y s) * z')) s := by
  unfold D
  exact (((((hx.const_mul 2).fun_mul hy).fun_mul hz).const_add 1 |>.fun_sub (hx.fun_pow 2)).fun_sub (hy.fun_pow 2) |>.fun_sub (hz.fun_pow 2)).congr_deriv (by push_cast; ring)

theorem hasDerivAt_S (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) (hz : HasDerivAt z z' s) (h : 0 < D (x s) (y s) (z s)) :
    HasDerivAt (fun t => S (x t) (y t) (z t))
      (S (x s) (y s) (z s) ^ 3 * ((x s - y s * z s) * x' + (y s - x s * z s) * y' + (z s - x s * y s) * z')) s := by
  have d := (((hasDerivAt_D hx hy hz).sqrt h.ne').fun_inv (sqrt_pos.mpr h).ne')
  unfold S
  refine d.congr_deriv ?_
  have h0 := (sqrt_pos.mpr h).ne'
  field_simp

/-- the derivative of the angle at the corner -/
theorem hasDerivAt_angle (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) (hz : HasDerivAt z z' s) (h : Good (x s) (y s) (z s)) :
    HasDerivAt (fun t => angle (x t) (y t) (z t))
      (S (x s) (y s) (z s) * (-x' + (z s - x s * y s) / (1 - y s ^ 2) * y' + (y s - x s * z s) / (1 - z s ^ 2) * z')) s := by
  have hm : 0 < (1 - y s ^ 2) * (1 - z s ^ 2) := mul_pos h.y h.z
  have r0 := sqrt_pos.mpr hm
  have r2 := sq_sqrt hm.le
  have d0 := sqrt_pos.mpr h.d
  have d2 := sq_sqrt h.d.le
  set r := √((1 - y s ^ 2) * (1 - z s ^ 2)) with hr
  set q := √(D (x s) (y s) (z s)) with hq
  have key : D (x s) (y s) (z s) = (1 - y s ^ 2) * (1 - z s ^ 2) - (x s - y s * z s) ^ 2 := by unfold D; ring
  have e1 : 1 - ((x s - y s * z s) / r) ^ 2 = (q / r) ^ 2 := by
    rw [div_pow, div_pow, r2, d2, key, eq_div_iff hm.ne', sub_mul, div_mul_cancel₀ _ hm.ne', one_mul]
  have q1 : 0 < q / r := div_pos d0 r0
  have ne1 : (x s - y s * z s) / r ≠ -1 := fun e => by rw [e] at e1; nlinarith [pow_pos q1 2]
  have ne2 : (x s - y s * z s) / r ≠ 1 := fun e => by rw [e] at e1; nlinarith [pow_pos q1 2]
  have dn := hx.fun_sub (hy.fun_mul hz)
  have dm := (((hy.fun_pow 2).const_sub 1).fun_mul ((hz.fun_pow 2).const_sub 1)).sqrt hm.ne'
  have d := (hasDerivAt_arccos ne1 ne2).comp s (dn.fun_div dm r0.ne')
  unfold angle
  refine d.congr_deriv ?_
  simp only [← hr]
  rw [e1, sqrt_sq q1.le]
  have y0 := h.y.ne'
  have z0 := h.z.ne'
  unfold S
  rw [← hq]
  field_simp
  rw [r2]
  push_cast
  ring

/-! ## Second derivatives -/

def Sx (x y z : ℝ) : ℝ := (x - y * z) * S x y z ^ 3
def Sy (x y z : ℝ) : ℝ := (y - x * z) * S x y z ^ 3
def Sz (x y z : ℝ) : ℝ := (z - x * y) * S x y z ^ 3
def al (x y z : ℝ) : ℝ := (y - x * z) / (1 - x ^ 2)
def Px (x y z : ℝ) : ℝ := (2 * x * al x y z - z) / (1 - x ^ 2) * S x y z + al x y z * Sx x y z
def Py (x y z : ℝ) : ℝ := 1 / (1 - x ^ 2) * S x y z + al x y z * Sy x y z
def Pz (x y z : ℝ) : ℝ := -x / (1 - x ^ 2) * S x y z + al x y z * Sz x y z

theorem S_swap (x y z : ℝ) : S x z y = S x y z := by unfold S; rw [D_swap]
theorem Q_eq (x y z : ℝ) : Q x y z = P x z y := by unfold Q P; rw [S_swap]

theorem hasDerivAt_P (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) (hz : HasDerivAt z z' s) (h : 0 < D (x s) (y s) (z s)) (m : 0 < 1 - x s ^ 2) :
    HasDerivAt (fun t => P (x t) (y t) (z t))
      (Px (x s) (y s) (z s) * x' + Py (x s) (y s) (z s) * y' + Pz (x s) (y s) (z s) * z') s := by
  have d := ((hy.fun_sub (hx.fun_mul hz)).fun_div ((hx.fun_pow 2).const_sub 1) m.ne').fun_mul (hasDerivAt_S hx hy hz h)
  unfold P
  refine d.congr_deriv ?_
  unfold Px Py Pz Sx Sy Sz al
  have m0 := m.ne'
  generalize S (x s) (y s) (z s) = q
  field_simp
  push_cast
  ring

theorem hasDerivAt_Q (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) (hz : HasDerivAt z z' s) (h : 0 < D (x s) (y s) (z s)) (m : 0 < 1 - x s ^ 2) :
    HasDerivAt (fun t => Q (x t) (y t) (z t))
      (Px (x s) (z s) (y s) * x' + Pz (x s) (z s) (y s) * y' + Py (x s) (z s) (y s) * z') s := by
  simp only [Q_eq]
  exact (hasDerivAt_P hx hz hy (by rwa [D_swap]) m).congr_deriv (by ring)

/-- coefficient of the opposite side in the first derivative of `wa * (angle at a) + wb * (angle at b) + wc * (angle at c)` -/
def F (wa wb wc x y z : ℝ) : ℝ := wb * P x y z + wc * Q x y z - wa * S x y z
/-- its derivative in a direction -/
def H (wa wb wc x y z dx dy dz : ℝ) : ℝ :=
  (wb * Px x y z + wc * Px x z y - wa * Sx x y z) * dx + (wb * Py x y z + wc * Pz x z y - wa * Sy x y z) * dy
    + (wb * Pz x y z + wc * Py x z y - wa * Sz x y z) * dz

theorem hasDerivAt_F (wa wb wc : ℝ) (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) (hz : HasDerivAt z z' s) (h : 0 < D (x s) (y s) (z s))
    (m : 0 < 1 - x s ^ 2) :
    HasDerivAt (fun t => F wa wb wc (x t) (y t) (z t)) (H wa wb wc (x s) (y s) (z s) x' y' z') s := by
  unfold F
  refine ((((hasDerivAt_P hx hy hz h m).const_mul wb).fun_add ((hasDerivAt_Q hx hy hz h m).const_mul wc)).fun_sub
    ((hasDerivAt_S hx hy hz h).const_mul wa)).congr_deriv ?_
  unfold H Sx Sy Sz; ring

/-- the three corners of one face together -/
theorem face_deriv (wa wb wc : ℝ) {p q r : ℝ → ℝ} {p' q' r' : ℝ} (hp : HasDerivAt p p' s) (hq : HasDerivAt q q' s) (hr : HasDerivAt r r' s)
    (h : Good (p s) (r s) (q s)) :
    HasDerivAt (fun t => wa * angle (p t) (r t) (q t) + wb * angle (q t) (p t) (r t) + wc * angle (r t) (q t) (p t))
      (F wa wb wc (p s) (r s) (q s) * p' + F wb wc wa (q s) (p s) (r s) * q' + F wc wa wb (r s) (q s) (p s) * r') s := by
  have h2 : Good (q s) (p s) (r s) := ⟨by rw [D_rot]; exact h.d, h.z, h.x, h.y⟩
  have h3 : Good (r s) (q s) (p s) := ⟨by rw [D_rot]; exact h2.d, h2.z, h2.x, h2.y⟩
  refine ((((hasDerivAt_angle hp hr hq h).const_mul wa).fun_add ((hasDerivAt_angle hq hp hr h2).const_mul wb)).fun_add
    ((hasDerivAt_angle hr hq hp h3).const_mul wc)).congr_deriv ?_
  have e2 : S (q s) (p s) (r s) = S (p s) (r s) (q s) := by unfold S; rw [D_rot]
  have e3 : S (r s) (q s) (p s) = S (p s) (r s) (q s) := by unfold S; rw [D_rot, D_rot]
  unfold F P Q
  rw [e2, e3]
  ring

/-- Taylor's formula with the remainder as a mean value, for a function with equal values at the ends -/
theorem taylor2 {f g h : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (g t) t) (hg : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt g (h t) t)
    (e : f 1 = f 0) : ∃ t ∈ Set.Icc (0:ℝ) 1, g 0 + h t / 2 = 0 := by
  have hu : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt (fun t => f t + (1 - t) * g t - (1 - t) ^ 2 * g 0) ((1 - t) * (h t + 2 * g 0)) t := fun t ht => by
    have a := (hasDerivAt_id' t).const_sub 1
    exact (((hf t ht).fun_add (a.fun_mul (hg t ht))).fun_sub ((a.fun_pow 2).mul_const (g 0))).congr_deriv (by push_cast; ring)
  obtain ⟨t, ht, h0⟩ := exists_hasDerivAt_eq_zero (f' := fun t => (1 - t) * (h t + 2 * g 0)) zero_lt_one
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt) (by simp [e]) (fun t ht => hu t (Set.Ioo_subset_Icc_self ht))
  refine ⟨t, Set.Ioo_subset_Icc_self ht, ?_⟩
  have := (mul_eq_zero.mp h0).resolve_left (by linarith [ht.2])
  linarith

end Tammes.Loc
