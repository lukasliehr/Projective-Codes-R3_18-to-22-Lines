import Lines.TriDir

/-! # An approximate square root in the angle of a corner

`angle_near`: if `s` replaces `U sqrt D` and `s^2`, `U^2 D` agree up to the factor `1 + e`, the angle `j arctan (1/8) + arctan ((s C - t S) / (t C + s S))` has an error of at most `e / 4`. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Real Set

theorem near_aux {t d s e : ℝ} (d0 : 0 < d) (s0 : 0 < s) (e0 : 0 ≤ e) (h1 : s ^ 2 ≤ d ^ 2 * (1 + e)) (h2 : d ^ 2 ≤ s ^ 2 * (1 + e)) : |t| * |d - s| * 4 ≤ e * (t ^ 2 + d * s) := by
  have t0 := abs_nonneg t
  have t2 : |t| ^ 2 = t ^ 2 := sq_abs t
  rcases le_total d s with h | h
  · have a : (s - d) * 2 ≤ e * d := by
      have : (s - d) * (2 * d) ≤ (e * d) * d := by nlinarith
      nlinarith [le_of_mul_le_mul_right (by linarith : (s - d) * 2 * d ≤ (e * d) * d) d0]
    rw [abs_of_nonpos (show d - s ≤ 0 by linarith), ← t2]
    have b := mul_le_mul_of_nonneg_left a t0
    have c : 2 * (|t| * d) ≤ |t| ^ 2 + d * s := by nlinarith [sq_nonneg (|t| - d), mul_le_mul_of_nonneg_left h d0.le]
    nlinarith [mul_le_mul_of_nonneg_left c e0]
  · have a : (d - s) * 2 ≤ e * s := by
      have : (d - s) * (2 * s) ≤ (e * s) * s := by nlinarith
      nlinarith [le_of_mul_le_mul_right (by linarith : (d - s) * 2 * s ≤ (e * s) * s) s0]
    rw [abs_of_nonneg (show 0 ≤ d - s by linarith), ← t2]
    have b := mul_le_mul_of_nonneg_left a t0
    have c : 2 * (|t| * s) ≤ |t| ^ 2 + d * s := by nlinarith [sq_nonneg (|t| - s), mul_le_mul_of_nonneg_left h s0.le]
    nlinarith [mul_le_mul_of_nonneg_left c e0]

/-- `δ` is small if its direction is `(p, q)` with small `q / p` -/
theorem small_dir {δ K p q b : ℝ} (hδ : |δ| ≤ 3 * π / 2) (K0 : 0 < K) (p0 : 0 < p) (hp : p = K * cos δ) (hq : q = K * sin δ) (h : |q| ≤ b * p) : |δ| ≤ b := by
  have c0 : 0 < cos |δ| := by rw [cos_abs]; exact pos_of_mul_pos_right (hp ▸ p0) K0.le
  have lt : |δ| < π / 2 := by
    by_contra n
    exact absurd (cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp n) (by linarith)) (not_le.mpr c0)
  have k := le_tan (abs_nonneg δ) lt
  rw [tan_eq_sin_div_cos, le_div_iff₀ c0, cos_abs] at k
  have k2 : sin |δ| ≤ |sin δ| := by
    rcases le_total 0 δ with q | q
    · rw [abs_of_nonneg q]; exact le_abs_self _
    · rw [abs_of_nonpos q, sin_neg]; exact neg_le_abs _
  have k3 : |δ| * p ≤ b * p := by
    calc |δ| * p = K * (|δ| * cos δ) := by rw [hp]; ring
      _ ≤ K * |sin δ| := mul_le_mul_of_nonneg_left (k.trans k2) K0.le
      _ = |q| := by rw [hq, abs_mul, abs_of_pos K0]
      _ ≤ b * p := h
  exact le_of_mul_le_mul_right k3 p0

/-- **an approximate square root**: `t = U (x - y z)`, `s ~ U sqrt D` -/
theorem angle_near {x y z U t s e : ℝ} (g : Good x y z) (hU : 0 < U) (ht : (x - y * z) * U = t) (s0 : 0 < s) (e0 : 0 ≤ e) (h1 : s ^ 2 ≤ D x y z * U ^ 2 * (1 + e))
    (h2 : D x y z * U ^ 2 ≤ s ^ 2 * (1 + e)) {j : ℕ} (hj : j ≤ 25) (pos : 0 < t * (dir8 j).1 + s * (dir8 j).2) :
    |angle x y z - (j * th8 + arctan ((s * (dir8 j).1 - t * (dir8 j).2) / (t * (dir8 j).1 + s * (dir8 j).2)))| ≤ e / 4 := by
  obtain ⟨R, R0, hc, hs⟩ := angle_cs g
  obtain ⟨C, S⟩ := dir8_cs j
  have P0 : (0:ℝ) < √65 ^ j := by positivity
  set P := (√65 : ℝ) ^ j
  set φ := (j : ℝ) * th8
  have φ0 : 0 ≤ φ := mul_nonneg (Nat.cast_nonneg j) (arctan_nonneg.mpr (by norm_num))
  have φ1 : φ ≤ π := dir_le hj
  rw [C, S] at pos ⊢
  set Y := (s * (P * cos φ) - t * (P * sin φ)) / (t * (P * cos φ) + s * (P * sin φ)) with hY
  have cβ := cos_arctan_pos Y
  have tβ : sin (arctan Y) = Y * cos (arctan Y) := by
    have := tan_arctan Y
    rwa [tan_eq_sin_div_cos, div_eq_iff cβ.ne'] at this
  set den := t * (P * cos φ) + s * (P * sin φ) with hden
  have num : s * (P * cos φ) - t * (P * sin φ) = Y * den := by rw [hY, div_mul_cancel₀ _ pos.ne']
  -- `W`: the length of `(den, num)`
  set W := den / cos (arctan Y) with hW
  have W0 : 0 < W := div_pos pos cβ
  have d1 : den = W * cos (arctan Y) := by rw [hW, div_mul_cancel₀ _ cβ.ne']
  have d2 : Y * den = W * sin (arctan Y) := by rw [tβ, d1]; ring
  have cs := sin_sq_add_cos_sq φ
  have t1 : t * P = W * cos (φ + arctan Y) := by
    rw [cos_add]
    have : t * P * P = W * (cos φ * cos (arctan Y) - sin φ * sin (arctan Y)) * P := by
      have a : W * (cos φ * cos (arctan Y) - sin φ * sin (arctan Y)) * P = (den * cos φ - (Y * den) * sin φ) * P := by linear_combination (-(cos φ * P)) * d1 + (sin φ * P) * d2
      rw [a, ← num, hden]; linear_combination (-(t * P * P)) * cs
    exact mul_right_cancel₀ P0.ne' this
  have t2 : s * P = W * sin (φ + arctan Y) := by
    rw [sin_add]
    have : s * P * P = W * (sin φ * cos (arctan Y) + cos φ * sin (arctan Y)) * P := by
      have a : W * (sin φ * cos (arctan Y) + cos φ * sin (arctan Y)) * P = (den * sin φ + (Y * den) * cos φ) * P := by linear_combination (-(sin φ * P)) * d1 - (cos φ * P) * d2
      rw [a, ← num, hden]; linear_combination (-(s * P * P)) * cs
    exact mul_right_cancel₀ P0.ne' this
  -- the exact square root
  set d := √(D x y z) * U with hd
  have dp : 0 < d := mul_pos (sqrt_pos.mpr g.d) hU
  have d3 : d ^ 2 = D x y z * U ^ 2 := by rw [hd, mul_pow, sq_sqrt g.d.le]
  rw [← d3] at h1 h2
  have aux := near_aux (t := t) dp s0 e0 h1 h2
  have u1 : t = R * U * cos (angle x y z) := by rw [← ht, hc]; ring
  have u2 : d = R * U * sin (angle x y z) := by rw [hd, hs]; ring
  have A0 : 0 ≤ angle x y z := arccos_nonneg _
  have A1 : angle x y z ≤ π := arccos_le_pi _
  have b0 := neg_pi_div_two_lt_arctan Y
  have b1 := arctan_lt_pi_div_two Y
  refine small_dir (K := R * U * (W / P)) (p := t ^ 2 + d * s) (q := d * t - t * s) ?_ (by positivity) (by positivity) ?_ ?_ ?_
  · rw [abs_le]; constructor <;> linarith
  · rw [cos_sub]
    have a : t = W / P * cos (φ + arctan Y) := by field_simp; linarith
    have b : s = W / P * sin (φ + arctan Y) := by field_simp; linarith
    calc t ^ 2 + d * s = t * t + d * s := by ring
      _ = (R * U * cos (angle x y z)) * (W / P * cos (φ + arctan Y)) + (R * U * sin (angle x y z)) * (W / P * sin (φ + arctan Y)) := by rw [← u1, ← u2, ← a, ← b]
      _ = _ := by ring
  · rw [sin_sub]
    have a : t = W / P * cos (φ + arctan Y) := by field_simp; linarith
    have b : s = W / P * sin (φ + arctan Y) := by field_simp; linarith
    calc d * t - t * s = (R * U * sin (angle x y z)) * (W / P * cos (φ + arctan Y)) - (R * U * cos (angle x y z)) * (W / P * sin (φ + arctan Y)) := by rw [← u1, ← u2, ← a, ← b]
      _ = _ := by ring
  · rw [show d * t - t * s = t * (d - s) by ring, abs_mul]; linarith

end Lines.TriS
#print axioms Lines.TriS.angle_near
