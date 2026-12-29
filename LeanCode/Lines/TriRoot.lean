import Lines.TriWalk
import Lines.TriAng
import Lines.RegionMk
import Tammes.LocPlace

/-! # From a tree of states to `Goes`

* `cls_lt`, `four_small`: the test `fourOk` on the end box shows that the angles around each vertex have a sum below `4 π`, so all products in the box satisfy the angle sums (`SysG`).
* `Shut`: the statement for a box; `shut_walk`: from a walk; `shut_goes`, `shut_unique`: known regions as leaves; `goes_of_shut`: the form `Goes` of `Lines/RegionTree.lean`; `none_of_shut`: the
  form with an extra hypothesis `Q` (convexity cuts) and any conclusion. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Tammes.Loc.K Set Real
open scoped RealInnerProductSpace

/-! ## the classes of the corners -/

theorem angle_lt_of {x y z θ : ℝ} (g : Good x y z) (θ0 : 0 ≤ θ) (h : ∀ R, 0 < R → R ^ 2 = (1 - y ^ 2) * (1 - z ^ 2) → cos θ * R < x - y * z) : angle x y z < θ := by
  obtain ⟨R, R0, hc, hs⟩ := angle_cs g
  have A1 : angle x y z ≤ π := arccos_le_pi _
  have R2 : R ^ 2 = (1 - y ^ 2) * (1 - z ^ 2) := by
    have sq := sq_sqrt g.d.le
    have cs := sin_sq_add_cos_sq (angle x y z)
    have e : (1 - y ^ 2) * (1 - z ^ 2) = (x - y * z) ^ 2 + D x y z := by unfold D; ring
    rw [e, ← sq, hs, hc]; linear_combination (-R ^ 2) * cs
  by_contra n
  have k1 := cos_le_cos_of_nonneg_of_le_pi θ0 A1 (not_lt.mp n)
  have k2 := h R R0 R2
  rw [hc] at k2
  nlinarith [mul_le_mul_of_nonneg_right k1 R0.le]

theorem neg_lt_of_sq {T R k : ℝ} (R0 : 0 < R) (k0 : 0 < k) (h : 0 ≤ T ∨ T ^ 2 < (k * R) ^ 2) : -k * R < T := by
  have p := mul_pos k0 R0
  rcases h with h | h
  · linarith
  · have := (abs_lt_of_sq_lt_sq h p.le)
    linarith [(abs_lt.mp this).1]

theorem sq_mul_lt {a b O : ℝ} (O0 : 0 < O) (h : a * O ^ 2 < b * O ^ 2) : a < b := lt_of_mul_lt_mul_right h (sq_nonneg O)

theorem cl2 {x y z O p q r : ℝ} (g : Good x y z) (O0 : 0 < O) (h : p < q) (t0 : q - p ≤ (x - y * z) * O) (upp : (1 - y ^ 2) * (1 - z ^ 2) * O ^ 2 ≤ r) (k : r < 4 * ((q - p) * (q - p))) :
    angle x y z < ((2 : ℕ) : ℝ) * (π / 6) := by
  have T0 : 0 < x - y * z := by
    by_contra n
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) O0.le
    linarith
  refine angle_lt_of g (by have := pi_pos; positivity) fun R R0 R2 => ?_
  rw [show ((2 : ℕ) : ℝ) * (π / 6) = π / 3 by push_cast; ring, cos_pi_div_three]
  rw [← R2] at upp
  have a := mul_le_mul t0 t0 (sub_pos.mpr h).le (mul_pos T0 O0).le
  have b : R ^ 2 < (2 * (x - y * z)) ^ 2 := sq_mul_lt O0 (by
    have e : (2 * (x - y * z)) ^ 2 * O ^ 2 = 4 * ((x - y * z) * O * ((x - y * z) * O)) := by ring
    rw [e]; linarith)
  have := lt_of_pow_lt_pow_left₀ 2 (mul_pos two_pos T0).le b
  linarith

theorem cl3 {x y z O p q : ℝ} (g : Good x y z) (O0 : 0 < O) (h : p < q) (t0 : q - p ≤ (x - y * z) * O) : angle x y z < ((3 : ℕ) : ℝ) * (π / 6) := by
  have T0 : 0 < x - y * z := by
    by_contra n
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) O0.le
    linarith
  refine angle_lt_of g (by have := pi_pos; positivity) fun R R0 R2 => ?_
  rw [show ((3 : ℕ) : ℝ) * (π / 6) = π / 2 by push_cast; ring, cos_pi_div_two, zero_mul]; exact T0

theorem neg_sq {T O p q : ℝ} (O0 : 0 < O) (t0 : q - p ≤ T * O) : 0 ≤ T ∨ T ^ 2 * O ^ 2 ≤ (p - q) * (p - q) := by
  rcases le_total 0 T with h | h
  · exact .inl h
  · right
    have a : 0 ≤ -T * O := mul_nonneg (by linarith) O0.le
    have b : -T * O ≤ p - q := by linarith
    have := mul_le_mul b b a (a.trans b)
    linarith

theorem cl4 {x y z O p q r : ℝ} (g : Good x y z) (O0 : 0 < O) (t0 : q - p ≤ (x - y * z) * O) (low : r ≤ (1 - y ^ 2) * (1 - z ^ 2) * O ^ 2) (k : 4 * ((p - q) * (p - q)) < r) :
    angle x y z < ((4 : ℕ) : ℝ) * (π / 6) := by
  refine angle_lt_of g (by have := pi_pos; positivity) fun R R0 R2 => ?_
  rw [show ((4 : ℕ) : ℝ) * (π / 6) = π - π / 3 by push_cast; ring, cos_pi_sub, cos_pi_div_three]
  rw [← R2] at low
  exact neg_lt_of_sq R0 (by norm_num) ((neg_sq O0 t0).imp_right fun a => sq_mul_lt O0 (by linarith))

theorem cl5 {x y z O p q r : ℝ} (g : Good x y z) (O0 : 0 < O) (t0 : q - p ≤ (x - y * z) * O) (low : r ≤ (1 - y ^ 2) * (1 - z ^ 2) * O ^ 2) (k : 4 * ((p - q) * (p - q)) < 3 * r) :
    angle x y z < ((5 : ℕ) : ℝ) * (π / 6) := by
  refine angle_lt_of g (by have := pi_pos; positivity) fun R R0 R2 => ?_
  rw [show ((5 : ℕ) : ℝ) * (π / 6) = π - π / 6 by push_cast; ring, cos_pi_sub, cos_pi_div_six]
  rw [← R2] at low
  refine neg_lt_of_sq R0 (by positivity) ((neg_sq O0 t0).imp_right fun a => sq_mul_lt O0 ?_)
  have s3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  rw [show (√3 / 2 * R) ^ 2 * O ^ 2 = √3 ^ 2 * (R ^ 2 * O ^ 2) / 4 by ring, s3]
  linarith

theorem cl6 {x y z : ℝ} (g : Good x y z) : angle x y z < ((6 : ℕ) : ℝ) * (π / 6) := by
  refine angle_lt_of g (by have := pi_pos; positivity) fun R R0 R2 => ?_
  rw [show ((6 : ℕ) : ℝ) * (π / 6) = π by push_cast; ring, cos_pi]
  refine neg_lt_of_sq R0 one_pos (.inr ?_)
  rw [one_mul, R2]
  have e : (1 - y ^ 2) * (1 - z ^ 2) = (x - y * z) ^ 2 + D x y z := by unfold D; ring
  linarith [g.d]

set_option maxHeartbeats 1000000 in
theorem cls_lt {X Y Z : Iv} {x y z : ℝ} (g : Good x y z) (hx : (X.lo : ℝ) ≤ x * 1073741824) (hy : (Y.lo : ℝ) ≤ y * 1073741824 ∧ y * 1073741824 ≤ Y.hi) (hz : (Z.lo : ℝ) ≤ z * 1073741824 ∧ z * 1073741824 ≤ Z.hi)
    (y1 : Y.hi < 1073741824) (z1 : Z.hi < 1073741824) : angle x y z < (cls X Y Z : ℝ) * (π / 6) := by
  have pp := pi_pos
  have ly0 : (0:ℝ) ≤ Y.lo := Nat.cast_nonneg _
  have lz0 : (0:ℝ) ≤ Z.lo := Nat.cast_nonneg _
  have y0 : 0 ≤ y := by nlinarith [hy.1]
  have z0 : 0 ≤ z := by nlinarith [hz.1]
  have yy1 : ((1152921504606846976 - Y.hi * Y.hi : ℕ) : ℝ) = 1152921504606846976 - (Y.hi : ℝ) * Y.hi := by rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have zz1 : ((1152921504606846976 - Z.hi * Z.hi : ℕ) : ℝ) = 1152921504606846976 - (Z.hi : ℝ) * Z.hi := by rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have ylh : Y.lo ≤ Y.hi := by exact_mod_cast hy.1.trans hy.2
  have zlh : Z.lo ≤ Z.hi := by exact_mod_cast hz.1.trans hz.2
  have yy0 : ((1152921504606846976 - Y.lo * Y.lo : ℕ) : ℝ) = 1152921504606846976 - (Y.lo : ℝ) * Y.lo := by rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have zz0 : ((1152921504606846976 - Z.lo * Z.lo : ℕ) : ℝ) = 1152921504606846976 - (Z.lo : ℝ) * Z.lo := by rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  -- the numerator
  have yz : y * z * 1152921504606846976 ≤ (Y.hi : ℝ) * Z.hi := by
    have := mul_le_mul hy.2 hz.2 (by positivity) (Nat.cast_nonneg _)
    linarith
  have t0 : 1073741824 * (X.lo : ℝ) - (Y.hi : ℝ) * Z.hi ≤ (x - y * z) * 1152921504606846976 := by linarith
  -- the squares
  have sy1 : 0 ≤ 1152921504606846976 - (Y.hi : ℝ) * Y.hi ∧ 1152921504606846976 - (Y.hi : ℝ) * Y.hi ≤ (1 - y ^ 2) * 1152921504606846976 := by
    have : (Y.hi : ℝ) < 1073741824 := by exact_mod_cast y1
    constructor <;> nlinarith [hy.2, Nat.cast_nonneg (α := ℝ) Y.hi]
  have sz1 : 0 ≤ 1152921504606846976 - (Z.hi : ℝ) * Z.hi ∧ 1152921504606846976 - (Z.hi : ℝ) * Z.hi ≤ (1 - z ^ 2) * 1152921504606846976 := by
    have : (Z.hi : ℝ) < 1073741824 := by exact_mod_cast z1
    constructor <;> nlinarith [hz.2, Nat.cast_nonneg (α := ℝ) Z.hi]
  have sy0 : (1 - y ^ 2) * 1152921504606846976 ≤ 1152921504606846976 - (Y.lo : ℝ) * Y.lo := by nlinarith [hy.1]
  have sz0 : (1 - z ^ 2) * 1152921504606846976 ≤ 1152921504606846976 - (Z.lo : ℝ) * Z.lo := by nlinarith [hz.1]
  have low : (1152921504606846976 - (Y.hi : ℝ) * Y.hi) * (1152921504606846976 - (Z.hi : ℝ) * Z.hi) ≤ (1 - y ^ 2) * (1 - z ^ 2) * 1152921504606846976 ^ 2 :=
    (mul_le_mul sy1.2 sz1.2 sz1.1 (sy1.1.trans sy1.2)).trans (le_of_eq (by ring))
  have upp : (1 - y ^ 2) * (1 - z ^ 2) * 1152921504606846976 ^ 2 ≤ (1152921504606846976 - (Y.lo : ℝ) * Y.lo) * (1152921504606846976 - (Z.lo : ℝ) * Z.lo) :=
    (le_of_eq (by ring)).trans (mul_le_mul sy0 sz0 (sz1.1.trans sz1.2) ((sy1.1.trans sy1.2).trans sy0))
  have OO : (0:ℝ) < 1152921504606846976 := by norm_num
  have t0' : ((1073741824 * X.lo : ℕ) : ℝ) - ((Y.hi * Z.hi : ℕ) : ℝ) ≤ (x - y * z) * 1152921504606846976 := by push_cast; exact t0
  unfold cls
  simp only [Nat.mul_eq, Nat.sub_eq]
  split
  · next h =>
    rw [Nat.blt_eq] at h
    split
    · next k =>
      rw [Nat.blt_eq] at k
      refine cl2 g OO (Nat.cast_lt.mpr h) t0' ?_ ((Nat.cast_lt (α := ℝ)).mpr k |>.trans_eq ?_)
      · rw [Nat.cast_mul, yy0, zz0]; exact upp
      · rw [← Nat.cast_sub h.le, Nat.cast_mul 4 _, Nat.cast_mul (1073741824 * X.lo - Y.hi * Z.hi) _, Nat.cast_ofNat]
    · exact cl3 g OO (Nat.cast_lt.mpr h) t0'
  · next h =>
    have h' : 1073741824 * X.lo ≤ Y.hi * Z.hi := by
      by_contra q
      have : Nat.blt (Y.hi * Z.hi) (1073741824 * X.lo) = true := by rw [Nat.blt_eq]; exact not_le.mp q
      rw [this] at h; exact absurd h (by simp)
    split
    · next k =>
      rw [Nat.blt_eq] at k
      refine cl4 (r := (((1152921504606846976 - Y.hi * Y.hi) * (1152921504606846976 - Z.hi * Z.hi) : ℕ) : ℝ)) g OO t0' ?_ (lt_of_eq_of_lt ?_ ((Nat.cast_lt (α := ℝ)).mpr k))
      · rw [Nat.cast_mul, yy1, zz1]; exact low
      · rw [← Nat.cast_sub h', Nat.cast_mul 4 _, Nat.cast_mul (Y.hi * Z.hi - 1073741824 * X.lo) _, Nat.cast_ofNat]
    · split
      · next k =>
        rw [Nat.blt_eq] at k
        refine cl5 (r := (((1152921504606846976 - Y.hi * Y.hi) * (1152921504606846976 - Z.hi * Z.hi) : ℕ) : ℝ)) g OO t0' ?_ (lt_of_eq_of_lt ?_ (((Nat.cast_lt (α := ℝ)).mpr k).trans_eq ?_))
        · rw [Nat.cast_mul, yy1, zz1]; exact low
        · rw [← Nat.cast_sub h', Nat.cast_mul 4 _, Nat.cast_mul (Y.hi * Z.hi - 1073741824 * X.lo) _, Nat.cast_ofNat]
        · rw [Nat.cast_mul 3 _, Nat.cast_ofNat]
      · exact cl6 g

end Lines.TriS
#print axioms Lines.TriS.cls_lt
