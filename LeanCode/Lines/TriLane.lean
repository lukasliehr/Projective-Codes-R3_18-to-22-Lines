import Lines.TriLn

/-! # A triangle in one lane

`side_corr`: the program `corr` for one side and one row bounds the part of the second derivatives. `TriNum.face`: as defined in `Lines/TriLn.lean`: from the numbers of the 8 corners to `FaceOk`. `lane_ang`: the angles of a corner. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Real Set

/-- the bounds of the second derivatives, without rounding: `X` upper end of the side, `dx dy dz` squares of the lengths, `ty`, `tz` bounds of `|y - x z|`, `|z - x y|` -/
def kA (dx : ℝ) : ℝ := 33 / 10 * dx / 8
def kB (X dx dy dz ty tz : ℝ) : ℝ := (9 / 2 * dx + 6 * (1 + X ^ 2) * ty * dy + 12 * X * tz * dz) / 8
def kC (X dx dy dz ty tz : ℝ) : ℝ := (9 / 2 * dx + 12 * X * ty * dy + 6 * (1 + X ^ 2) * tz * dz) / 8

set_option maxHeartbeats 1000000 in
/-- **one side of a triangle in one lane.** `Z`: the value for the polynomial 0, `M`: at least the values at the corners, `ka kb kc`, `sg`, `C`: as in the program `corr`, units `2^-32`, `2^-62` -/
theorem side_corr {wa wb wc X dx dy dz ty tz M Z ka kb kc sg C m1 s3 : ℝ} {Cor : ℝ → ℝ → ℝ → Prop} (X1 : 1 / 2 ≤ X ∧ X ≤ 7 / 8) (dx0 : 0 ≤ dx ∧ dx ≤ 9 / 64) (dy0 : 0 ≤ dy ∧ dy ≤ 9 / 64) (dz0 : 0 ≤ dz ∧ dz ≤ 9 / 64)
    (ty0 : 0 ≤ ty ∧ ty ≤ 2 / 3) (tz0 : 0 ≤ tz ∧ tz ≤ 2 / 3) (hM : ∀ p r q, Cor p r q → Qw wa wb wc p r q * 4294967296 ≤ M - Z + 16 * (|wa| + |wb| + |wc|))
    (h1 : ∀ p r q, Cor p r q → Qw wa wb wc p r q ≤ |wa| + |wb| + |wc|) (ha : 31 + kA dx * 4294967296 ≤ ka) (hb : 31 + kB X dx dy dz ty tz * 4294967296 ≤ kb) (hc : 31 + kC X dx dy dz ty tz * 4294967296 ≤ kc)
    (s0 : 0 ≤ s3) (hm : m1 = 1 - X ^ 2) (hs : dx * s3 / m1 ^ 2 * 134217728 ≤ sg) (C0 : 0 ≤ C) (hC : sg * (M + (ka * |wa| + kb * |wb| + kc * |wc|) - Z) ≤ C) :
    ∃ B M1 : ℝ, (∀ p r q, Cor p r q → Qw wa wb wc p r q ≤ B) ∧
      s3 * (1 + 1 / 536870912) * max 0 (B + kapL wa wb wc (√dx / 2) (√dz / 2) (√dy / 2) (12 * X * tz) (6 * (1 + X ^ 2) * tz) (6 * (1 + X ^ 2) * ty) (12 * X * ty)) ≤ M1 * m1 ^ 2 ∧
      dx / 4 * M1 / 2 * 4611686018427387904 ≤ C := by
  have a0 := abs_nonneg wa
  have b0 := abs_nonneg wb
  have c0 := abs_nonneg wc
  set α := |wa| + |wb| + |wc| with hα
  set K := kapL wa wb wc (√dx / 2) (√dz / 2) (√dy / 2) (12 * X * tz) (6 * (1 + X ^ 2) * tz) (6 * (1 + X ^ 2) * ty) (12 * X * ty) with hK
  have eK : K = kA dx * |wa| + kB X dx dy dz ty tz * |wb| + kC X dx dy dz ty tz * |wc| := by
    rw [hK]; unfold kapL kA kB kC
    rw [div_pow, div_pow, div_pow, sq_sqrt dx0.1, sq_sqrt dy0.1, sq_sqrt dz0.1]; ring
  have m0 : 0 < m1 := by rw [hm]; nlinarith [X1.1, X1.2]
  -- the size of the correction
  have X0 : 0 ≤ X := by linarith [X1.1]
  have X2 : X ^ 2 ≤ 1 := pow_le_one₀ X0 (by linarith [X1.2])
  have g1 : 0 ≤ 6 * (1 + X ^ 2) * ty ∧ 6 * (1 + X ^ 2) * ty ≤ 8 := ⟨by have := ty0.1; positivity, (mul_le_mul (by linarith : 6 * (1 + X ^ 2) ≤ 12) ty0.2 ty0.1 (by norm_num)).trans (by norm_num)⟩
  have g2 : 0 ≤ 6 * (1 + X ^ 2) * tz ∧ 6 * (1 + X ^ 2) * tz ≤ 8 := ⟨by have := tz0.1; positivity, (mul_le_mul (by linarith : 6 * (1 + X ^ 2) ≤ 12) tz0.2 tz0.1 (by norm_num)).trans (by norm_num)⟩
  have g3 : 0 ≤ 12 * X * ty ∧ 12 * X * ty ≤ 8 := ⟨by have := ty0.1; positivity, (mul_le_mul (by linarith [X1.2] : 12 * X ≤ 12) ty0.2 ty0.1 (by norm_num)).trans (by norm_num)⟩
  have g4 : 0 ≤ 12 * X * tz ∧ 12 * X * tz ≤ 8 := ⟨by have := tz0.1; positivity, (mul_le_mul (by linarith [X1.2] : 12 * X ≤ 12) tz0.2 tz0.1 (by norm_num)).trans (by norm_num)⟩
  have pr {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 8) (hv : 0 ≤ v ∧ v ≤ 9 / 64) : u * v ≤ 9 / 8 := (mul_le_mul hu.2 hv.2 hv.1 (by norm_num)).trans (by norm_num)
  have kA1 : kA dx ≤ 7 / 8 := by unfold kA; linarith [dx0.2]
  have kB1 : kB X dx dy dz ty tz ≤ 7 / 8 := by unfold kB; linarith [dx0.2, pr g1 dy0, pr g4 dz0]
  have kC1 : kC X dx dy dz ty tz ≤ 7 / 8 := by unfold kC; linarith [dx0.2, pr g3 dy0, pr g2 dz0]
  have K1 : K ≤ 7 / 8 * α := by
    rw [eK, hα]
    linarith [mul_le_mul_of_nonneg_right kA1 a0, mul_le_mul_of_nonneg_right kB1 b0, mul_le_mul_of_nonneg_right kC1 c0]
  have K2 : K * 4294967296 + 31 * α ≤ ka * |wa| + kb * |wb| + kc * |wc| := by
    rw [eK, hα]
    linarith [mul_le_mul_of_nonneg_right ha a0, mul_le_mul_of_nonneg_right hb b0, mul_le_mul_of_nonneg_right hc c0]
  set B := min α ((M - Z + 16 * α) / 4294967296) with hB
  have B1 : B ≤ α := min_le_left _ _
  have B2 : B * 4294967296 ≤ M - Z + 16 * α := by have := min_le_right α ((M - Z + 16 * α) / 4294967296); rwa [← hB, le_div_iff₀ (by norm_num)] at this
  have key : (1 + 1 / 536870912) * (B + K) * 4294967296 ≤ M + (ka * |wa| + kb * |wb| + kc * |wc|) - Z := by linarith
  refine ⟨B, s3 * (1 + 1 / 536870912) * max 0 (B + K) / m1 ^ 2, fun p r q c => le_min (h1 p r q c) ((le_div_iff₀ (by norm_num)).mpr (hM p r q c)), (div_mul_cancel₀ _ (by positivity)).ge, ?_⟩
  rcases le_total (B + K) 0 with n | n
  · rw [max_eq_left n]; simpa using C0
  · rw [max_eq_right n]
    have t0 : 0 ≤ (1 + 1 / 536870912) * (B + K) * 4294967296 := by positivity
    have q0 : 0 ≤ dx * s3 / m1 ^ 2 * 134217728 := by have := dx0.1; positivity
    have := (mul_le_mul hs key t0 (q0.trans hs)).trans hC
    calc dx / 4 * (s3 * (1 + 1 / 536870912) * (B + K) / m1 ^ 2) / 2 * 4611686018427387904
        = dx * s3 / m1 ^ 2 * 134217728 * ((1 + 1 / 536870912) * (B + K) * 4294967296) := by ring
      _ ≤ C := this

/-- all polynomials have absolute value at most 1 -/
theorem Qw_le_abs (wa wb wc : ℝ) {x y z : ℝ} (hx : Rng x) (hy : Rng y) (hz : Rng z) (d0 : 0 < Tammes.Loc.D x y z) : Qw wa wb wc x y z ≤ |wa| + |wb| + |wc| := by
  have rng {a b c : ℝ} (ha : Rng a) (hb : Rng b) (hc : Rng c) : -(3 / 10) ≤ a - b * c ∧ a - b * c ≤ 2 / 3 := by constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
  have mr {a : ℝ} (ha : Rng a) : 0 ≤ 1 - a ^ 2 ∧ 1 - a ^ 2 ≤ 3 / 4 := by constructor <;> nlinarith [ha.1, ha.2]
  have d1 : Tammes.Loc.D x y z ≤ 9 / 16 := by
    have : Tammes.Loc.D x y z = (1 - y ^ 2) * (1 - z ^ 2) - (x - y * z) ^ 2 := by unfold Tammes.Loc.D; ring
    rw [this]
    nlinarith [sq_nonneg (x - y * z), mul_le_mul (mr hy).2 (mr hz).2 (mr hz).1 (by norm_num)]
  have qa : |Qa x y z| ≤ 1 := by
    have t := rng hx hy hz
    have m := mr hx
    have m2 : (1 - x ^ 2) ^ 2 ≤ 1 := by nlinarith [m.1, m.2]
    unfold Qa
    rw [abs_neg, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (1 - x ^ 2) ^ 2 from sq_nonneg _)]
    exact mul_le_one₀ (abs_le.mpr ⟨by linarith [t.1], by linarith [t.2]⟩) (sq_nonneg _) m2
  have qb {y z : ℝ} (hy : Rng y) (hz : Rng z) (d0 : 0 < Tammes.Loc.D x y z) (d1 : Tammes.Loc.D x y z ≤ 9 / 16) : |Qb x y z| ≤ 1 := by
    have t1 := rng hx hy hz
    have t2 := rng hy hx hz
    have m := mr hx
    have s1 : -(4 / 9) ≤ (x - y * z) * (y - x * z) ∧ (x - y * z) * (y - x * z) ≤ 4 / 9 := abs_le.mp (by
      rw [abs_mul]
      exact (mul_le_mul (abs_le.mpr ⟨by linarith [t1.1], t1.2⟩ : _ ≤ (2 / 3 : ℝ)) (abs_le.mpr ⟨by linarith [t2.1], t2.2⟩ : _ ≤ (2 / 3 : ℝ)) (abs_nonneg _) (by norm_num)).trans (by norm_num))
    have s2 : -(1 / 3) ≤ (1 - x ^ 2) * ((x - y * z) * (y - x * z)) ∧ (1 - x ^ 2) * ((x - y * z) * (y - x * z)) ≤ 1 / 3 := by constructor <;> nlinarith [m.1, m.2, s1.1, s1.2]
    have s3 : -(21 / 40) ≤ 2 * x * (y - x * z) ∧ 2 * x * (y - x * z) ≤ 7 / 6 := by constructor <;> nlinarith [hx.1, hx.2, t2.1, t2.2]
    have s4 : 0 ≤ z * (1 - x ^ 2) ∧ z * (1 - x ^ 2) ≤ 21 / 32 := ⟨mul_nonneg (by linarith [hz.1]) m.1, by nlinarith [mul_le_mul hz.2 m.2 m.1 (by norm_num)]⟩
    have s5 : -(2 / 3) ≤ Tammes.Loc.D x y z * (2 * x * (y - x * z) - z * (1 - x ^ 2)) ∧ Tammes.Loc.D x y z * (2 * x * (y - x * z) - z * (1 - x ^ 2)) ≤ 2 / 3 := by
      constructor <;> nlinarith [s3.1, s3.2, s4.1, s4.2]
    unfold Qb
    rw [mul_assoc, abs_le]; constructor <;> linarith [s2.1, s2.2, s5.1, s5.2]
  have e : Tammes.Loc.D x z y = Tammes.Loc.D x y z := by unfold Tammes.Loc.D; ring
  have u1 : wa * Qa x y z ≤ |wa| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) qa)
  have u2 : wb * Qb x y z ≤ |wb| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (qb hy hz d0 d1))
  have u3 : wc * Qb x z y ≤ |wc| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (qb hz hy (by rw [e]; exact d0) (by rw [e]; exact d1)))
  unfold Qw; linarith

/-! ## the whole triangle -/

theorem lane_poly {wa wb wc qa qb qc M : ℝ} {a b c : ℕ} (ha : |(a : ℝ) - (1 + qa) * 4294967296| ≤ 16) (hb : |(b : ℝ) - (1 + qb) * 4294967296| ≤ 16) (hc : |(c : ℝ) - (1 + qc) * 4294967296| ≤ 16)
    (h : a * wa + b * wb + c * wc + 1152921504606846976 ≤ M) :
    (wa * qa + wb * qb + wc * qc) * 4294967296 ≤ M - (1152921504606846976 + 4294967296 * (wa + wb + wc)) + 16 * (|wa| + |wb| + |wc|) := by
  have e {w q : ℝ} {a : ℕ} (ha : |(a : ℝ) - (1 + q) * 4294967296| ≤ 16) : w * ((1 + q) * 4294967296) ≤ w * a + 16 * |w| := by
    have : w * ((1 + q) * 4294967296 - a) ≤ |w| * 16 := (le_abs_self _).trans (by rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    linarith
  linarith [e (w := wa) ha, e (w := wb) hb, e (w := wc) hc]

theorem om_pos {X : ℝ} (h : 1 / 2 ≤ X ∧ X ≤ 7 / 8) : 0 < 1 - X ^ 2 := by nlinarith [h.1, h.2]

theorem ang_sw (x y z : ℝ) : angle x z y = angle x y z := by unfold angle; rw [mul_comm z y, mul_comm (1 - z ^ 2)]

theorem lane_ang {wa wb wc p q r : ℝ} {a b c : ℕ} (ha : |(a : ℝ) - angle p q r * 4294967296| ≤ 80) (hb : |(b : ℝ) - angle q p r * 4294967296| ≤ 80) (hc : |(c : ℝ) - angle r p q * 4294967296| ≤ 80) :
    a * wa + b * wb + c * wc - 80 * (|wa| + |wb| + |wc|) ≤ gT wa wb wc p q r * 4294967296 := by
  have e {w q : ℝ} {a : ℕ} (ha : |(a : ℝ) - q * 4294967296| ≤ 80) : w * a ≤ w * (q * 4294967296) + 80 * |w| := by
    have : w * (a - q * 4294967296) ≤ |w| * 80 := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    linarith
  unfold gT
  rw [ang_sw p q r, ang_sw r p q]
  linarith [e (w := wa) ha, e (w := wb) hb, e (w := wc) hc]

/-! ## the integers of `corr` -/

theorem shr_bd' (a n : ℕ) : ((a >>> n : ℕ) : ℝ) * 2 ^ n ≤ a ∧ (a : ℝ) ≤ (((a >>> n : ℕ) : ℝ) + 1) * 2 ^ n := shr_bd a n

theorem en_or (i : Bool) (x0 x1 : ℕ) : en i x0 x1 = x0 ∨ en i x0 x1 = x1 := by cases i <;> simp [en]
theorem IvOk.en_bd {x0 x1 : ℕ} (h : IvOk x0 x1) (i : Bool) : (x0 : ℝ) ≤ en i x0 x1 ∧ (en i x0 x1 : ℝ) ≤ x1 := by
  have b : (x0 : ℝ) ≤ x1 := by exact_mod_cast h.2.1
  rcases en_or i x0 x1 with e | e <;> rw [e] <;> exact ⟨by linarith, by linarith⟩
theorem IvOk.real {x0 x1 : ℕ} (h : IvOk x0 x1) : (536870912 : ℝ) ≤ x0 ∧ (x0 : ℝ) ≤ x1 ∧ (x1 : ℝ) ≤ 939524096 := ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩
theorem IvOk.rng {x0 x1 : ℕ} (h : IvOk x0 x1) (i : Bool) : Rng ((en i x0 x1 : ℝ) / 1073741824) := by
  obtain ⟨a, b, c⟩ := h.real
  obtain ⟨d, e⟩ := h.en_bd i
  constructor <;> linarith

/-- the square of the length of a side -/
def sqd (x0 x1 : ℕ) : ℝ := ((x1 : ℝ) / 1073741824 - x0 / 1073741824) ^ 2

theorem sq_sub {x0 x1 : ℕ} (h : IvOk x0 x1) : (((x1 - x0) * (x1 - x0) : ℕ) : ℝ) = sqd x0 x1 * 1152921504606846976 := by
  rw [Nat.cast_mul, Nat.cast_sub h.2.1]; unfold sqd; ring
theorem sqd_bd {x0 x1 : ℕ} (h : IvOk x0 x1) : 0 ≤ sqd x0 x1 ∧ sqd x0 x1 ≤ 9 / 64 := by
  refine ⟨sq_nonneg _, ?_⟩
  obtain ⟨a, b, c⟩ := h.real
  unfold sqd
  have : (x1 : ℝ) / 1073741824 - x0 / 1073741824 ≤ 3 / 8 := by linarith
  have : 0 ≤ (x1 : ℝ) / 1073741824 - x0 / 1073741824 := by linarith
  nlinarith

theorem div_up (a b : ℕ) (h : 0 < b) : (a : ℝ) ≤ ((a / b : ℕ) + 1 : ℝ) * b := by
  have := Nat.lt_mul_div_succ a h
  have : a ≤ (a / b + 1) * b := by rw [mul_comm]; exact this.le
  exact_mod_cast this

theorem sg_bd {s3 x0 x1 : ℕ} (h : IvOk x0 x1) : sqd x0 x1 * ((s3 : ℝ) / 4294967296) / (1 - ((x1 : ℝ) / 1073741824) ^ 2) ^ 2 * 134217728 ≤ sgN s3 x0 x1 := by
  obtain ⟨_, _, c⟩ := h.real
  have c0 : (0:ℝ) ≤ x1 := Nat.cast_nonneg _
  have le : x1 * x1 ≤ 1152921504606846976 := (Nat.mul_le_mul h.2.2 h.2.2).trans (by norm_num)
  have m : ((1152921504606846976 - x1 * x1 : ℕ) : ℝ) = (1 - ((x1 : ℝ) / 1073741824) ^ 2) * 1152921504606846976 := by rw [Nat.cast_sub le]; push_cast; ring
  have m0 : 0 < 1 - ((x1 : ℝ) / 1073741824) ^ 2 := by
    have : (x1 : ℝ) / 1073741824 ≤ 7 / 8 := by linarith
    have : 0 ≤ (x1 : ℝ) / 1073741824 := by positivity
    nlinarith
  have dd := sq_sub h
  unfold sgN
  generalize (x1 - x0) * (x1 - x0) = d at *
  generalize 1152921504606846976 - x1 * x1 = mm at *
  have mp : 0 < mm := by have : (0:ℝ) < mm := by rw [m]; positivity
                         exact_mod_cast this
  have f := div_up (36028797018963968 * d * s3) (mm * mm) (Nat.mul_pos mp mp)
  rw [Nat.cast_add, Nat.cast_one]
  generalize (36028797018963968 * d * s3 / (mm * mm)) = Q at *
  push_cast at f
  rw [dd, m] at f
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem ka_bd {x0 x1 : ℕ} (h : IvOk x0 x1) : 31 + kA (sqd x0 x1) * 4294967296 ≤ kaN x0 x1 := by
  have dd := sq_sub h
  unfold kaN
  generalize (x1 - x0) * (x1 - x0) = d at *
  have f := div_up (33 * d) 21474836480 (by norm_num)
  rw [Nat.cast_add]
  generalize (33 * d / 21474836480) = Q at *
  push_cast at f ⊢
  rw [dd] at f
  unfold kA; linarith

theorem uN_bd (x1 : ℕ) : 6 * (1 + ((x1 : ℝ) / 1073741824) ^ 2) * 4294967296 ≤ uN x1 := by
  unfold uN
  have s := (shr_bd' (1152921504606846976 + x1 * x1) 28).2
  generalize (1152921504606846976 + x1 * x1) >>> 28 = Q at *
  push_cast at s ⊢
  have e : (2:ℝ) ^ 28 = 268435456 := by norm_num
  rw [e] at s
  linarith
theorem eN_eq {y0 y1 : ℕ} (h : IvOk y0 y1) (ty : ℕ) : (((y1 - y0) * (y1 - y0) * ty : ℕ) : ℝ) = sqd y0 y1 * (ty / 4294967296) * 4951760157141521099596496896 := by
  rw [Nat.cast_mul, sq_sub h]; ring

theorem kbc_bd {x0 x1 y0 y1 z0 z1 ty tz : ℕ} (hx : IvOk x0 x1) (hy : IvOk y0 y1) (hz : IvOk z0 z1) :
    31 + kB (x1 / 1073741824) (sqd x0 x1) (sqd y0 y1) (sqd z0 z1) (ty / 4294967296) (tz / 4294967296) * 4294967296 ≤ kbN x0 x1 y0 y1 z0 z1 ty tz ∧
      31 + kC (x1 / 1073741824) (sqd x0 x1) (sqd y0 y1) (sqd z0 z1) (ty / 4294967296) (tz / 4294967296) * 4294967296 ≤ kcN x0 x1 y0 y1 z0 z1 ty tz := by
  have u := uN_bd x1
  have ey := eN_eq hy ty
  have ez := eN_eq hz tz
  have dd := sq_sub hx
  have ey0 : (0:ℝ) ≤ (((y1 - y0) * (y1 - y0) * ty : ℕ) : ℝ) := Nat.cast_nonneg _
  have ez0 : (0:ℝ) ≤ (((z1 - z0) * (z1 - z0) * tz : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold kbN kcN
  generalize (x1 - x0) * (x1 - x0) = d at *
  generalize (y1 - y0) * (y1 - y0) * ty = E at *
  generalize (z1 - z0) * (z1 - z0) * tz = E' at *
  generalize uN x1 = U at *
  have uy := mul_le_mul_of_nonneg_right u ey0
  have uz := mul_le_mul_of_nonneg_right u ez0
  have s1 := (shr_bd' (83010348331692982272 * d + (U * E + 48 * x1 * E')) 95).2
  have s2 := (shr_bd' (83010348331692982272 * d + (48 * x1 * E + U * E')) 95).2
  generalize (83010348331692982272 * d + (U * E + 48 * x1 * E')) >>> 95 = A at *
  generalize (83010348331692982272 * d + (48 * x1 * E + U * E')) >>> 95 = A' at *
  have e : (2:ℝ) ^ 95 = 39614081257132168796771975168 := by norm_num
  push_cast at s1 s2 ⊢
  rw [e] at s1 s2
  rw [dd] at s1 s2
  unfold kB kC
  constructor
  · have k1 : (6 * (1 + ((x1 : ℝ) / 1073741824) ^ 2) * 4294967296) * E + 83010348331692982272 * (sqd x0 x1 * 1152921504606846976) + 48 * x1 * E' ≤ (A + 1) * 39614081257132168796771975168 := by linarith
    rw [ey, ez] at k1
    have k2 : (6 * (1 + ((x1 : ℝ) / 1073741824) ^ 2) * 4294967296) * (sqd y0 y1 * (ty / 4294967296) * 4951760157141521099596496896) + 83010348331692982272 * (sqd x0 x1 * 1152921504606846976) + 48 * x1 * (sqd z0 z1 * (tz / 4294967296) * 4951760157141521099596496896)
        = ((9 / 2 * sqd x0 x1 + 6 * (1 + ((x1 : ℝ) / 1073741824) ^ 2) * (ty / 4294967296) * sqd y0 y1 + 12 * (x1 / 1073741824) * (tz / 4294967296) * sqd z0 z1) / 8 * 4294967296) * 39614081257132168796771975168 := by ring
    rw [k2] at k1
    linarith [le_of_mul_le_mul_right k1 (by norm_num)]
  · have k1 : (6 * (1 + ((x1 : ℝ) / 1073741824) ^ 2) * 4294967296) * E' + 83010348331692982272 * (sqd x0 x1 * 1152921504606846976) + 48 * x1 * E ≤ (A' + 1) * 39614081257132168796771975168 := by linarith
    rw [ey, ez] at k1
    have k2 : (6 * (1 + ((x1 : ℝ) / 1073741824) ^ 2) * 4294967296) * (sqd z0 z1 * (tz / 4294967296) * 4951760157141521099596496896) + 83010348331692982272 * (sqd x0 x1 * 1152921504606846976) + 48 * x1 * (sqd y0 y1 * (ty / 4294967296) * 4951760157141521099596496896)
        = ((9 / 2 * sqd x0 x1 + 12 * (x1 / 1073741824) * (ty / 4294967296) * sqd y0 y1 + 6 * (1 + ((x1 : ℝ) / 1073741824) ^ 2) * (tz / 4294967296) * sqd z0 z1) / 8 * 4294967296) * 39614081257132168796771975168 := by ring
    rw [k2] at k1
    linarith [le_of_mul_le_mul_right k1 (by norm_num)]

/-- smaller bounds of `|t|` -/
theorem kB_mono {X dx dy dz ty tz ty' tz' : ℝ} (X0 : 0 ≤ X) (y0 : 0 ≤ dy) (z0 : 0 ≤ dz) (hy : ty' ≤ ty) (hz : tz' ≤ tz) :
    kB X dx dy dz ty' tz' ≤ kB X dx dy dz ty tz ∧ kC X dx dy dz ty' tz' ≤ kC X dx dy dz ty tz := by
  have a : 0 ≤ 6 * (1 + X ^ 2) := by positivity
  have b : 0 ≤ 12 * X := by positivity
  have m1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy a) y0
  have m2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz b) z0
  have m3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy b) y0
  have m4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz a) z0
  unfold kB kC; constructor <;> linarith

/-- a bound of `|x - y z|` at the corners -/
theorem tm_bd {x0 x1 y0 y1 z0 z1 t : ℕ} (hx : IvOk x0 x1) (hy : IvOk y0 y1) (hz : IvOk z0 z1) (h : TmOk t x0 x1 (y0 * z0) (y1 * z1)) (i j k : Bool) :
    |(en i x0 x1 : ℝ) / 1073741824 - (en j y0 y1 : ℝ) / 1073741824 * ((en k z0 z1 : ℝ) / 1073741824)| ≤ min ((t : ℝ) / 4294967296) (2 / 3) := by
  have h1 : 1073741824 * x1 ≤ t * 268435456 + y0 * z0 := by have := h.1; omega
  have h2 : y1 * z1 ≤ t * 268435456 + 1073741824 * x0 := by have := h.2; omega
  have h1' : 1073741824 * (x1 : ℝ) ≤ t * 268435456 + y0 * z0 := by exact_mod_cast h1
  have h2' : (y1 : ℝ) * z1 ≤ t * 268435456 + 1073741824 * x0 := by exact_mod_cast h2
  have X := hx.en_bd i
  have Y := hy.en_bd j
  have Z := hz.en_bd k
  have rx := hx.rng i
  have ry := hy.rng j
  have rz := hz.rng k
  generalize (en i x0 x1 : ℝ) = x at *
  generalize (en j y0 y1 : ℝ) = y at *
  generalize (en k z0 z1 : ℝ) = z at *
  have y00 : (0:ℝ) ≤ y0 := Nat.cast_nonneg _
  have z00 : (0:ℝ) ≤ z0 := Nat.cast_nonneg _
  have lo : (y0 : ℝ) * z0 ≤ y * z := mul_le_mul Y.1 Z.1 z00 (y00.trans Y.1)
  have up : y * z ≤ (y1 : ℝ) * z1 := mul_le_mul Y.2 Z.2 (z00.trans Z.1) (y00.trans (Y.1.trans Y.2))
  refine le_min ?_ ?_
  · rw [show x / 1073741824 - y / 1073741824 * (z / 1073741824) = (1073741824 * x - y * z) / 1152921504606846976 by ring, abs_le]
    constructor
    · rw [← neg_div, div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith [X.1]
    · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith [X.2]
  · have a1 : y / 1073741824 * (z / 1073741824) ≤ 7 / 8 * (7 / 8) := mul_le_mul ry.2 rz.2 (by linarith [rz.1]) (by norm_num)
    have a2 : (1 / 2 : ℝ) * (1 / 2) ≤ y / 1073741824 * (z / 1073741824) := mul_le_mul ry.1 rz.1 (by norm_num) (by linarith [ry.1])
    rw [abs_le]; constructor <;> linarith [rx.1, rx.2]

/-! ## one lane -/

theorem lin1_ge (Wa Wb Wc a b c : ℕ) : (a : ℝ) * (Wa - 8192) + b * (Wb - 8192) + c * (Wc - 8192) + 1152921504606846976 ≤ lin1 Wa Wb Wc a b c := by
  have : 1152921504606846976 ≤ (1152921504606846976 - 8192 * (a + b + c)) + 8192 * (a + b + c) := by omega
  unfold lin1
  generalize 1152921504606846976 - 8192 * (a + b + c) = r at *
  have : (1152921504606846976 : ℝ) ≤ r + 8192 * (a + b + c) := by exact_mod_cast this
  push_cast; linarith

theorem abs1_eq (W : ℕ) : ((abs1 W : ℕ) : ℝ) = |(W : ℝ) - 8192| := by
  unfold abs1
  rcases le_total W 8192 with h | h
  · have h' : (W : ℝ) ≤ 8192 := by exact_mod_cast h
    rw [max_eq_right h, min_eq_left h, Nat.cast_sub h, abs_of_nonpos (by linarith)]; push_cast; ring
  · have h' : (8192 : ℝ) ≤ W := by exact_mod_cast h
    rw [max_eq_left h, min_eq_right h, Nat.cast_sub h, abs_of_nonneg (by linarith)]; push_cast; ring

theorem zr1_eq (Wa Wb Wc : ℕ) : ((zr1 Wa Wb Wc : ℕ) : ℝ) = 1152921504606846976 + 4294967296 * (((Wa : ℝ) - 8192) + (Wb - 8192) + (Wc - 8192)) := by
  unfold zr1
  rw [show (1152921504606846976 - 3 * 8192 * 4294967296 : ℕ) = 1152815951490580480 by norm_num]
  push_cast; ring

theorem corr1_ge (A B C M Zr s3 x0 x1 y0 y1 z0 z1 ty tz : ℕ) : (sgN s3 x0 x1 : ℝ) * (M + (kaN x0 x1 * A + kbN x0 x1 y0 y1 z0 z1 ty tz * B + kcN x0 x1 y0 y1 z0 z1 ty tz * C) - Zr) ≤ corr1 A B C M Zr s3 x0 x1 y0 y1 z0 z1 ty tz := by
  unfold corr1
  rw [Nat.cast_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Nat.cast_sub (le_max_right _ _)]
  have : (((M + (kaN x0 x1 * A + kbN x0 x1 y0 y1 z0 z1 ty tz * B + kcN x0 x1 y0 y1 z0 z1 ty tz * C) : ℕ)) : ℝ) ≤
      ((max (M + (kaN x0 x1 * A + kbN x0 x1 y0 y1 z0 z1 ty tz * B + kcN x0 x1 y0 y1 z0 z1 ty tz * C)) Zr : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  push_cast at this ⊢
  linarith

/-- the bound of `1 / sqrt D` -/
theorem s3_bd {sm : ℕ} (h : 0 < sm) : 0 ≤ (1 + 1 / 2147483648) * 1152921504606846976 / (sm : ℝ) ∧
    1 ≤ ((1 + 1 / 2147483648) * 1152921504606846976 / (sm : ℝ)) ^ 2 * ((sm : ℝ) ^ 2 / (1152921504606846976 ^ 2 * (1 + 1 / 1073741824))) ∧
    ((1 + 1 / 2147483648) * 1152921504606846976 / (sm : ℝ)) ^ 3 ≤ (s3N sm : ℝ) / 4294967296 * (1 + 1 / 536870912) := by
  have s0 : (0:ℝ) < sm := by exact_mod_cast h
  refine ⟨by positivity, ?_, ?_⟩
  · have : ((1 + 1 / 2147483648) * 1152921504606846976 / (sm : ℝ)) ^ 2 * ((sm : ℝ) ^ 2 / (1152921504606846976 ^ 2 * (1 + 1 / 1073741824))) = (1 + 1 / 2147483648) ^ 2 / (1 + 1 / 1073741824) := by field_simp
    rw [this, le_div_iff₀ (by norm_num)]; norm_num
  · have i0 := div_up 4951760157141521099596496896 sm h
    unfold s3N
    generalize hq : Nat.add (Nat.div 4951760157141521099596496896 sm) 2 = q
    have iq : (4951760157141521099596496896 : ℝ) ≤ q * sm := by
      have e : (q : ℝ) = ((4951760157141521099596496896 / sm : ℕ) : ℝ) + 2 := by rw [← hq]; exact_mod_cast rfl
      rw [e]; push_cast at i0; nlinarith
    have s := (shr_bd (Nat.mul (Nat.mul q q) q) 64).2
    simp only [Nat.add_eq, Nat.mul_eq] at s ⊢
    generalize Nat.shiftRight (q * q * q) 64 = r at *
    push_cast at s ⊢
    have u : 1152921504606846976 / (sm : ℝ) ≤ q / 4294967296 := by rw [div_le_div_iff₀ s0 (by norm_num)]; linarith
    have u3 := pow_le_pow_left₀ (by positivity : 0 ≤ 1152921504606846976 / (sm : ℝ)) u 3
    have v : ((q : ℝ) / 4294967296) ^ 3 ≤ (r + 1) / 4294967296 := by
      rw [div_pow, div_le_div_iff₀ (by norm_num) (by norm_num)]
      have e : (2:ℝ) ^ 64 = 18446744073709551616 := by norm_num
      rw [e] at s
      nlinarith
    have w : ((1 + 1 / 2147483648) * 1152921504606846976 / (sm : ℝ)) ^ 3 = (1 + 1 / 2147483648) ^ 3 * (1152921504606846976 / (sm : ℝ)) ^ 3 := by ring
    rw [w]
    have r0 : (0:ℝ) ≤ (r + 1) / 4294967296 := by positivity
    calc (1 + 1 / 2147483648 : ℝ) ^ 3 * (1152921504606846976 / (sm : ℝ)) ^ 3 ≤ (1 + 1 / 536870912) * ((r + 1) / 4294967296) :=
          mul_le_mul (by norm_num) (u3.trans v) (by positivity) (by norm_num)
      _ = _ := by ring

set_option maxHeartbeats 3000000 in
/-- **The connection with the lanes** (`Lines/TriLn.lean`) -/
theorem TriNum.face {x0 x1 y0 y1 z0 z1 Wa Wb Wc sm tx ty tz Ma Mb Mc : ℕ} {C : Bool → Bool → Bool → Corn} (t : TriNum x0 x1 y0 y1 z0 z1 Wa Wb Wc C sm tx ty tz Ma Mb Mc) :
    FaceNum x0 x1 y0 y1 z0 z1 Wa Wb Wc sm tx ty tz Ma Mb Mc := by
  intro f w lo hi h ea eb ec lx ux ly uy lz uz hx hy hz
  have ix := t.ix
  have iy := t.iy
  have iz := t.iz
  obtain ⟨x5, x6, x7⟩ := ix.real
  obtain ⟨y5, y6, y7⟩ := iy.real
  obtain ⟨z5, z6, z7⟩ := iz.real
  have aa := abs1_eq Wa
  have ab := abs1_eq Wb
  have ac := abs1_eq Wc
  have zr := zr1_eq Wa Wb Wc
  rw [← ea] at aa zr
  rw [← eb] at ab zr
  rw [← ec] at ac zr
  obtain ⟨sp, s1, s3⟩ := s3_bd t.sm0
  have t0 (n : ℕ) : (0:ℝ) ≤ min ((n : ℝ) / 4294967296) (2 / 3) ∧ min ((n : ℝ) / 4294967296) (2 / 3) ≤ 2 / 3 := ⟨le_min (by positivity) (by norm_num), min_le_right _ _⟩
  have t1 (n : ℕ) : min ((n : ℝ) / 4294967296) (2 / 3) ≤ (n : ℝ) / 4294967296 := min_le_left _ _
  have s30 : (0:ℝ) ≤ (s3N sm : ℝ) / 4294967296 := by positivity
  have X1 {x0 x1 : ℕ} (h : IvOk x0 x1) : 1 / 2 ≤ (x1 : ℝ) / 1073741824 ∧ (x1 : ℝ) / 1073741824 ≤ 7 / 8 := h.rng true
  have sq {x0 x1 : ℕ} (h : IvOk x0 x1) : √(sqd x0 x1) = (x1 : ℝ) / 1073741824 - x0 / 1073741824 := by
    unfold sqd; exact Real.sqrt_sq (by have := h.real.2.1; linarith)
  have dD (p q r : ℝ) : Tammes.Loc.D q p r = Tammes.Loc.D p r q ∧ Tammes.Loc.D r q p = Tammes.Loc.D p r q := by unfold Tammes.Loc.D; constructor <;> ring
  -- the three sides
  obtain ⟨B1, M1, b1, e1, c1⟩ := side_corr (Cor := fun p r q => ∃ i j k, p = (en i x0 x1 : ℝ) / 1073741824 ∧ q = (en j y0 y1 : ℝ) / 1073741824 ∧ r = (en k z0 z1 : ℝ) / 1073741824)
    (wa := w f.a) (wb := w f.b) (wc := w f.c) (M := Ma) (Z := zr1 Wa Wb Wc) (m1 := 1 - ((x1 : ℝ) / 1073741824) ^ 2) (X1 ix) (sqd_bd ix) (sqd_bd iy) (sqd_bd iz) (t0 ty) (t0 tz)
    (by
      rintro p r q ⟨i, j, k, rfl, rfl, rfl⟩
      have o := t.corn i j k
      have := lane_poly (wa := w f.a) (wb := w f.b) (wc := w f.c) (M := Ma) o.a1 o.b1 o.c1 (by rw [ea, eb, ec]; exact (lin1_ge ..).trans (by exact_mod_cast t.Ma i j k))
      rw [zr]; unfold Qw; exact this)
    (by
      rintro p r q ⟨i, j, k, rfl, rfl, rfl⟩
      exact Qw_le_abs _ _ _ (ix.rng i) (iz.rng k) (iy.rng j) (t.corn i j k).D)
    (ka_bd ix)
    (le_trans (by linarith [(kB_mono (dx := sqd x0 x1) (by linarith [(X1 ix).1] : 0 ≤ (x1 : ℝ) / 1073741824) (sqd_bd iy).1 (sqd_bd iz).1 (t1 ty) (t1 tz)).1]) (kbc_bd ix iy iz).1)
    (le_trans (by linarith [(kB_mono (dx := sqd x0 x1) (by linarith [(X1 ix).1] : 0 ≤ (x1 : ℝ) / 1073741824) (sqd_bd iy).1 (sqd_bd iz).1 (t1 ty) (t1 tz)).2]) (kbc_bd ix iy iz).2)
    s30 rfl (sg_bd ix) (Nat.cast_nonneg _) (by rw [← aa, ← ab, ← ac]; exact corr1_ge ..)
  obtain ⟨B2, M2, b2, e2, c2⟩ := side_corr (Cor := fun q p r => ∃ i j k, p = (en i x0 x1 : ℝ) / 1073741824 ∧ q = (en j y0 y1 : ℝ) / 1073741824 ∧ r = (en k z0 z1 : ℝ) / 1073741824)
    (wa := w f.b) (wb := w f.c) (wc := w f.a) (M := Mb) (Z := zr1 Wa Wb Wc) (m1 := 1 - ((y1 : ℝ) / 1073741824) ^ 2) (X1 iy) (sqd_bd iy) (sqd_bd iz) (sqd_bd ix) (t0 tz) (t0 tx)
    (by
      rintro q p r ⟨i, j, k, rfl, rfl, rfl⟩
      have o := t.corn i j k
      have := lane_poly (wa := w f.b) (wb := w f.c) (wc := w f.a) (M := Mb) o.b2 o.c2 o.a2 (by
        have := (lin1_ge Wa Wb Wc (C i j k).a2 (C i j k).b2 (C i j k).c2).trans (by exact_mod_cast t.Mb i j k : _ ≤ (Mb : ℝ))
        rw [ea, eb, ec]; linarith)
      rw [zr]; unfold Qw; linarith)
    (by
      rintro q p r ⟨i, j, k, rfl, rfl, rfl⟩
      exact Qw_le_abs _ _ _ (iy.rng j) (ix.rng i) (iz.rng k) (by rw [(dD _ _ _).1]; exact (t.corn i j k).D))
    (ka_bd iy)
    (le_trans (by linarith [(kB_mono (dx := sqd y0 y1) (by linarith [(X1 iy).1] : 0 ≤ (y1 : ℝ) / 1073741824) (sqd_bd iz).1 (sqd_bd ix).1 (t1 tz) (t1 tx)).1]) (kbc_bd iy iz ix).1)
    (le_trans (by linarith [(kB_mono (dx := sqd y0 y1) (by linarith [(X1 iy).1] : 0 ≤ (y1 : ℝ) / 1073741824) (sqd_bd iz).1 (sqd_bd ix).1 (t1 tz) (t1 tx)).2]) (kbc_bd iy iz ix).2)
    s30 rfl (sg_bd iy) (Nat.cast_nonneg _) (by rw [← aa, ← ab, ← ac]; exact corr1_ge ..)
  obtain ⟨B3, M3, b3, e3, c3⟩ := side_corr (Cor := fun r q p => ∃ i j k, p = (en i x0 x1 : ℝ) / 1073741824 ∧ q = (en j y0 y1 : ℝ) / 1073741824 ∧ r = (en k z0 z1 : ℝ) / 1073741824)
    (wa := w f.c) (wb := w f.a) (wc := w f.b) (M := Mc) (Z := zr1 Wa Wb Wc) (m1 := 1 - ((z1 : ℝ) / 1073741824) ^ 2) (X1 iz) (sqd_bd iz) (sqd_bd ix) (sqd_bd iy) (t0 tx) (t0 ty)
    (by
      rintro r q p ⟨i, j, k, rfl, rfl, rfl⟩
      have o := t.corn i j k
      have := lane_poly (wa := w f.c) (wb := w f.a) (wc := w f.b) (M := Mc) o.c3 o.a3 o.b3 (by
        have := (lin1_ge Wa Wb Wc (C i j k).a3 (C i j k).b3 (C i j k).c3).trans (by exact_mod_cast t.Mc i j k : _ ≤ (Mc : ℝ))
        rw [ea, eb, ec]; linarith)
      rw [zr]; unfold Qw; linarith)
    (by
      rintro r q p ⟨i, j, k, rfl, rfl, rfl⟩
      exact Qw_le_abs _ _ _ (iz.rng k) (iy.rng j) (ix.rng i) (by rw [(dD _ _ _).2]; exact (t.corn i j k).D))
    (ka_bd iz)
    (le_trans (by linarith [(kB_mono (dx := sqd z0 z1) (by linarith [(X1 iz).1] : 0 ≤ (z1 : ℝ) / 1073741824) (sqd_bd ix).1 (sqd_bd iy).1 (t1 tx) (t1 ty)).1]) (kbc_bd iz ix iy).1)
    (le_trans (by linarith [(kB_mono (dx := sqd z0 z1) (by linarith [(X1 iz).1] : 0 ≤ (z1 : ℝ) / 1073741824) (sqd_bd ix).1 (sqd_bd iy).1 (t1 tx) (t1 ty)).2]) (kbc_bd iz ix iy).2)
    s30 rfl (sg_bd iz) (Nat.cast_nonneg _) (by rw [← aa, ← ab, ← ac]; exact corr1_ge ..)
  rw [sq ix, sq iy, sq iz] at e1 e2 e3
  have hx' : h f.e1 = ((x1 : ℝ) / 1073741824 - x0 / 1073741824) / 2 := by rw [hx, ux, lx]
  have hy' : h f.e2 = ((y1 : ℝ) / 1073741824 - y0 / 1073741824) / 2 := by rw [hy, uy, ly]
  have hz' : h f.e3 = ((z1 : ℝ) / 1073741824 - z0 / 1073741824) / 2 := by rw [hz, uz, lz]
  refine ⟨M1, M2, M3, ?_, fun k1 k2 k3 m hm => ?_⟩
  · have q1 : h f.e1 ^ 2 = sqd x0 x1 / 4 := by rw [hx']; unfold sqd; ring
    have q2 : h f.e2 ^ 2 = sqd y0 y1 / 4 := by rw [hy']; unfold sqd; ring
    have q3 : h f.e3 ^ 2 = sqd z0 z1 / 4 := by rw [hz']; unfold sqd; ring
    rw [q1, q2, q3]
    unfold corrT
    rw [Nat.cast_add, Nat.cast_add]
    linarith
  rw [← hx', ← hy', ← hz'] at e1 e2 e3
  have sm0 : (0:ℝ) < sm := by exact_mod_cast t.sm0
  have m0 {x0 x1 : ℕ} (h : IvOk x0 x1) : 0 < 1 - ((x1 : ℝ) / 1073741824) ^ 2 := om_pos (X1 h)
  refine FaceOk.of_corners_loc (t := ⟨k1, k2, k3, M1, M2, M3, m⟩) (d0 := (sm : ℝ) ^ 2 / (1152921504606846976 ^ 2 * (1 + 1 / 1073741824))) (s1 := (1 + 1 / 2147483648) * 1152921504606846976 / (sm : ℝ))
    (s3 := (s3N sm : ℝ) / 4294967296 * (1 + 1 / 536870912)) (m1 := 1 - ((x1 : ℝ) / 1073741824) ^ 2) (m2 := 1 - ((y1 : ℝ) / 1073741824) ^ 2) (m3 := 1 - ((z1 : ℝ) / 1073741824) ^ 2)
    (B1 := B1) (B2 := B2) (B3 := B3) (t1 := min ((tx : ℝ) / 4294967296) (2 / 3)) (t2 := min ((ty : ℝ) / 4294967296) (2 / 3)) (t3 := min ((tz : ℝ) / 4294967296) (2 / 3))
    (k1 := ⟨12 * (x1 / 1073741824) * min ((tz : ℝ) / 4294967296) (2 / 3), 6 * (1 + ((x1 : ℝ) / 1073741824) ^ 2) * min ((tz : ℝ) / 4294967296) (2 / 3), 6 * (1 + ((x1 : ℝ) / 1073741824) ^ 2) * min ((ty : ℝ) / 4294967296) (2 / 3), 12 * (x1 / 1073741824) * min ((ty : ℝ) / 4294967296) (2 / 3)⟩)
    (k2 := ⟨12 * (y1 / 1073741824) * min ((tx : ℝ) / 4294967296) (2 / 3), 6 * (1 + ((y1 : ℝ) / 1073741824) ^ 2) * min ((tx : ℝ) / 4294967296) (2 / 3), 6 * (1 + ((y1 : ℝ) / 1073741824) ^ 2) * min ((tz : ℝ) / 4294967296) (2 / 3), 12 * (y1 / 1073741824) * min ((tz : ℝ) / 4294967296) (2 / 3)⟩)
    (k3 := ⟨12 * (z1 / 1073741824) * min ((ty : ℝ) / 4294967296) (2 / 3), 6 * (1 + ((z1 : ℝ) / 1073741824) ^ 2) * min ((ty : ℝ) / 4294967296) (2 / 3), 6 * (1 + ((z1 : ℝ) / 1073741824) ^ 2) * min ((tx : ℝ) / 4294967296) (2 / 3), 12 * (z1 / 1073741824) * min ((tx : ℝ) / 4294967296) (2 / 3)⟩)
    ?_ ?_ ?_ (by rw [hx]; linarith) (by rw [hy]; linarith) (by rw [hz]; linarith) (div_pos (pow_pos sm0 2) (mul_pos (pow_pos (by norm_num) 2) (by norm_num))) sp s1 s3 (m0 ix) (m0 iy) (m0 iz) (by rw [ux]) (by rw [uy]) (by rw [uz])
    (by rw [ux]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩) (by rw [uy]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩) (by rw [uz]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩) e1 e2 e3 ?_
  · rw [lx, ux]; exact ⟨(ix.rng false).1, (X1 ix).2⟩
  · rw [ly, uy]; exact ⟨(iy.rng false).1, (X1 iy).2⟩
  · rw [lz, uz]; exact ⟨(iz.rng false).1, (X1 iz).2⟩
  · intro p hp q hq r hr
    have sel {x0 x1 : ℕ} {l u p : ℝ} (hl : l = x0 / 1073741824) (hu : u = x1 / 1073741824) (hp : p = l ∨ p = u) : ∃ i, p = (en i x0 x1 : ℝ) / 1073741824 := by
      rcases hp with e | e
      · exact ⟨false, by rw [e, hl]; rfl⟩
      · exact ⟨true, by rw [e, hu]; rfl⟩
    have val := hm p hp q hq r hr
    obtain ⟨i, hi⟩ := sel lx ux hp
    obtain ⟨j, hj⟩ := sel ly uy hq
    obtain ⟨k, hk⟩ := sel lz uz hr
    have o := t.corn i j k
    refine ⟨⟨?_, ?_, ?_, ?_⟩, b1 _ _ _ ⟨i, j, k, hi, hj, hk⟩, b2 _ _ _ ⟨i, j, k, hi, hj, hk⟩, b3 _ _ _ ⟨i, j, k, hi, hj, hk⟩, val⟩
    · have := o.s1
      rw [← hi, ← hj, ← hk] at this
      rw [div_le_iff₀ (by positivity)]
      have le : (sm : ℝ) ^ 2 ≤ ((C i j k).s : ℝ) ^ 2 := pow_le_pow_left₀ sm0.le (by exact_mod_cast t.sms i j k) 2
      linarith
    · rw [hi, hj, hk]; exact tm_bd ix iy iz t.tx i j k
    · rw [hi, hj, hk]; exact tm_bd iy ix iz t.ty j i k
    · rw [hi, hj, hk]; exact tm_bd iz ix iy t.tz k i j

end Lines.TriS
#print axioms Lines.TriS.TriNum.face
#print axioms Lines.TriS.lane_ang
