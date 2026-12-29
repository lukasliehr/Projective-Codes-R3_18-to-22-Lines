import Tammes.LocAngle
import Tammes.LocCheck

/-! # Local uniqueness, part 5: the ranges computed by the checker are right -/

noncomputable section
namespace Tammes.Loc.K
open Real

theorem le_iff {a b : Int} : le a b = true ↔ a ≤ b := by
  unfold le
  split
  · next n h => simp only [true_iff]; have := Int.natCast_nonneg n; simp only [Int.ofNat_eq_natCast] at h; omega
  · next n h => simp only [Bool.false_eq_true, false_iff]; omega
theorem lt_iff {a b : Int} : lt a b = true ↔ a < b := by unfold lt; rw [le_iff]; omega
theorem mn_le (a b : Int) : mn a b ≤ a ∧ mn a b ≤ b := by
  unfold mn; split
  · next h => rw [le_iff] at h; omega
  · next h => rw [← Bool.not_eq_true, le_iff] at h; omega
theorem le_mx (a b : Int) : a ≤ mx a b ∧ b ≤ mx a b := by
  unfold mx; split
  · next h => rw [le_iff] at h; omega
  · next h => rw [← Bool.not_eq_true, le_iff] at h; omega

/-- the unit -/
def u : ℝ := 4294967296
theorem u_pos : 0 < u := by unfold u; norm_num
theorem sc_u : (sc : ℝ) = u := by unfold sc u; norm_num

/-- a real number in an interval -/
def In (x : Iv) (r : ℝ) : Prop := (x.lo : ℝ) ≤ r * u ∧ r * u ≤ x.hi

theorem mv_sound {x d : Iv} {r e s : ℝ} {t n : ℕ} (hr : In x r) (he : In d e) (d0 : d.lo ≤ 0) (d1 : 0 ≤ d.hi) (hn : 0 < n) (s0 : 0 ≤ s) (s1 : s * n ≤ t) :
    In (mv x d t n) (r + s * e) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have a0 : (d.lo : ℝ) ≤ 0 := by exact_mod_cast d0
  have a1 : (0:ℝ) ≤ d.hi := by exact_mod_cast d1
  have q1 : (((t * d.lo : ℤ) / (n:ℤ) : ℤ) : ℝ) ≤ s * (e * u) := by
    have h : (((t * d.lo : ℤ) / (n:ℤ) : ℤ) : ℝ) * n ≤ t * d.lo := by
      have := Int.ediv_mul_le ((t:ℤ) * d.lo) (b := (n:ℤ)) (by exact_mod_cast hn.ne')
      exact_mod_cast this
    have h2 : (t:ℝ) * d.lo ≤ s * n * d.lo := mul_le_mul_of_nonpos_right s1 a0
    have h3 : s * d.lo ≤ s * (e * u) := mul_le_mul_of_nonneg_left he.1 s0
    refine le_trans ?_ h3
    refine le_of_mul_le_mul_right ?_ n0
    linarith
  have q2 : (((-(t * d.hi) : ℤ) / (n:ℤ) : ℤ) : ℝ) ≤ -(s * (e * u)) := by
    have h : (((-(t * d.hi) : ℤ) / (n:ℤ) : ℤ) : ℝ) * n ≤ -(t * d.hi) := by
      have := Int.ediv_mul_le (-((t:ℤ) * d.hi)) (b := (n:ℤ)) (by exact_mod_cast hn.ne')
      exact_mod_cast this
    have h2 : s * n * d.hi ≤ (t:ℝ) * d.hi := mul_le_mul_of_nonneg_right s1 a1
    have h3 : s * (e * u) ≤ s * d.hi := mul_le_mul_of_nonneg_left he.2 s0
    refine le_trans ?_ (neg_le_neg h3)
    refine le_of_mul_le_mul_right ?_ n0
    linarith
  unfold In mv
  push_cast at q1 q2 ⊢
  constructor
  · linarith [hr.1]
  · linarith [hr.2]

/-! ## the determinant -/

def dr (x y z : ℝ) : ℝ := u ^ 3 + 2 * (x * y * z) - u * (x * x + y * y + z * z)
theorem dval_cast (x y z : Int) : ((dval x y z : Int) : ℝ) = dr x y z := by
  unfold dval dr; push_cast; rw [sc_u]; ring
theorem dr_eq (x y z : ℝ) : dr (x * u) (y * u) (z * u) = u ^ 3 * D x y z := by unfold dr D; ring

theorem between {l h x : ℝ} (h1 : l ≤ x) (h2 : x ≤ h) : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x = l + t * (h - l) := by
  rcases eq_or_lt_of_le (h1.trans h2) with e | e
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · have : 0 < h - l := by linarith
    refine ⟨(x - l) / (h - l), div_nonneg (by linarith) this.le, (div_le_one this).mpr (by linarith), ?_⟩
    field_simp; ring

theorem conc_lo {f : ℝ → ℝ} {a b l h x m : ℝ} (hf : ∀ x, f x = a + b * x - u * x ^ 2) (h1 : l ≤ x) (h2 : x ≤ h) (hl : m ≤ f l) (hh : m ≤ f h) : m ≤ f x := by
  obtain ⟨t, t0, t1, rfl⟩ := between h1 h2
  rw [hf] at *
  have := mul_nonneg (mul_nonneg u_pos.le (mul_nonneg t0 (sub_nonneg.mpr t1))) (sq_nonneg (h - l))
  nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr t1), mul_le_mul_of_nonneg_left hh t0]

theorem conc_hi {f : ℝ → ℝ} {a b l h x m : ℝ} (hf : ∀ x, f x = a + b * x - u * x ^ 2) (h1 : l ≤ x) (h2 : x ≤ h) (hl : f l ≤ m) (hh : f h ≤ m) :
    f x ≤ m + u * (h - l) ^ 2 / 4 := by
  obtain ⟨t, t0, t1, rfl⟩ := between h1 h2
  rw [hf] at *
  have := mul_nonneg u_pos.le (mul_nonneg (sq_nonneg (2 * t - 1)) (sq_nonneg (h - l)))
  nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr t1), mul_le_mul_of_nonneg_left hh t0]

theorem dr_x (y z x : ℝ) : dr x y z = (u ^ 3 - u * (y * y + z * z)) + 2 * (y * z) * x - u * x ^ 2 := by unfold dr; ring
theorem dr_y (x z y : ℝ) : dr x y z = (u ^ 3 - u * (x * x + z * z)) + 2 * (x * z) * y - u * y ^ 2 := by unfold dr; ring
theorem dr_z (x y z : ℝ) : dr x y z = (u ^ 3 - u * (x * x + y * y)) + 2 * (x * y) * z - u * z ^ 2 := by unfold dr; ring

theorem dlo_sound {x y z : Iv} {a b c : ℝ} (ha : In x a) (hb : In y b) (hc : In z c) : ((dlo x y z : Int) : ℝ) ≤ u ^ 3 * D a b c := by
  rw [← dr_eq]
  have m1 := mn_le (mn (mn (dval x.lo y.lo z.lo) (dval x.lo y.lo z.hi)) (mn (dval x.lo y.hi z.lo) (dval x.lo y.hi z.hi)))
    (mn (mn (dval x.hi y.lo z.lo) (dval x.hi y.lo z.hi)) (mn (dval x.hi y.hi z.lo) (dval x.hi y.hi z.hi)))
  have m2 := mn_le (mn (dval x.lo y.lo z.lo) (dval x.lo y.lo z.hi)) (mn (dval x.lo y.hi z.lo) (dval x.lo y.hi z.hi))
  have m3 := mn_le (mn (dval x.hi y.lo z.lo) (dval x.hi y.lo z.hi)) (mn (dval x.hi y.hi z.lo) (dval x.hi y.hi z.hi))
  have a1 := mn_le (dval x.lo y.lo z.lo) (dval x.lo y.lo z.hi)
  have a2 := mn_le (dval x.lo y.hi z.lo) (dval x.lo y.hi z.hi)
  have a3 := mn_le (dval x.hi y.lo z.lo) (dval x.hi y.lo z.hi)
  have a4 := mn_le (dval x.hi y.hi z.lo) (dval x.hi y.hi z.hi)
  unfold dlo
  generalize mn (mn (mn (dval x.lo y.lo z.lo) (dval x.lo y.lo z.hi)) (mn (dval x.lo y.hi z.lo) (dval x.lo y.hi z.hi)))
    (mn (mn (dval x.hi y.lo z.lo) (dval x.hi y.lo z.hi)) (mn (dval x.hi y.hi z.lo) (dval x.hi y.hi z.hi))) = m at *
  have c1 : (m:ℝ) ≤ dr x.lo y.lo z.lo := by rw [← dval_cast]; exact_mod_cast (by omega : m ≤ _)
  have c2 : (m:ℝ) ≤ dr x.lo y.lo z.hi := by rw [← dval_cast]; exact_mod_cast (by omega : m ≤ _)
  have c3 : (m:ℝ) ≤ dr x.lo y.hi z.lo := by rw [← dval_cast]; exact_mod_cast (by omega : m ≤ _)
  have c4 : (m:ℝ) ≤ dr x.lo y.hi z.hi := by rw [← dval_cast]; exact_mod_cast (by omega : m ≤ _)
  have c5 : (m:ℝ) ≤ dr x.hi y.lo z.lo := by rw [← dval_cast]; exact_mod_cast (by omega : m ≤ _)
  have c6 : (m:ℝ) ≤ dr x.hi y.lo z.hi := by rw [← dval_cast]; exact_mod_cast (by omega : m ≤ _)
  have c7 : (m:ℝ) ≤ dr x.hi y.hi z.lo := by rw [← dval_cast]; exact_mod_cast (by omega : m ≤ _)
  have c8 : (m:ℝ) ≤ dr x.hi y.hi z.hi := by rw [← dval_cast]; exact_mod_cast (by omega : m ≤ _)
  have z' (p q : ℝ) := conc_lo (f := fun z => dr p q z) (dr_z p q) hc.1 hc.2 (m := m)
  have y' (p q : ℝ) := conc_lo (f := fun y => dr p y q) (dr_y p q) hb.1 hb.2 (m := m)
  exact conc_lo (f := fun x => dr x (b * u) (c * u)) (dr_x _ _) ha.1 ha.2 (y' _ _ (z' _ _ c1 c2) (z' _ _ c3 c4)) (y' _ _ (z' _ _ c5 c6) (z' _ _ c7 c8))

theorem dhi_sound {x y z : Iv} {a b c : ℝ} (ha : In x a) (hb : In y b) (hc : In z c) : 4 * (u ^ 3 * D a b c) ≤ ((dhi x y z : Int) : ℝ) := by
  rw [← dr_eq]
  have m1 := le_mx (mx (mx (dval x.lo y.lo z.lo) (dval x.lo y.lo z.hi)) (mx (dval x.lo y.hi z.lo) (dval x.lo y.hi z.hi)))
    (mx (mx (dval x.hi y.lo z.lo) (dval x.hi y.lo z.hi)) (mx (dval x.hi y.hi z.lo) (dval x.hi y.hi z.hi)))
  have m2 := le_mx (mx (dval x.lo y.lo z.lo) (dval x.lo y.lo z.hi)) (mx (dval x.lo y.hi z.lo) (dval x.lo y.hi z.hi))
  have m3 := le_mx (mx (dval x.hi y.lo z.lo) (dval x.hi y.lo z.hi)) (mx (dval x.hi y.hi z.lo) (dval x.hi y.hi z.hi))
  have a1 := le_mx (dval x.lo y.lo z.lo) (dval x.lo y.lo z.hi)
  have a2 := le_mx (dval x.lo y.hi z.lo) (dval x.lo y.hi z.hi)
  have a3 := le_mx (dval x.hi y.lo z.lo) (dval x.hi y.lo z.hi)
  have a4 := le_mx (dval x.hi y.hi z.lo) (dval x.hi y.hi z.hi)
  unfold dhi
  generalize mx (mx (mx (dval x.lo y.lo z.lo) (dval x.lo y.lo z.hi)) (mx (dval x.lo y.hi z.lo) (dval x.lo y.hi z.hi)))
    (mx (mx (dval x.hi y.lo z.lo) (dval x.hi y.lo z.hi)) (mx (dval x.hi y.hi z.lo) (dval x.hi y.hi z.hi))) = m at *
  have c1 : dr x.lo y.lo z.lo ≤ (m:ℝ) := by rw [← dval_cast]; exact_mod_cast (by omega : _ ≤ m)
  have c2 : dr x.lo y.lo z.hi ≤ (m:ℝ) := by rw [← dval_cast]; exact_mod_cast (by omega : _ ≤ m)
  have c3 : dr x.lo y.hi z.lo ≤ (m:ℝ) := by rw [← dval_cast]; exact_mod_cast (by omega : _ ≤ m)
  have c4 : dr x.lo y.hi z.hi ≤ (m:ℝ) := by rw [← dval_cast]; exact_mod_cast (by omega : _ ≤ m)
  have c5 : dr x.hi y.lo z.lo ≤ (m:ℝ) := by rw [← dval_cast]; exact_mod_cast (by omega : _ ≤ m)
  have c6 : dr x.hi y.lo z.hi ≤ (m:ℝ) := by rw [← dval_cast]; exact_mod_cast (by omega : _ ≤ m)
  have c7 : dr x.hi y.hi z.lo ≤ (m:ℝ) := by rw [← dval_cast]; exact_mod_cast (by omega : _ ≤ m)
  have c8 : dr x.hi y.hi z.hi ≤ (m:ℝ) := by rw [← dval_cast]; exact_mod_cast (by omega : _ ≤ m)
  have z' (p q : ℝ) := conc_hi (f := fun z => dr p q z) (dr_z p q) hc.1 hc.2 (m := m)
  have y' (p q M : ℝ) := conc_hi (f := fun y => dr p y q) (dr_y p q) hb.1 hb.2 (m := M)
  have key := conc_hi (f := fun x => dr x (b * u) (c * u)) (dr_x _ _) ha.1 ha.2 (y' _ _ _ (z' _ _ c1 c2) (z' _ _ c3 c4)) (y' _ _ _ (z' _ _ c5 c6) (z' _ _ c7 c8))
  unfold sqw
  push_cast
  rw [sc_u]
  linarith

theorem sc5_u : ((sc5 : Int) : ℝ) = u ^ 5 := by unfold sc5; push_cast; rw [sc_u]; ring

theorem inside_sound {x : Iv} {a : ℝ} (h : inside x = true) (ha : In x a) : 0 < 1 - a ^ 2 := by
  unfold inside at h
  simp only [Bool.and_eq_true, lt_iff, le_iff] at h
  have h1 : -u < (x.lo : ℝ) := by rw [← sc_u]; exact_mod_cast h.1.1
  have h2 : (x.hi : ℝ) < u := by rw [← sc_u]; exact_mod_cast h.2
  have u0 := u_pos
  have l : -1 < a := by by_contra! c; nlinarith [ha.1]
  have r : a < 1 := by by_contra! c; nlinarith [ha.2]
  nlinarith

/-! ## the control points -/

/-- affine functions -/
theorem aff {f : ℝ → ℝ} {a b l h x : ℝ} (hf : ∀ x, f x = a + b * x) (h1 : l ≤ x) (h2 : x ≤ h) (hl : 0 ≤ f l) (hh : 0 ≤ f h) : 0 ≤ f x := by
  obtain ⟨t, t0, t1, rfl⟩ := between h1 h2
  rw [hf] at *
  nlinarith [mul_nonneg (sub_nonneg.mpr t1) hl, mul_nonneg t0 hh]

def ctl (wb wc k p q y z : ℝ) : ℝ := u * (wb * (2 * (u * y) - (p + q) * z) + wc * (2 * (u * z) - (p + q) * y)) - k * (2 * (u * u - p * q))

theorem bern {wb wc k xl xh yl yh zl zh x y z : ℝ} (x1 : xl ≤ x) (x2 : x ≤ xh) (y1 : yl ≤ y) (y2 : y ≤ yh) (z1 : zl ≤ z) (z2 : z ≤ zh)
    (h : ∀ p q, (p = xl ∧ q = xl) ∨ (p = xl ∧ q = xh) ∨ (p = xh ∧ q = xh) →
      0 ≤ ctl wb wc k p q yl zl ∧ 0 ≤ ctl wb wc k p q yl zh ∧ 0 ≤ ctl wb wc k p q yh zl ∧ 0 ≤ ctl wb wc k p q yh zh) : 0 ≤ ctl wb wc k x x y z := by
  have g (p q) (c : (p = xl ∧ q = xl) ∨ (p = xl ∧ q = xh) ∨ (p = xh ∧ q = xh)) : 0 ≤ ctl wb wc k p q y z := by
    obtain ⟨a1, a2, a3, a4⟩ := h p q c
    have fz (y : ℝ) : ∀ z, ctl wb wc k p q y z = (u * (wb * (2 * (u * y)) - wc * (p + q) * y) - k * (2 * (u * u - p * q))) + u * (wc * (2 * u) - wb * (p + q)) * z := by
      intro z; unfold ctl; ring
    have fy (z : ℝ) : ∀ y, ctl wb wc k p q y z = (u * (wc * (2 * (u * z)) - wb * (p + q) * z) - k * (2 * (u * u - p * q))) + u * (wb * (2 * u) - wc * (p + q)) * y := by
      intro z; unfold ctl; ring
    exact aff (f := fun y => ctl wb wc k p q y z) (fy z) y1 y2 (aff (fz _) z1 z2 a1 a2) (aff (fz _) z1 z2 a3 a4)
  have b1 := g xl xl (by simp)
  have b2 := g xl xh (by simp)
  have b3 := g xh xh (by simp)
  obtain ⟨t, t0, t1, rfl⟩ := between x1 x2
  have e : ctl wb wc k (xl + t * (xh - xl)) (xl + t * (xh - xl)) y z
      = (1 - t) ^ 2 * ctl wb wc k xl xl y z + 2 * ((1 - t) * t) * ctl wb wc k xl xh y z + t ^ 2 * ctl wb wc k xh xh y z := by unfold ctl; ring
  rw [e]
  have t2 := sub_nonneg.mpr t1
  positivity

/-- one control point with its rounding -/
theorem pt_sound (wb wc : Int) {p q y z : Int} (hm : 0 < sc * sc - p * q) :
    0 ≤ ctl wb wc ((lin wb wc (pt p q y z) - (ab wb + ab wc) : Int)) p q y z ∧
    0 ≤ ctl (-wb) (-wc) (-((lin wb wc (pt p q y z) + (ab wb + ab wc) : Int) : ℝ)) p q y z := by
  have m0 : (0:ℝ) < 2 * (u * u - p * q) := by rw [← sc_u]; exact_mod_cast (by linarith : 0 < 2 * (sc * sc - p * q))
  have r (A : Int) : ((A / (2 * (sc * sc - p * q)) : Int) : ℝ) * (2 * (u * u - p * q)) ≤ A ∧ (A:ℝ) ≤ ((A / (2 * (sc * sc - p * q)) : Int) + 1 : ℝ) * (2 * (u * u - p * q)) := by
    have h1 := Int.ediv_mul_le A (b := 2 * (sc * sc - p * q)) (by omega)
    have h2 := (Int.lt_ediv_add_one_mul_self A (b := 2 * (sc * sc - p * q)) (by omega)).le
    rw [← sc_u]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have r1 := r ((2 * (sc * y) - (p + q) * z) * sc)
  have r2 := r ((2 * (sc * z) - (p + q) * y) * sc)
  have hab (w : Int) : (w:ℝ) ≤ ab w ∧ -(w:ℝ) ≤ ab w := by
    have := le_mx w (-w)
    unfold ab
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have b1 := hab wb
  have b2 := hab wc
  unfold pt lin ctl
  simp only
  generalize ((2 * (sc * y) - (p + q) * z) * sc / (2 * (sc * sc - p * q)) : Int) = al at *
  generalize ((2 * (sc * z) - (p + q) * y) * sc / (2 * (sc * sc - p * q)) : Int) = be at *
  push_cast at r1 r2 ⊢
  rw [sc_u] at r1 r2
  generalize (2 * (u * u - p * q) : ℝ) = M at *
  -- write the products as `al * M + s`, `0 ≤ s ≤ M`
  obtain ⟨s1, e1⟩ : ∃ s, (2 * (u * y) - (p + q) * z) * u = al * M + s := ⟨_, (add_sub_cancel _ _).symm⟩
  obtain ⟨s2, e2⟩ : ∃ s, (2 * (u * z) - (p + q) * y) * u = be * M + s := ⟨_, (add_sub_cancel _ _).symm⟩
  rw [e1] at r1
  rw [e2] at r2
  have p1 : 0 ≤ s1 := by linarith [r1.1]
  have p2 : s1 ≤ M := by linarith [r1.2]
  have p3 : 0 ≤ s2 := by linarith [r2.1]
  have p4 : s2 ≤ M := by linarith [r2.2]
  have key (w a s : ℝ) (h1 : w ≤ a) (h2 : -w ≤ a) (s0 : 0 ≤ s) (s1 : s ≤ M) : -(a * M) ≤ w * s ∧ w * s ≤ a * M := by
    have a0 : 0 ≤ a := by linarith
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 s0, mul_le_mul_of_nonneg_right h2 s0, mul_le_mul_of_nonneg_left s1 a0]
  have k1 := key wb (ab wb) s1 b1.1 b1.2 p1 p2
  have k2 := key wc (ab wc) s2 b2.1 b2.2 p3 p4
  constructor
  · have : u * (wb * (2 * (u * y) - (p + q) * z) + wc * (2 * (u * z) - (p + q) * y)) = wb * (al * M + s1) + wc * (be * M + s2) := by
      rw [← e1, ← e2]; ring
    rw [this]; nlinarith [k1.1, k2.1]
  · have : u * (-wb * (2 * (u * y) - (p + q) * z) + -wc * (2 * (u * z) - (p + q) * y)) = -(wb * (al * M + s1) + wc * (be * M + s2)) := by
      rw [← e1, ← e2]; ring
    rw [this]; nlinarith [k1.2, k2.2]

theorem least_le (wb wc : Int) {p : Int × Int} : ∀ {l : List (Int × Int)}, p ∈ l → least wb wc l ≤ lin wb wc p
  | q :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact (mn_le _ _).1
    · exact (mn_le _ _).2.trans (least_le wb wc h)
theorem le_most (wb wc : Int) {p : Int × Int} : ∀ {l : List (Int × Int)}, p ∈ l → lin wb wc p ≤ most wb wc l
  | q :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact (le_mx _ _).1
    · exact (le_most wb wc h).trans (le_mx _ _).2

theorem ctl_mono {wb wc k k' p q y z : ℝ} (h : 0 < u * u - p * q) (hk : k' ≤ k) (c : 0 ≤ ctl wb wc k p q y z) : 0 ≤ ctl wb wc k' p q y z := by
  unfold ctl at *; nlinarith

/-- **The linear forms on a box.** -/
theorem pts_sound (wb wc : Int) {x y z : Iv} {a b c : ℝ} (hx : inside x = true) (ha : In x a) (hb : In y b) (hc : In z c) :
    (least wb wc (pts x y z) - (ab wb + ab wc) : ℝ) ≤ (wb * ((b - a * c) / (1 - a ^ 2)) + wc * ((c - a * b) / (1 - a ^ 2))) * u ∧
    (wb * ((b - a * c) / (1 - a ^ 2)) + wc * ((c - a * b) / (1 - a ^ 2))) * u ≤ (most wb wc (pts x y z) + (ab wb + ab wc) : ℝ) := by
  have h0 := inside_sound hx ha
  have hx' := hx
  unfold inside at hx'
  simp only [Bool.and_eq_true, lt_iff, le_iff] at hx'
  obtain ⟨⟨i1, i2⟩, i3⟩ := hx'
  have sp : (0:Int) < sc := by unfold sc; norm_num
  have pos (p q : Int) (hp1 : -sc < p) (hp2 : p < sc) (hq1 : -sc < q) (hq2 : q < sc) : 0 < sc * sc - p * q := by nlinarith
  have P (p q : Int) (hc : (p = x.lo ∧ q = x.lo) ∨ (p = x.lo ∧ q = x.hi) ∨ (p = x.hi ∧ q = x.hi)) : 0 < sc * sc - p * q := by
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact pos _ _ (by omega) (by omega) (by omega) (by omega)
  have mem (p q : Int) (hc : (p = x.lo ∧ q = x.lo) ∨ (p = x.lo ∧ q = x.hi) ∨ (p = x.hi ∧ q = x.hi)) :
      pt p q y.lo z.lo ∈ pts x y z ∧ pt p q y.lo z.hi ∈ pts x y z ∧ pt p q y.hi z.lo ∈ pts x y z ∧ pt p q y.hi z.hi ∈ pts x y z := by
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pts, pts4]
  have Pr (p q : Int) (hc : (p = x.lo ∧ q = x.lo) ∨ (p = x.lo ∧ q = x.hi) ∨ (p = x.hi ∧ q = x.hi)) : (0:ℝ) < u * u - p * q := by rw [← sc_u]; exact_mod_cast P p q hc
  have cast (p q : ℝ) (hc : (p = x.lo ∧ q = x.lo) ∨ (p = x.lo ∧ q = x.hi) ∨ (p = x.hi ∧ q = x.hi)) :
      ∃ p' q' : Int, p = p' ∧ q = q' ∧ ((p' = x.lo ∧ q' = x.lo) ∨ (p' = x.lo ∧ q' = x.hi) ∨ (p' = x.hi ∧ q' = x.hi)) := by
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl, by simp⟩
    · exact ⟨_, _, rfl, rfl, by simp⟩
    · exact ⟨_, _, rfl, rfl, by simp⟩
  have low (p q Y Z : Int) (hc : (p = x.lo ∧ q = x.lo) ∨ (p = x.lo ∧ q = x.hi) ∨ (p = x.hi ∧ q = x.hi)) (m : pt p q Y Z ∈ pts x y z) : 0 ≤ ctl wb wc (least wb wc (pts x y z) - (ab wb + ab wc) : ℝ) p q Y Z := by
    refine ctl_mono (Pr p q hc) ?_ (pt_sound wb wc (y := Y) (z := Z) (P p q hc)).1
    have := least_le wb wc m
    push_cast
    have : ((least wb wc (pts x y z) : Int) : ℝ) ≤ lin wb wc (pt p q Y Z) := by exact_mod_cast this
    linarith
  have upp (p q Y Z : Int) (hc : (p = x.lo ∧ q = x.lo) ∨ (p = x.lo ∧ q = x.hi) ∨ (p = x.hi ∧ q = x.hi)) (m : pt p q Y Z ∈ pts x y z) : 0 ≤ ctl (-wb) (-wc) (-(most wb wc (pts x y z) + (ab wb + ab wc)) : ℝ) p q Y Z := by
    refine ctl_mono (Pr p q hc) ?_ (pt_sound wb wc (y := Y) (z := Z) (P p q hc)).2
    have := le_most wb wc m
    push_cast
    have : (lin wb wc (pt p q Y Z) : ℝ) ≤ ((most wb wc (pts x y z) : Int) : ℝ) := by exact_mod_cast this
    linarith
  have g1 := bern (wb := wb) (wc := wc) ha.1 ha.2 hb.1 hb.2 hc.1 hc.2 (k := (least wb wc (pts x y z) - (ab wb + ab wc) : ℝ)) fun p q c => by
    obtain ⟨p', q', rfl, rfl, c'⟩ := cast p q c
    obtain ⟨m1, m2, m3, m4⟩ := mem p' q' c'
    exact ⟨low _ _ _ _ c' m1, low _ _ _ _ c' m2, low _ _ _ _ c' m3, low _ _ _ _ c' m4⟩
  have g2 := bern (wb := -wb) (wc := -wc) ha.1 ha.2 hb.1 hb.2 hc.1 hc.2 (k := (-(most wb wc (pts x y z) + (ab wb + ab wc)) : ℝ)) fun p q c => by
    obtain ⟨p', q', rfl, rfl, c'⟩ := cast p q c
    obtain ⟨m1, m2, m3, m4⟩ := mem p' q' c'
    exact ⟨upp _ _ _ _ c' m1, upp _ _ _ _ c' m2, upp _ _ _ _ c' m3, upp _ _ _ _ c' m4⟩
  have e (wb wc k : ℝ) : ctl wb wc k (a * u) (a * u) (b * u) (c * u) = 2 * u ^ 2 * (1 - a ^ 2) * ((wb * ((b - a * c) / (1 - a ^ 2)) + wc * ((c - a * b) / (1 - a ^ 2))) * u - k) := by
    have := h0.ne'
    unfold ctl; field_simp; ring
  rw [e] at g1 g2
  have c0 : 0 < 2 * u ^ 2 * (1 - a ^ 2) := mul_pos (mul_pos two_pos (pow_pos u_pos 2)) h0
  have q1 := nonneg_of_mul_nonneg_right g1 c0
  have q2 := nonneg_of_mul_nonneg_right g2 c0
  constructor <;> linarith

/-- **The range of the derivative on a box.** -/
theorem cell_sound (wa wb wc : Int) {x y z : Iv} {na nb nc : ℕ} {sl sh : Int} {a b c : ℝ} (h : boxOk x y z sl sh = true) (ha : In x a) (hb : In y b) (hc : In z c) :
    Good a b c ∧ (flo ⟨na, nb, nc, pts x y z, sl, sh⟩ wa wb wc : ℝ) ≤ F wa wb wc a b c * u ^ 2 ∧
      F wa wb wc a b c * u ^ 2 ≤ (fhi ⟨na, nb, nc, pts x y z, sl, sh⟩ wa wb wc : ℝ) := by
  unfold boxOk at h
  simp only [Bool.and_eq_true, lt_iff, le_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have u0 := u_pos
  have d1 := dlo_sound ha hb hc
  have d2 := dhi_sound ha hb hc
  have dl : (0:ℝ) < dlo x y z := by exact_mod_cast h1
  have D0 : 0 < D a b c := by
    by_contra! n
    nlinarith [mul_nonneg (pow_pos u0 3).le (neg_nonneg.mpr n)]
  have good : Good a b c := ⟨D0, inside_sound hx ha, inside_sound hy hb, inside_sound hz hc⟩
  have s0 := S_pos D0
  have s2 := S_sq D0
  have hsh : (0:ℝ) < sh := by exact_mod_cast h2
  have hsl : (0:ℝ) ≤ sl := by exact_mod_cast h4
  have r3 : u ^ 5 ≤ (sh:ℝ) * sh * dlo x y z := by rw [← sc5_u]; exact_mod_cast h3
  have r5 : (sl:ℝ) * sl * dhi x y z ≤ 4 * u ^ 5 := by rw [← sc5_u]; exact_mod_cast h5
  have s0u : 0 < S a b c * u := mul_pos s0 u0
  have s2u : (S a b c * u) ^ 2 * (u ^ 3 * D a b c) = u ^ 5 := by linear_combination u ^ 5 * s2
  have d0u : 0 < u ^ 3 * D a b c := mul_pos (pow_pos u0 3) D0
  have up : S a b c * u ≤ sh := by
    by_contra! n
    have n2 : (sh:ℝ) * sh < (S a b c * u) ^ 2 := by nlinarith
    have := mul_lt_mul_of_pos_right n2 dl
    have := mul_le_mul_of_nonneg_left d1 (sq_nonneg (S a b c * u))
    linarith
  have lo : (sl:ℝ) ≤ S a b c * u := by
    by_contra! n
    have n2 : (S a b c * u) ^ 2 < (sl:ℝ) * sl := by nlinarith
    have := mul_lt_mul_of_pos_right n2 d0u
    have := mul_le_mul_of_nonneg_left d2 (mul_self_nonneg (sl:ℝ))
    linarith
  obtain ⟨p1, p2⟩ := pts_sound wb wc hx ha hb hc
  have eF : F wa wb wc a b c * u ^ 2 = ((wb * ((b - a * c) / (1 - a ^ 2)) + wc * ((c - a * b) / (1 - a ^ 2))) * u - wa * u) * (S a b c * u) := by
    unfold F P Q; ring
  rw [eF]
  generalize (wb * ((b - a * c) / (1 - a ^ 2)) + wc * ((c - a * b) / (1 - a ^ 2))) * u = G at *
  generalize S a b c * u = q at *
  refine ⟨good, ?_, ?_⟩
  · unfold flo scaleLo
    simp only
    have g : ((least wb wc (pts x y z) - (ab wb + ab wc) - wa * sc : Int) : ℝ) ≤ G - wa * u := by push_cast; rw [sc_u]; linarith
    generalize least wb wc (pts x y z) - (ab wb + ab wc) - wa * sc = g' at *
    split
    · next h => rw [le_iff] at h; have h' : (0:ℝ) ≤ g' := by exact_mod_cast h
                push_cast; exact mul_le_mul g lo hsl (h'.trans g)
    · next h => rw [← Bool.not_eq_true, le_iff] at h; have h' : (g':ℝ) < 0 := by exact_mod_cast not_le.mp h
                push_cast; exact (mul_le_mul_of_nonpos_left up h'.le).trans (mul_le_mul_of_nonneg_right g s0u.le)
  · unfold fhi scaleHi
    simp only
    have g : G - wa * u ≤ ((most wb wc (pts x y z) + (ab wb + ab wc) - wa * sc : Int) : ℝ) := by push_cast; rw [sc_u]; linarith
    generalize most wb wc (pts x y z) + (ab wb + ab wc) - wa * sc = g' at *
    split
    · next h => rw [le_iff] at h; have h' : (0:ℝ) ≤ g' := by exact_mod_cast h
                push_cast; exact mul_le_mul g up s0u.le h'
    · next h => rw [← Bool.not_eq_true, le_iff] at h; have h' : (g':ℝ) < 0 := by exact_mod_cast not_le.mp h
                push_cast; exact (mul_le_mul_of_nonneg_right g s0u.le).trans (mul_le_mul_of_nonpos_left lo h'.le)

end Tammes.Loc.K
