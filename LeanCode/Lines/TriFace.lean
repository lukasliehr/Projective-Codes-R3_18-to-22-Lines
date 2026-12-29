import Lines.TriPoly

/-! # A triangle of a state: everything from the eight corners

`FaceOk.of_corners`: the hypotheses `FaceOk` of the triangle rows follow from inequalities at the corners of the box: the determinant, the three polynomials `Qw`, the function of the row. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Set

/-- the determinant is concave in each variable: least at a corner -/
theorem D_ge {a₁ b₁ a₂ b₂ a₃ b₃ d : ℝ} (c : ∀ x, x = a₁ ∨ x = b₁ → ∀ y, y = a₂ ∨ y = b₂ → ∀ z, z = a₃ ∨ z = b₃ → d ≤ D x y z)
    {x y z : ℝ} (hx : x ∈ Icc a₁ b₁) (hy : y ∈ Icc a₂ b₂) (hz : z ∈ Icc a₃ b₃) : d ≤ D x y z := by
  have q (a b p r : ℝ) : Dips (fun t => D t p r) a b 0 := by
    have e : (fun t => D t p r) = fun t => (1 - p ^ 2 - r ^ 2) + (2 * p * r) * t + (-1) * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 := by funext t; unfold D; ring
    rw [e]
    have := poly_dips (c0 := 1 - p ^ 2 - r ^ 2) (c1 := 2 * p * r) (c2 := -1) (c3 := 0) (c4 := 0) (c5 := 0) (a := a) (b := b) (h := (b - a) / 2) (K := 0) le_rfl (by linarith)
      fun t _ => by norm_num
    simpa using this
  have := box_min (g := D) (fun y _ z _ => q a₁ b₁ y z)
    (fun x _ z _ => by
      have e : (fun y => D x y z) = fun t => D t x z := by funext t; unfold D; ring
      rw [e]; exact q a₂ b₂ x z)
    (fun x _ y _ => by
      have e : (fun z => D x y z) = fun t => D t x y := by funext t; unfold D; ring
      rw [e]; exact q a₃ b₃ x y) c hx hy hz
  linarith

theorem one_sub_sq_ge {a b x m : ℝ} (ha : m ≤ 1 - a ^ 2) (hb : m ≤ 1 - b ^ 2) (hx : x ∈ Icc a b) : m ≤ 1 - x ^ 2 := by
  have h1 := hx.1
  have h2 := hx.2
  rcases le_total 0 x with p | p
  · nlinarith
  · nlinarith

/-- `S ^ 3` from a lower bound of the determinant -/
theorem S3_le {x y z d0 s1 s3 : ℝ} (d0p : 0 < d0) (h : d0 ≤ D x y z) (s0 : 0 ≤ s1) (h1 : 1 ≤ s1 ^ 2 * d0) (h3 : s1 ^ 3 ≤ s3) : S x y z ^ 3 ≤ s3 := by
  have p := d0p.trans_le h
  have q := S_sq p
  have sp := S_pos p
  have : S x y z ≤ s1 := by
    by_contra c
    have a : s1 ^ 2 < S x y z ^ 2 := pow_lt_pow_left₀ (lt_of_not_ge c) s0 two_ne_zero
    nlinarith [mul_lt_mul_of_pos_right a p, mul_le_mul_of_nonneg_left h (sq_nonneg s1)]
  exact (pow_le_pow_left₀ sp.le this 3).trans h3

/-- the correction for the inside of the box, `h1` belongs to the changing side -/
def kap (wa wb wc h1 h2 h3 : ℝ) : ℝ :=
  (h1 ^ 2 * (|wa| * (33 / 10) + |wb| * (9 / 2) + |wc| * (9 / 2)) + h2 ^ 2 * (|wb| * (23 / 5) + |wc| * (47 / 10)) + h3 ^ 2 * (|wb| * (47 / 10) + |wc| * (23 / 5))) / 2

/-- **Everything at the corners.** `B1`, `B2`, `B3`: upper bounds of the polynomials for the three sides, with the corrections `kap`; `d0`: least determinant; `m1`, `m2`, `m3`: least `1 - x ^ 2`. -/
theorem FaceOk.of_corners {w lo hi h : ℕ → ℝ} {f : Fc} {t : Cf} {d0 s1 s3 m1 m2 m3 B1 B2 B3 : ℝ}
    (r1 : 1 / 2 ≤ lo f.e1 ∧ hi f.e1 ≤ 7 / 8) (r2 : 1 / 2 ≤ lo f.e2 ∧ hi f.e2 ≤ 7 / 8) (r3 : 1 / 2 ≤ lo f.e3 ∧ hi f.e3 ≤ 7 / 8)
    (h1 : hi f.e1 - lo f.e1 ≤ 2 * h f.e1) (h2 : hi f.e2 - lo f.e2 ≤ 2 * h f.e2) (h3 : hi f.e3 - lo f.e3 ≤ 2 * h f.e3)
    (d0p : 0 < d0) (sp : 0 ≤ s1) (hs : 1 ≤ s1 ^ 2 * d0) (hs3 : s1 ^ 3 ≤ s3)
    (m1p : 0 < m1) (m2p : 0 < m2) (m3p : 0 < m3) (hm1 : m1 ≤ 1 - hi f.e1 ^ 2) (hm2 : m2 ≤ 1 - hi f.e2 ^ 2) (hm3 : m3 ≤ 1 - hi f.e3 ^ 2)
    (M1 : s3 * max 0 (B1 + kap (w f.a) (w f.b) (w f.c) (h f.e1) (h f.e3) (h f.e2)) ≤ t.M1 * m1 ^ 2)
    (M2 : s3 * max 0 (B2 + kap (w f.b) (w f.c) (w f.a) (h f.e2) (h f.e1) (h f.e3)) ≤ t.M2 * m2 ^ 2)
    (M3 : s3 * max 0 (B3 + kap (w f.c) (w f.a) (w f.b) (h f.e3) (h f.e2) (h f.e1)) ≤ t.M3 * m3 ^ 2)
    (c : ∀ p, p = lo f.e1 ∨ p = hi f.e1 → ∀ q, q = lo f.e2 ∨ q = hi f.e2 → ∀ r, r = lo f.e3 ∨ r = hi f.e3 →
      d0 ≤ D p r q ∧ Qw (w f.a) (w f.b) (w f.c) p r q ≤ B1 ∧ Qw (w f.b) (w f.c) (w f.a) q p r ≤ B2 ∧ Qw (w f.c) (w f.a) (w f.b) r q p ≤ B3 ∧ t.m ≤ gF w f t p q r) :
    FaceOk w lo hi h f t := by
  have sq {a b x m : ℝ} (r : 1 / 2 ≤ a) (hb : m ≤ 1 - b ^ 2) (hx : x ∈ Icc a b) : m ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have dd : ∀ p ∈ Icc (lo f.e1) (hi f.e1), ∀ q ∈ Icc (lo f.e2) (hi f.e2), ∀ r ∈ Icc (lo f.e3) (hi f.e3), d0 ≤ D p r q := fun p hp q hq r hr =>
    D_ge (fun p hp r hr q hq => (c p hp q hq r hr).1) hp hr hq
  have good : ∀ p ∈ Icc (lo f.e1) (hi f.e1), ∀ q ∈ Icc (lo f.e2) (hi f.e2), ∀ r ∈ Icc (lo f.e3) (hi f.e3), Good p r q := fun p hp q hq r hr =>
    ⟨d0p.trans_le (dd p hp q hq r hr), m1p.trans_le (sq r1.1 hm1 hp), m3p.trans_le (sq r3.1 hm3 hr), m2p.trans_le (sq r2.1 hm2 hq)⟩
  have s0 : 0 ≤ s3 := (pow_nonneg sp 3).trans hs3
  have nn {B M m : ℝ} (mp : 0 < m) (h : s3 * max 0 B ≤ M * m ^ 2) : 0 ≤ M :=
    nonneg_of_mul_nonneg_left ((mul_nonneg s0 (le_max_left _ _)).trans h) (by positivity)
  refine ⟨good, fun p hp q hq r hr => ?_, fun p hp q hq r hr => ?_, fun p hp q hq r hr => ?_, nn m1p M1, nn m2p M2, nn m3p M3, h1, h2, h3,
    fun p hp q hq r hr => (c p hp q hq r hr).2.2.2.2⟩
  · have g := good p hp q hq r hr
    refine T2_le_poly g (S3_le d0p (dd p hp q hq r hr) sp hs hs3) m1p (sq r1.1 hm1 hp) (le_max_left _ _) (le_trans ?_ (le_max_right _ _)) M1
    exact Qw_le r1 r3 r2 h1 h3 h2 (fun p hp r hr q hq => (c p hp q hq r hr).2.1) hp hr hq
  · have g := (good p hp q hq r hr).rot.rot
    have e : D q p r = D p r q := by unfold D; ring
    refine T2_le_poly g (S3_le d0p (by rw [e]; exact dd p hp q hq r hr) sp hs hs3) m2p (sq r2.1 hm2 hq) (le_max_left _ _) (le_trans ?_ (le_max_right _ _)) M2
    exact Qw_le r2 r1 r3 h2 h1 h3 (fun q hq p hp r hr => (c p hp q hq r hr).2.2.1) hq hp hr
  · have g := (good p hp q hq r hr).rot
    have e : D r q p = D p r q := by unfold D; ring
    refine T2_le_poly g (S3_le d0p (by rw [e]; exact dd p hp q hq r hr) sp hs hs3) m3p (sq r3.1 hm3 hr) (le_max_left _ _) (le_trans ?_ (le_max_right _ _)) M3
    exact Qw_le r3 r2 r1 h3 h2 h1 (fun r hr q hq p hp => (c p hp q hq r hr).2.2.2.1) hr hq hp

end Lines.TriS
#print axioms Lines.TriS.FaceOk.of_corners
