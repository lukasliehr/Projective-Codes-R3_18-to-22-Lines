import Lines.TriFace

/-! # The bound of the second derivatives with constants of the box

Like `Qw_le` and `FaceOk.of_corners`, but the second derivatives of the polynomials in the two sides that do not change are `12 x (y - x z)` and `6 (1 + x ^ 2) (z - x y)`;
`y - x z` and `z - x y` are linear in each variable, so bounds at the corners are bounds on the box. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Set

theorem lin_dips (c0 c1 a b : ℝ) : Dips (fun t => c0 + c1 * t) a b 0 := by
  have := poly_dips (c0 := c0) (c1 := c1) (c2 := 0) (c3 := 0) (c4 := 0) (c5 := 0) (a := a) (b := b) (h := (b - a) / 2) (K := 0) le_rfl (by linarith) fun t _ => by norm_num
  simpa using this

/-- `|y - x z|` is largest at a corner -/
theorem abs_ge_corner {a₁ b₁ a₂ b₂ a₃ b₃ T : ℝ} (c : ∀ x, x = a₁ ∨ x = b₁ → ∀ y, y = a₂ ∨ y = b₂ → ∀ z, z = a₃ ∨ z = b₃ → |y - x * z| ≤ T)
    {x y z : ℝ} (hx : x ∈ Icc a₁ b₁) (hy : y ∈ Icc a₂ b₂) (hz : z ∈ Icc a₃ b₃) : |y - x * z| ≤ T := by
  have key : ∀ s : ℝ, (∀ x, x = a₁ ∨ x = b₁ → ∀ y, y = a₂ ∨ y = b₂ → ∀ z, z = a₃ ∨ z = b₃ → -T ≤ s * (y - x * z)) → -T ≤ s * (y - x * z) := fun s cs => by
    have := box_min (g := fun x y z => s * (y - x * z)) (K₁ := 0) (K₂ := 0) (K₃ := 0)
      (fun y _ z _ => by
        have e : (fun x => s * (y - x * z)) = fun t => s * y + (-(s * z)) * t := by funext t; ring
        rw [e]; exact lin_dips _ _ _ _)
      (fun x _ z _ => by
        have e : (fun y => s * (y - x * z)) = fun t => -(s * (x * z)) + s * t := by funext t; ring
        rw [e]; exact lin_dips _ _ _ _)
      (fun x _ y _ => by
        have e : (fun z => s * (y - x * z)) = fun t => s * y + (-(s * x)) * t := by funext t; ring
        rw [e]; exact lin_dips _ _ _ _) cs hx hy hz
    linarith
  have h1 := key 1 fun x ex y ey z ez => by have := (abs_le.mp (c x ex y ey z ez)).1; linarith
  have h2 := key (-1) fun x ex y ey z ez => by have := (abs_le.mp (c x ex y ey z ez)).2; linarith
  rw [abs_le]; constructor <;> linarith

/-- the correction with the numbers of the box: `K2b`, `K2c` for the second side, `K3b`, `K3c` for the third side -/
def kapL (wa wb wc h1 h2 h3 K2b K2c K3b K3c : ℝ) : ℝ :=
  (h1 ^ 2 * (|wa| * (33 / 10) + |wb| * (9 / 2) + |wc| * (9 / 2)) + h2 ^ 2 * (|wb| * K2b + |wc| * K2c) + h3 ^ 2 * (|wb| * K3b + |wc| * K3c)) / 2

/-- what the four numbers must satisfy: `X`: upper end of the changing side, `ty`, `tz`: bounds of `|y - x z|`, `|z - x y|` -/
structure KapOk (X ty tz K2b K2c K3b K3c : ℝ) : Prop where
  a : 12 * X * ty ≤ K2b
  b : 6 * (1 + X ^ 2) * ty ≤ K2c
  c : 6 * (1 + X ^ 2) * tz ≤ K3b
  d : 12 * X * tz ≤ K3c

/-- **the polynomial on a box, with the numbers of the box** -/
theorem Qw_le_loc {wa wb wc a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ B ty tz K2b K2c K3b K3c : ℝ} (r1 : 1 / 2 ≤ a₁ ∧ b₁ ≤ 7 / 8) (r2 : 1 / 2 ≤ a₂ ∧ b₂ ≤ 7 / 8) (r3 : 1 / 2 ≤ a₃ ∧ b₃ ≤ 7 / 8)
    (hh1 : b₁ - a₁ ≤ 2 * h₁) (hh2 : b₂ - a₂ ≤ 2 * h₂) (hh3 : b₃ - a₃ ≤ 2 * h₃) (k : KapOk b₁ ty tz K2b K2c K3b K3c)
    (cy : ∀ x, x = a₁ ∨ x = b₁ → ∀ y, y = a₂ ∨ y = b₂ → ∀ z, z = a₃ ∨ z = b₃ → |y - x * z| ≤ ty)
    (cz : ∀ x, x = a₁ ∨ x = b₁ → ∀ y, y = a₂ ∨ y = b₂ → ∀ z, z = a₃ ∨ z = b₃ → |z - x * y| ≤ tz)
    (c : ∀ x, x = a₁ ∨ x = b₁ → ∀ y, y = a₂ ∨ y = b₂ → ∀ z, z = a₃ ∨ z = b₃ → Qw wa wb wc x y z ≤ B)
    {x y z : ℝ} (hx : x ∈ Icc a₁ b₁) (hy : y ∈ Icc a₂ b₂) (hz : z ∈ Icc a₃ b₃) : Qw wa wb wc x y z ≤ B + kapL wa wb wc h₁ h₂ h₃ K2b K2c K3b K3c := by
  have e1 := hx.1.trans hx.2
  have e2 := hy.1.trans hy.2
  have m1 : ∀ x ∈ Icc a₁ b₁, Rng x := fun x h => ⟨r1.1.trans h.1, h.2.trans r1.2⟩
  have m2 : ∀ x ∈ Icc a₂ b₂, Rng x := fun x h => ⟨r2.1.trans h.1, h.2.trans r2.2⟩
  have m3 : ∀ x ∈ Icc a₃ b₃, Rng x := fun x h => ⟨r3.1.trans h.1, h.2.trans r3.2⟩
  have en1 : ∀ x, x = a₁ ∨ x = b₁ → x ∈ Icc a₁ b₁ := fun x h => by rcases h with rfl | rfl <;> simp [e1]
  have en2 : ∀ x, x = a₂ ∨ x = b₂ → x ∈ Icc a₂ b₂ := fun x h => by rcases h with rfl | rfl <;> simp [e2]
  have by' : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃, |y - x * z| ≤ ty := fun x hx y hy z hz => abs_ge_corner cy hx hy hz
  have bz' : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃, |z - x * y| ≤ tz := fun x hx y hy z hz => abs_ge_corner (fun x ex z ez y ey => cz x ex y ey z ez) hx hz hy
  have ty0 : 0 ≤ ty := (abs_nonneg _).trans (by' x hx y hy z hz)
  have tz0 : 0 ≤ tz := (abs_nonneg _).trans (bz' x hx y hy z hz)
  -- the two kinds of second derivatives
  have p1 (x t T : ℝ) (hx : x ∈ Icc a₁ b₁) (T0 : 0 ≤ T) (ht : |t| ≤ T) : |-12 * x * t| ≤ 12 * b₁ * T := by
    have x0 : 0 ≤ x := by linarith [(m1 x hx).1]
    rw [abs_mul, abs_mul, abs_of_nonneg x0, show |(-12:ℝ)| = 12 by norm_num]
    exact mul_le_mul (by linarith [hx.2]) ht (abs_nonneg _) (by linarith [hx.2])
  have p2 (x t T : ℝ) (hx : x ∈ Icc a₁ b₁) (T0 : 0 ≤ T) (ht : |t| ≤ T) : |6 * (1 + x ^ 2) * t| ≤ 6 * (1 + b₁ ^ 2) * T := by
    have x0 : 0 ≤ x := by linarith [(m1 x hx).1]
    have : x ^ 2 ≤ b₁ ^ 2 := pow_le_pow_left₀ x0 hx.2 2
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 6 * (1 + x ^ 2))]
    exact mul_le_mul (by linarith) ht (abs_nonneg _) (by positivity)
  have b10 : 0 ≤ b₁ := by linarith [(m1 x hx).1, hx.2]
  have k2b : 0 ≤ K2b := le_trans (by positivity) k.a
  have k2c : 0 ≤ K2c := le_trans (by positivity) k.b
  have k3b : 0 ≤ K3b := le_trans (by positivity) k.c
  have k3c : 0 ≤ K3c := le_trans (by positivity) k.d
  have := box_min (g := fun x y z => -Qw wa wb wc x y z) (m := -B)
    (fun y hy z hz => dips_Qx (K := |wa| * (33 / 10) + |wb| * (9 / 2) + |wc| * (9 / 2)) (by positivity) hh1
      fun t ht => neg_abs3 (Qaxx_abs (m1 t ht) (m2 y hy) (m3 z hz)) (Qbxx_abs (m1 t ht) (m2 y hy) (m3 z hz)) (Qbxx_abs (m1 t ht) (m3 z hz) (m2 y hy)))
    (fun x ex z hz => dips_Qy (K := |wb| * K2b + |wc| * K2c) (by positivity) hh2
      fun t ht => by
        have := neg_abs3 (wa := 0) (abs_zero.le : |(0:ℝ)| ≤ 0) ((p1 x (t - x * z) ty (en1 x ex) ty0 (by' x (en1 x ex) t ht z hz)).trans k.a)
          ((p2 x (t - x * z) ty (en1 x ex) ty0 (by' x (en1 x ex) t ht z hz)).trans k.b) (wb := wb) (wc := wc)
        unfold Qbyy Qbzz
        simpa using this)
    (fun x ex y ey => dips_Qz (K := |wb| * K3b + |wc| * K3c) (by positivity) hh3
      fun t ht => by
        have := neg_abs3 (wa := 0) (abs_zero.le : |(0:ℝ)| ≤ 0) ((p2 x (t - x * y) tz (en1 x ex) tz0 (bz' x (en1 x ex) y (en2 y ey) t ht)).trans k.c)
          ((p1 x (t - x * y) tz (en1 x ex) tz0 (bz' x (en1 x ex) y (en2 y ey) t ht)).trans k.d) (wb := wb) (wc := wc)
        unfold Qbyy Qbzz
        simpa using this)
    (fun x ex y ey z ez => neg_le_neg (c x ex y ey z ez)) hx hy hz
  unfold kapL
  linarith

/-- the numbers of one side of a triangle: `K2b`, `K2c`, `K3b`, `K3c` of `kapL` -/
structure K4 where
  k2b : ℝ
  k2c : ℝ
  k3b : ℝ
  k3c : ℝ

/-- **Everything at the corners, with the numbers of the box.** `t1`, `t2`, `t3`: bounds of `|p - q r|`, `|q - p r|`, `|r - p q|` at the corners; `k1`, `k2`, `k3`: the numbers for the three sides. -/
theorem FaceOk.of_corners_loc {w lo hi h : ℕ → ℝ} {f : Fc} {t : Cf} {d0 s1 s3 m1 m2 m3 B1 B2 B3 t1 t2 t3 : ℝ} {k1 k2 k3 : K4}
    (r1 : 1 / 2 ≤ lo f.e1 ∧ hi f.e1 ≤ 7 / 8) (r2 : 1 / 2 ≤ lo f.e2 ∧ hi f.e2 ≤ 7 / 8) (r3 : 1 / 2 ≤ lo f.e3 ∧ hi f.e3 ≤ 7 / 8)
    (h1 : hi f.e1 - lo f.e1 ≤ 2 * h f.e1) (h2 : hi f.e2 - lo f.e2 ≤ 2 * h f.e2) (h3 : hi f.e3 - lo f.e3 ≤ 2 * h f.e3)
    (d0p : 0 < d0) (sp : 0 ≤ s1) (hs : 1 ≤ s1 ^ 2 * d0) (hs3 : s1 ^ 3 ≤ s3)
    (m1p : 0 < m1) (m2p : 0 < m2) (m3p : 0 < m3) (hm1 : m1 ≤ 1 - hi f.e1 ^ 2) (hm2 : m2 ≤ 1 - hi f.e2 ^ 2) (hm3 : m3 ≤ 1 - hi f.e3 ^ 2)
    (kk1 : KapOk (hi f.e1) t3 t2 k1.k2b k1.k2c k1.k3b k1.k3c) (kk2 : KapOk (hi f.e2) t1 t3 k2.k2b k2.k2c k2.k3b k2.k3c) (kk3 : KapOk (hi f.e3) t2 t1 k3.k2b k3.k2c k3.k3b k3.k3c)
    (M1 : s3 * max 0 (B1 + kapL (w f.a) (w f.b) (w f.c) (h f.e1) (h f.e3) (h f.e2) k1.k2b k1.k2c k1.k3b k1.k3c) ≤ t.M1 * m1 ^ 2)
    (M2 : s3 * max 0 (B2 + kapL (w f.b) (w f.c) (w f.a) (h f.e2) (h f.e1) (h f.e3) k2.k2b k2.k2c k2.k3b k2.k3c) ≤ t.M2 * m2 ^ 2)
    (M3 : s3 * max 0 (B3 + kapL (w f.c) (w f.a) (w f.b) (h f.e3) (h f.e2) (h f.e1) k3.k2b k3.k2c k3.k3b k3.k3c) ≤ t.M3 * m3 ^ 2)
    (c : ∀ p, p = lo f.e1 ∨ p = hi f.e1 → ∀ q, q = lo f.e2 ∨ q = hi f.e2 → ∀ r, r = lo f.e3 ∨ r = hi f.e3 →
      (d0 ≤ D p r q ∧ |p - q * r| ≤ t1 ∧ |q - p * r| ≤ t2 ∧ |r - p * q| ≤ t3) ∧
        Qw (w f.a) (w f.b) (w f.c) p r q ≤ B1 ∧ Qw (w f.b) (w f.c) (w f.a) q p r ≤ B2 ∧ Qw (w f.c) (w f.a) (w f.b) r q p ≤ B3 ∧ t.m ≤ gF w f t p q r) :
    FaceOk w lo hi h f t := by
  have sq {a b x m : ℝ} (r : 1 / 2 ≤ a) (hb : m ≤ 1 - b ^ 2) (hx : x ∈ Icc a b) : m ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have dd : ∀ p ∈ Icc (lo f.e1) (hi f.e1), ∀ q ∈ Icc (lo f.e2) (hi f.e2), ∀ r ∈ Icc (lo f.e3) (hi f.e3), d0 ≤ D p r q := fun p hp q hq r hr =>
    D_ge (fun p hp r hr q hq => (c p hp q hq r hr).1.1) hp hr hq
  have good : ∀ p ∈ Icc (lo f.e1) (hi f.e1), ∀ q ∈ Icc (lo f.e2) (hi f.e2), ∀ r ∈ Icc (lo f.e3) (hi f.e3), Good p r q := fun p hp q hq r hr =>
    ⟨d0p.trans_le (dd p hp q hq r hr), m1p.trans_le (sq r1.1 hm1 hp), m3p.trans_le (sq r3.1 hm3 hr), m2p.trans_le (sq r2.1 hm2 hq)⟩
  have s0 : 0 ≤ s3 := (pow_nonneg sp 3).trans hs3
  have nn {B M m : ℝ} (mp : 0 < m) (h : s3 * max 0 B ≤ M * m ^ 2) : 0 ≤ M :=
    nonneg_of_mul_nonneg_left ((mul_nonneg s0 (le_max_left _ _)).trans h) (by positivity)
  refine ⟨good, fun p hp q hq r hr => ?_, fun p hp q hq r hr => ?_, fun p hp q hq r hr => ?_, nn m1p M1, nn m2p M2, nn m3p M3, h1, h2, h3,
    fun p hp q hq r hr => (c p hp q hq r hr).2.2.2.2⟩
  · have g := good p hp q hq r hr
    refine T2_le_poly g (S3_le d0p (dd p hp q hq r hr) sp hs hs3) m1p (sq r1.1 hm1 hp) (le_max_left _ _) (le_trans ?_ (le_max_right _ _)) M1
    exact Qw_le_loc r1 r3 r2 h1 h3 h2 kk1 (fun p hp r hr q hq => (c p hp q hq r hr).1.2.2.2) (fun p hp r hr q hq => (c p hp q hq r hr).1.2.2.1)
      (fun p hp r hr q hq => (c p hp q hq r hr).2.1) hp hr hq
  · have g := (good p hp q hq r hr).rot.rot
    have e : D q p r = D p r q := by unfold D; ring
    refine T2_le_poly g (S3_le d0p (by rw [e]; exact dd p hp q hq r hr) sp hs hs3) m2p (sq r2.1 hm2 hq) (le_max_left _ _) (le_trans ?_ (le_max_right _ _)) M2
    exact Qw_le_loc r2 r1 r3 h2 h1 h3 kk2 (fun q hq p hp r hr => (c p hp q hq r hr).1.2.1) (fun q hq p hp r hr => by rw [mul_comm]; exact (c p hp q hq r hr).1.2.2.2)
      (fun q hq p hp r hr => (c p hp q hq r hr).2.2.1) hq hp hr
  · have g := (good p hp q hq r hr).rot
    have e : D r q p = D p r q := by unfold D; ring
    refine T2_le_poly g (S3_le d0p (by rw [e]; exact dd p hp q hq r hr) sp hs hs3) m3p (sq r3.1 hm3 hr) (le_max_left _ _) (le_trans ?_ (le_max_right _ _)) M3
    exact Qw_le_loc r3 r2 r1 h3 h2 h1 kk3 (fun r hr q hq p hp => by rw [mul_comm]; exact (c p hp q hq r hr).1.2.2.1) (fun r hr q hq p hp => by rw [mul_comm]; exact (c p hp q hq r hr).1.2.1)
      (fun r hr q hq p hp => (c p hp q hq r hr).2.2.2.1) hr hq hp

end Lines.TriS
#print axioms Lines.TriS.FaceOk.of_corners_loc
