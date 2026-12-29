import Tammes.LocFastD

/-! # Contraction steps with natural numbers only: soundness -/

noncomputable section
namespace Tammes.Loc.K.Ps
open Real

variable {l : List ℕ} {p q r : ℕ → ℕ} {h : ℕ}

/-- cutting off 36 bits in every lane -/
theorem pk_trunc {f : ℕ → ℕ} : ∀ {l : List ℕ}, (∀ W ∈ l, f W < B) →
    Nat.land (Nat.shiftRight (pk l f) 36) (21267647932558653966460912964485513215 * ones l) = pk l fun W => f W / 68719476736
  | [], _ => by rw [pk_nil, pk_nil]; show (0 >>> 36) &&& _ = 0; rw [Nat.zero_shiftRight, Nat.zero_and]
  | a :: l, hf => by
    have ih := pk_trunc fun W hW => hf W (List.mem_cons_of_mem _ hW)
    have sh (x : ℕ) : Nat.shiftRight x 36 = x / 68719476736 := by show x >>> 36 = _; rw [Nat.shiftRight_eq_div_pow]
    rw [sh] at ih ⊢
    have ha := hf a List.mem_cons_self
    have o : ones (a :: l) = 1 + B * ones l := rfl
    rw [pk_cons, pk_cons, o, ← ih]
    generalize pk l f = s
    have e1 : (f a + B * s) / 68719476736 = (f a / 68719476736 + 21267647932558653966460912964485513216 * (s % 68719476736)) + B * (s / 68719476736) := by
      unfold B at *; omega
    have e2 : 21267647932558653966460912964485513215 * (1 + B * ones l) = 21267647932558653966460912964485513215 + B * (21267647932558653966460912964485513215 * ones l) := by ring
    rw [e1, e2, land_two _ _ _ _ (by unfold B at *; omega) (by unfold B; norm_num)]
    congr 1
    have lt : f a / 68719476736 < 2 ^ 124 := by unfold B at ha; omega
    show (f a / 68719476736 + 2 ^ 124 * (s % 68719476736)) &&& (2 ^ 124 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

/-- `A y` between the values at both ends; `o`: what was added to `A` -/
theorem end_arith {a o A y1 y2 m M : ℝ} {y : ℝ} (hA : A = a + o) (h1 : y1 ≤ y) (h2 : y ≤ y2) (m1 : m ≤ y1 * A + o * (y2 - y1)) (m2 : m ≤ y2 * A)
    (M1 : y1 * A + o * (y2 - y1) ≤ M) (M2 : y2 * A ≤ M) : m ≤ a * y + o * y2 ∧ a * y + o * y2 ≤ M := by
  subst hA
  have e1 : y1 * (a + o) + o * (y2 - y1) = a * y1 + o * y2 := by ring
  have e2 : y2 * (a + o) = a * y2 + o * y2 := by ring
  rw [e1] at m1 M1; rw [e2] at m2 M2
  rcases le_total 0 a with h | h
  · have := mul_le_mul_of_nonneg_left h1 h; have := mul_le_mul_of_nonneg_left h2 h; constructor <;> linarith
  · have := mul_le_mul_of_nonpos_left h1 h; have := mul_le_mul_of_nonpos_left h2 h; constructor <;> linarith

/-- the linear function at the control point `p, q`, units `2^-68` -/
def tv (wb wc p q y z : ℝ) : ℝ := (2 * u * (wb * y + wc * z) - (p + q) * (wc * y + wb * z)) * 147573952589676412928 / (u ^ 2 - p * q)

theorem tv_ctl {wb wc p q y z k : ℝ} (d : 0 < u ^ 2 - p * q) (h : k * 68719476736 ≤ tv wb wc p q y z) : 0 ≤ ctl wb wc k p q y z := by
  unfold tv at h
  rw [le_div_iff₀ d] at h
  unfold ctl
  rw [u_val] at *
  nlinarith

theorem tv_neg (wb wc p q y z : ℝ) : tv (-wb) (-wc) p q y z = -tv wb wc p q y z := by unfold tv; ring

theorem mn2_eq (H X Y : ℕ) (k : ℕ → ℕ → Bool) : mn2 H X Y k = mm H X Y k := by unfold mn2 mm; simp only [fc_eq]

structure Gr (l : List ℕ) (q r : ℕ → ℕ) (h a b y1 y2 z1 z2 : ℕ) (f g : ℕ → ℕ) : Prop where
  lo : ∀ W ∈ l, 79228162514264337593543950336 ≤ f W ∧ 79228162514264337593543950336 ≤ g W
  hi : ∀ W ∈ l, f W < 950737950171172051122527404032 ∧ g W < 950737950171172051122527404032
  in' : ∀ W ∈ l, ∀ y z : ℝ, Nx y1 y2 y → Nx z1 z2 z →
    (f W : ℝ) - 316912650057057350374175801344 - h * 17179869184 ≤ tv ((q W : ℝ) - h) ((r W : ℝ) - h) a b y z ∧
      tv ((q W : ℝ) - h) ((r W : ℝ) - h) a b y z ≤ (g W : ℝ) - 316912650057057350374175801344 + h * 17179869184

/-- rounding of the two coefficients -/
theorem rnd {wb wc ka si s1 s2 y z t : ℝ} (hb : |wb| ≤ t) (hc : |wc| ≤ t) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (k1 : ka ≤ s1) (k2 : s1 ≤ ka + 1) (k3 : si ≤ s2) (k4 : s2 ≤ si + 1) :
    |(ka * wb - si * wc) * y + (ka * wc - si * wb) * z - ((s1 * wb - s2 * wc) * y + (s1 * wc - s2 * wb) * z)| ≤ 2 * t * (y + z) := by
  have a1 : |ka - s1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have a2 : |si - s2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have t0 : 0 ≤ t := (abs_nonneg _).trans hb
  have m (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ t) : |a * b| ≤ t := by
    rw [abs_mul]; calc _ ≤ 1 * t := mul_le_mul ha hb (abs_nonneg _) zero_le_one
      _ = t := one_mul t
  have b1 := abs_le.mp (m _ _ a1 hb)
  have b2 := abs_le.mp (m _ _ a1 hc)
  have b3 := abs_le.mp (m _ _ a2 hb)
  have b4 := abs_le.mp (m _ _ a2 hc)
  have e : (ka * wb - si * wc) * y + (ka * wc - si * wb) * z - ((s1 * wb - s2 * wc) * y + (s1 * wc - s2 * wb) * z)
      = ((ka - s1) * wb - (si - s2) * wc) * y + ((ka - s1) * wc - (si - s2) * wb) * z := by ring
  rw [e, abs_le]
  constructor
  · nlinarith [mul_nonneg y0 (show 0 ≤ (ka - s1) * wb - (si - s2) * wc + 2 * t by linarith [b1.1, b4.2]), mul_nonneg z0 (show 0 ≤ (ka - s1) * wc - (si - s2) * wb + 2 * t by linarith [b2.1, b3.2])]
  · nlinarith [mul_nonneg y0 (show 0 ≤ 2 * t - ((ka - s1) * wb - (si - s2) * wc) by linarith [b1.2, b4.1]), mul_nonneg z0 (show 0 ≤ 2 * t - ((ka - s1) * wc - (si - s2) * wb) by linarith [b2.2, b3.1])]

theorem gF_sound (hh : h ≤ 16777216) (hq : ∀ W ∈ l, q W < 2 * h) (hr : ∀ W ∈ l, r W < 2 * h) {a b y1 y2 z1 z2 : ℕ} (ha : a < 4294967296) (hb : b < 4294967296)
    (hy : y2 < 4294967296) (hz : z2 < 4294967296) (hy' : y1 ≤ y2) (hz' : z1 ≤ z2) {k : ℕ → ℕ → Bool}
    (g : gF (HB * ones l) (ones l) h (2 * h) (pk l q) (pk l r) a b y1 y2 z1 z2 (Nat.sub y2 y1) (Nat.sub z2 z1) (Nat.add y2 z2) k = true) :
    ∃ f g : ℕ → ℕ, Gr l q r h a b y1 y2 z1 z2 f g ∧ k (pk l f) (pk l g) = true := by
  unfold gF at g
  simp only [mn2_eq] at g
  simp only [fc_eq, nd_iff, nadd, nmul, nsub] at g
  obtain ⟨g0, g⟩ := g
  have g0 := Nat.le_of_ble_eq_true g0
  have ab : a * b < 18446744073709551616 := by
    calc a * b ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
      _ < _ := by norm_num
  obtain ⟨den, hden⟩ : ∃ den, den = 18446744073709551616 - a * b := ⟨_, rfl⟩
  rw [← hden] at g g0
  have d0 : 0 < den := by omega
  have ek : Nat.div 1267650600228229401496703205376 den = 1267650600228229401496703205376 / den := rfl
  have es : Nat.div ((a + b) * 147573952589676412928) den = (a + b) * 147573952589676412928 / den := rfl
  rw [ek] at g g0; rw [es] at g
  have sk : (a + b) * 147573952589676412928 / den ≤ 1267650600228229401496703205376 / den := Nat.div_le_div_right (by omega)
  have k1 := Nat.div_mul_le_self 1267650600228229401496703205376 den
  have k2 := Nat.lt_div_mul_add (a := 1267650600228229401496703205376) d0
  have k3 := Nat.div_mul_le_self ((a + b) * 147573952589676412928) den
  have k4 := Nat.lt_div_mul_add (a := (a + b) * 147573952589676412928) d0
  generalize 1267650600228229401496703205376 / den = ka at *
  generalize (a + b) * 147573952589676412928 / den = si at *
  have e1 (q r : ℕ → ℕ) (hr : ∀ W ∈ l, r W < 2 * h) : ka * pk l q + 2 * h * ka * ones l - si * pk l r = pk l fun W => ka * q W + 2 * h * ka - si * r W := by
    rw [pk_mul, pk_one, pk_add, pk_mul]
    exact pk_sub fun W hW => by
      have : si * r W ≤ ka * (2 * h) := Nat.mul_le_mul sk (hr W hW).le
      have : 2 * h * ka = ka * (2 * h) := by ring
      omega
  rw [e1 q r hr, e1 r q hq] at g
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ, A = fun W => ka * q W + 2 * h * ka - si * r W := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ → ℕ, C = fun W => ka * r W + 2 * h * ka - si * q W := ⟨_, rfl⟩
  rw [← hA, ← hC] at g
  obtain ⟨o, ho⟩ : ∃ o, o = h * (3 * ka - si) := ⟨_, rfl⟩
  rw [← ho] at g
  have kh : h * ka ≤ 16777216 * 549755813888 := Nat.mul_le_mul hh g0
  have oh : o ≤ 3 * (h * ka) := by rw [ho]; calc h * (3 * ka - si) ≤ h * (3 * ka) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = 3 * (h * ka) := by ring
  have up (q r : ℕ → ℕ) (hq : ∀ W ∈ l, q W < 2 * h) (W) (hW : W ∈ l) : ka * q W + 2 * h * ka - si * r W ≤ 4 * (h * ka) := by
    have : ka * q W ≤ ka * (2 * h) := Nat.mul_le_mul_left _ (hq W hW).le
    have e1 : ka * (2 * h) = 2 * (h * ka) := by ring
    have e2 : 2 * h * ka = 2 * (h * ka) := by ring
    omega
  have uA (W) (hW : W ∈ l) : A W ≤ 36893488147419103232 := by rw [hA]; exact (up q r hq W hW).trans (by omega)
  have uC (W) (hW : W ∈ l) : C W ≤ 36893488147419103232 := by rw [hC]; exact (up r q hr W hW).trans (by omega)
  have f1 (y1 y2 : ℕ) (A : ℕ → ℕ) : y1 * pk l A + o * (y2 - y1) * ones l = pk l fun W => y1 * A W + o * (y2 - y1) := by rw [pk_mul, pk_one, pk_add]
  have big : 316912650057057350374175801344 < HB := by unfold HB; norm_num
  have b1 (y1 y2 : ℕ) (h1 : y1 ≤ y2) (h2 : y2 < 4294967296) (A : ℕ → ℕ) (uA : ∀ W ∈ l, A W ≤ 36893488147419103232) (W) (hW : W ∈ l) : y1 * A W + o * (y2 - y1) < 316912650057057350374175801344 := by
    have e1 : y1 * A W ≤ y1 * 36893488147419103232 := Nat.mul_le_mul_left _ (uA W hW)
    have e2 : o * (y2 - y1) ≤ 27670116110564327424 * (y2 - y1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have b2 (y2 : ℕ) (h2 : y2 < 4294967296) (A : ℕ → ℕ) (uA : ∀ W ∈ l, A W ≤ 36893488147419103232) (W) (hW : W ∈ l) : y2 * A W < 316912650057057350374175801344 := by
    have e1 : y2 * A W ≤ y2 * 36893488147419103232 := Nat.mul_le_mul_left _ (uA W hW)
    omega
  rw [f1, f1, pk_mul, pk_mul, mm_eq (fun W hW => (b1 y1 y2 hy' hy A uA W hW).trans big) (fun W hW => (b2 y2 hy A uA W hW).trans big),
    mm_eq (fun W hW => (b1 z1 z2 hz' hz C uC W hW).trans big) (fun W hW => (b2 z2 hz C uC W hW).trans big)] at g
  rw [pk_add, pk_add, pk_one, pk_add, pk_add] at g
  have os : o * (y2 + z2) ≤ 237684487542793012780631851008 := by
    calc o * (y2 + z2) ≤ 27670116110564327424 * 8589934592 := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by norm_num
  refine ⟨_, _, ⟨fun W hW => ?_, fun W hW => ?_, fun W hW y z hy1 hz1 => ?_⟩, g⟩
  · constructor <;> omega
  · have := b1 y1 y2 hy' hy A uA W hW
    have := b2 y2 hy A uA W hW
    have := b1 z1 z2 hz' hz C uC W hW
    have := b2 z2 hz C uC W hW
    constructor <;> omega
  · have wA (q r : ℕ → ℕ) (hr : ∀ W ∈ l, r W < 2 * h) : ((ka * q W + 2 * h * ka - si * r W : ℕ) : ℝ) = (ka * ((q W : ℝ) - h) - si * ((r W : ℝ) - h)) + o := by
      have : si * r W ≤ ka * (2 * h) := Nat.mul_le_mul sk (hr W hW).le
      have e : 2 * h * ka = ka * (2 * h) := by ring
      rw [Nat.cast_sub (by omega), ho]
      push_cast [Nat.cast_sub (show si ≤ 3 * ka by omega)]
      ring
    have hAW : (A W : ℝ) = (ka * ((q W : ℝ) - h) - si * ((r W : ℝ) - h)) + o := by rw [hA]; exact wA q r hr
    have hCW : (C W : ℝ) = (ka * ((r W : ℝ) - h) - si * ((q W : ℝ) - h)) + o := by rw [hC]; exact wA r q hq
    have cs (x1 x2 : ℕ) (h : x1 ≤ x2) (F : ℕ) : ((x1 * F + o * (x2 - x1) : ℕ) : ℝ) = x1 * F + o * ((x2 : ℝ) - x1) := by push_cast [Nat.cast_sub h]; ring
    have i1 := end_arith (m := ((min (y1 * A W + o * (y2 - y1)) (y2 * A W) : ℕ) : ℝ)) (M := ((max (y1 * A W + o * (y2 - y1)) (y2 * A W) : ℕ) : ℝ)) hAW hy1.1 hy1.2
      (by rw [← cs _ _ hy']; exact_mod_cast min_le_left _ _) (by rw [← Nat.cast_mul]; exact_mod_cast min_le_right _ _)
      (by rw [← cs _ _ hy']; exact_mod_cast le_max_left _ _) (by rw [← Nat.cast_mul]; exact_mod_cast le_max_right _ _)
    have i2 := end_arith (m := ((min (z1 * C W + o * (z2 - z1)) (z2 * C W) : ℕ) : ℝ)) (M := ((max (z1 * C W + o * (z2 - z1)) (z2 * C W) : ℕ) : ℝ)) hCW hz1.1 hz1.2
      (by rw [← cs _ _ hz']; exact_mod_cast min_le_left _ _) (by rw [← Nat.cast_mul]; exact_mod_cast min_le_right _ _)
      (by rw [← cs _ _ hz']; exact_mod_cast le_max_left _ _) (by rw [← Nat.cast_mul]; exact_mod_cast le_max_right _ _)
    have y0 : 0 ≤ y := (Nat.cast_nonneg _).trans hy1.1
    have z0 : 0 ≤ z := (Nat.cast_nonneg _).trans hz1.1
    have q0 := hq W hW
    have r0 := hr W hW
    have aq : |(q W : ℝ) - h| ≤ h := by
      have : (q W : ℝ) < 2 * h := by exact_mod_cast q0
      exact abs_le.mpr ⟨by linarith [(Nat.cast_nonneg (q W) : (0:ℝ) ≤ q W)], by linarith⟩
    have ar : |(r W : ℝ) - h| ≤ h := by
      have : (r W : ℝ) < 2 * h := by exact_mod_cast r0
      exact abs_le.mpr ⟨by linarith [(Nat.cast_nonneg (r W) : (0:ℝ) ≤ r W)], by linarith⟩
    have dd : (den : ℝ) = u ^ 2 - a * b := by rw [hden, Nat.cast_sub ab.le, u_val]; push_cast; ring
    have dp : (0:ℝ) < u ^ 2 - a * b := by rw [← dd]; exact_mod_cast d0
    have c1 : (ka : ℝ) ≤ 1267650600228229401496703205376 / (u ^ 2 - a * b) := by rw [le_div_iff₀ dp, ← dd]; exact_mod_cast k1
    have c2 : 1267650600228229401496703205376 / (u ^ 2 - a * b) ≤ (ka : ℝ) + 1 := by
      rw [div_le_iff₀ dp, ← dd, add_mul, one_mul]; exact_mod_cast k2.le
    have c3 : (si : ℝ) ≤ (a + b) * 147573952589676412928 / (u ^ 2 - a * b) := by rw [le_div_iff₀ dp, ← dd]; exact_mod_cast k3
    have c4 : (a + b) * 147573952589676412928 / (u ^ 2 - a * b) ≤ (si : ℝ) + 1 := by
      have : ((a : ℝ) + b) * 147573952589676412928 ≤ si * den + den := by exact_mod_cast k4.le
      rw [div_le_iff₀ dp, ← dd]; linarith [add_one_mul (si : ℝ) den]
    have R := abs_le.mp (rnd aq ar y0 z0 c1 c2 c3 c4)
    have eT : tv ((q W : ℝ) - h) ((r W : ℝ) - h) a b y z = (1267650600228229401496703205376 / (u ^ 2 - a * b) * ((q W : ℝ) - h) - (a + b) * 147573952589676412928 / (u ^ 2 - a * b) * ((r W : ℝ) - h)) * y
        + (1267650600228229401496703205376 / (u ^ 2 - a * b) * ((r W : ℝ) - h) - (a + b) * 147573952589676412928 / (u ^ 2 - a * b) * ((q W : ℝ) - h)) * z := by
      unfold tv
      field_simp
      rw [u_val]; ring
    rw [← eT] at R
    have yz : 2 * (h : ℝ) * (y + z) ≤ h * 17179869184 := by
      have : y + z ≤ 8589934592 := by
        have : (y2 : ℝ) < 4294967296 := by exact_mod_cast hy
        have : (z2 : ℝ) < 4294967296 := by exact_mod_cast hz
        linarith [hy1.2, hz1.2]
      nlinarith [(Nat.cast_nonneg h : (0:ℝ) ≤ h)]
    have ce : ((316912650057057350374175801344 - o * (y2 + z2) : ℕ) : ℝ) = 316912650057057350374175801344 - o * (y2 + z2) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    generalize min (y1 * A W + o * (y2 - y1)) (y2 * A W) = n1 at *
    generalize max (y1 * A W + o * (y2 - y1)) (y2 * A W) = n2 at *
    generalize min (z1 * C W + o * (z2 - z1)) (z2 * C W) = n3 at *
    generalize max (z1 * C W + o * (z2 - z1)) (z2 * C W) = n4 at *
    constructor
    · rw [Nat.cast_add, Nat.cast_add, ce]; linarith [R.2, i1.1, i2.1]
    · rw [Nat.cast_add, Nat.cast_add, ce]; linarith [R.1, i1.2, i2.2]

theorem cellF_sound (hh : h ≤ 16777216) (hp : ∀ W ∈ l, p W < 2 * h) (hq : ∀ W ∈ l, q W < 2 * h) (hr : ∀ W ∈ l, r W < 2 * h) {x1 x2 y1 y2 z1 z2 s t : ℕ} (hx' : x1 ≤ x2) (hy' : y1 ≤ y2)
    (hz' : z1 ≤ z2) {k : ℕ → ℕ → ℕ → Bool}
    (g : cellF (HB * ones l) (ones l) (21267647932558653966460912964485513215 * ones l) h (2 * h) (h * 295147905162172956672 * ones l) ((h * 295147905196532695040 + 68719476735) * ones l)
      (pk l q) (pk l r) (295147905179352825856 * pk l p) x1 x2 y1 y2 z1 z2 s t k = true) :
    ∃ (f g : ℕ → ℕ) (t' : ℕ), k (pk l f) (pk l g) t' = true ∧ ∀ W ∈ l, f W < 2535301200456458802993406410752 ∧ g W < 2535301200456458802993406410752 ∧
      ∀ a b c : ℝ, Nx x1 x2 (a * u) → Nx y1 y2 (b * u) → Nx z1 z2 (c * u) →
        (f W : ℝ) - 1267650600228229401496703205376 ≤ F ((p W : ℝ) - h) ((q W : ℝ) - h) ((r W : ℝ) - h) a b c * u ^ 2 ∧
        F ((p W : ℝ) - h) ((q W : ℝ) - h) ((r W : ℝ) - h) a b c * u ^ 2 ≤ (g W : ℝ) - 1267650600228229401496703205376 := by
  unfold cellF at g
  simp only [mn2_eq] at g
  obtain ⟨sl, sh, t', g, l1, l2, ⟨hx, hy, hz⟩, hD⟩ := dF_sound g
  rw [fc_eq, fc_eq, fc_eq] at g
  have hx1 : x1 < 4294967296 := by omega
  obtain ⟨f1, g1, b1, g⟩ := gF_sound hh hq hr hx1 hx1 hy hz hy' hz' g
  obtain ⟨f2, g2, b2, g⟩ := gF_sound hh hq hr hx1 hx hy hz hy' hz' g
  obtain ⟨f3, g3, b3, g⟩ := gF_sound hh hq hr hx hx hy hz hy' hz' g
  have big1 : 950737950171172051122527404032 < HB := by unfold HB; norm_num
  have big2 : 2535301200456458802993406410752 < HB := by unfold HB; norm_num
  have big3 : 2535301200456458802993406410752 < B := by unfold B; norm_num
  rw [mm_eq (fun W hW => (b1.hi W hW).1.trans big1) fun W hW => (b2.hi W hW).1.trans big1,
    mm_eq (fun W hW => (min_le_left _ _).trans_lt ((b1.hi W hW).1.trans big1)) fun W hW => (b3.hi W hW).1.trans big1,
    mm_eq (fun W hW => (b1.hi W hW).2.trans big1) fun W hW => (b2.hi W hW).2.trans big1,
    mm_eq (fun W hW => max_lt ((b1.hi W hW).2.trans big1) ((b2.hi W hW).2.trans big1)) fun W hW => (b3.hi W hW).2.trans big1] at g
  simp only [fc_eq, nadd, nmul, nsub] at g
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℕ, M = fun W => min (min (f1 W) (f2 W)) (f3 W) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℕ, X = fun W => max (max (g1 W) (g2 W)) (g3 W) := ⟨_, rfl⟩
  rw [← hM, ← hX] at g
  have M1 (W) (hW : W ∈ l) : 79228162514264337593543950336 ≤ M W ∧ M W < 950737950171172051122527404032 ∧ M W ≤ f1 W ∧ M W ≤ f2 W ∧ M W ≤ f3 W := by
    have := (b1.lo W hW).1; have := (b2.lo W hW).1; have := (b3.lo W hW).1; have := (b1.hi W hW).1; rw [hM]; dsimp only; omega
  have X1 (W) (hW : W ∈ l) : 79228162514264337593543950336 ≤ X W ∧ X W < 950737950171172051122527404032 ∧ g1 W ≤ X W ∧ g2 W ≤ X W ∧ g3 W ≤ X W := by
    have := (b1.lo W hW).2; have := (b1.hi W hW).2; have := (b2.hi W hW).2; have := (b3.hi W hW).2; rw [hX]; dsimp only; omega
  have W1 (W) (hW : W ∈ l) : 295147905179352825856 * p W ≤ 9903520314283042199192993792 := by
    have := hp W hW; omega
  have e1 : pk l M + h * 295147905162172956672 * ones l - 295147905179352825856 * pk l p = pk l fun W => M W + h * 295147905162172956672 - 295147905179352825856 * p W := by
    rw [pk_one, pk_add, pk_mul]; exact pk_sub fun W hW => by have := W1 W hW; have := (M1 W hW).1; omega
  have e2 : pk l X + (h * 295147905196532695040 + 68719476735) * ones l - 295147905179352825856 * pk l p
      = pk l fun W => X W + (h * 295147905196532695040 + 68719476735) - 295147905179352825856 * p W := by
    rw [pk_one, pk_add, pk_mul]; exact pk_sub fun W hW =>
      (W1 W hW).trans ((by norm_num : 9903520314283042199192993792 ≤ 79228162514264337593543950336).trans ((X1 W hW).1.trans (Nat.le_add_right _ _)))
  rw [e1, e2, pk_trunc fun W hW => by have := M1 W hW; have := W1 W hW; omega, pk_trunc fun W hW => by have := X1 W hW; have := W1 W hW; omega] at g
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ, P = fun W => (M W + h * 295147905162172956672 - 295147905179352825856 * p W) / 68719476736 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ, Q = fun W => (X W + (h * 295147905196532695040 + 68719476735) - 295147905179352825856 * p W) / 68719476736 := ⟨_, rfl⟩
  rw [← hP, ← hQ] at g
  have P1 (W) (hW : W ∈ l) : P W < 18446744073709551616 := by have := M1 W hW; have := W1 W hW; rw [hP]; dsimp only; omega
  have Q1 (W) (hW : W ∈ l) : Q W < 18446744073709551616 := by have := X1 W hW; have := W1 W hW; rw [hQ]; dsimp only; omega
  have ee (s : ℕ) (R : ℕ → ℕ) : s * pk l R + (1267650600228229401496703205376 - 4611686018427387904 * s) * ones l
      = pk l fun W => s * R W + (1267650600228229401496703205376 - 4611686018427387904 * s) := by rw [pk_mul, pk_one, pk_add]
  have lt (s : ℕ) (hs : s ≤ 68719476736) (R : ℕ) (hR : R < 18446744073709551616) :
      s * R + (1267650600228229401496703205376 - 4611686018427387904 * s) < 2535301200456458802993406410752 := by
    have : s * R ≤ 68719476736 * 18446744073709551615 := Nat.mul_le_mul hs (by omega)
    omega
  have val (s : ℕ) (hs : s ≤ 68719476736) (R : ℕ) : ((s * R + (1267650600228229401496703205376 - 4611686018427387904 * s) : ℕ) : ℝ) - 1267650600228229401496703205376
      = ((R : ℝ) - 4611686018427387904) * s := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  rw [ee, ee, ee, ee, mm_eq (fun W hW => (lt sl l1 _ (P1 W hW)).trans big2) fun W hW => (lt sh l2 _ (P1 W hW)).trans big2,
    mm_eq (fun W hW => (lt sl l1 _ (Q1 W hW)).trans big2) fun W hW => (lt sh l2 _ (Q1 W hW)).trans big2] at g
  refine ⟨_, _, _, g, fun W hW => ⟨(min_le_left _ _).trans_lt (lt sl l1 _ (P1 W hW)), max_lt (lt sl l1 _ (Q1 W hW)) (lt sh l2 _ (Q1 W hW)), fun a b c ha hb hc => ?_⟩⟩
  obtain ⟨D0, s1, s2⟩ := hD a b c ha hb hc
  have u0 := u_pos
  obtain ⟨-, a1⟩ := box_lt ha hx
  obtain ⟨m1, -⟩ := box_lt ha hx
  have a2 : 0 < 1 - a ^ 2 := by nlinarith
  have dpos (p q : ℕ) (hp : p < 4294967296) (hq : q < 4294967296) : (0:ℝ) < u ^ 2 - p * q := by
    have h1 : (p : ℝ) < u := by rw [u_val]; exact_mod_cast hp
    have h2 : (q : ℝ) < u := by rw [u_val]; exact_mod_cast hq
    nlinarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p), (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  have hsl : (0:ℝ) ≤ sl := Nat.cast_nonneg _
  obtain ⟨wa, hwa⟩ : ∃ wa : ℝ, wa = (p W : ℝ) - h := ⟨_, rfl⟩
  obtain ⟨wb, hwb⟩ : ∃ wb : ℝ, wb = (q W : ℝ) - h := ⟨_, rfl⟩
  obtain ⟨wc, hwc⟩ : ∃ wc : ℝ, wc = (r W : ℝ) - h := ⟨_, rfl⟩
  have B1 := b1.in' W hW
  have B2 := b2.in' W hW
  have B3 := b3.in' W hW
  rw [← hwb, ← hwc] at B1 B2 B3
  rw [← hwa, ← hwb, ← hwc]
  have m := M1 W hW
  have x := X1 W hW
  have w1 := W1 W hW
  have PW : ((P W : ℝ) - 4611686018427387904 + 4294967296 * wa) * 68719476736 ≤ (M W : ℝ) - 316912650057057350374175801344 - h * 17179869184 := by
    have : P W * 68719476736 + 295147905179352825856 * p W ≤ M W + h * 295147905162172956672 := by rw [hP]; dsimp only; omega
    have : (P W * 68719476736 + 295147905179352825856 * p W : ℝ) ≤ M W + h * 295147905162172956672 := by exact_mod_cast this
    rw [hwa]; linarith
  have QW : (X W : ℝ) - 316912650057057350374175801344 + h * 17179869184 ≤ ((Q W : ℝ) - 4611686018427387904 + 4294967296 * wa) * 68719476736 := by
    have : X W + h * 295147905196532695040 ≤ Q W * 68719476736 + 295147905179352825856 * p W := by rw [hQ]; dsimp only; omega
    have : (X W + h * 295147905196532695040 : ℝ) ≤ Q W * 68719476736 + 295147905179352825856 * p W := by exact_mod_cast this
    rw [hwa]; linarith
  have y1l : Nx y1 y2 y1 := ⟨le_rfl, by exact_mod_cast hy'⟩
  have y2l : Nx y1 y2 y2 := ⟨by exact_mod_cast hy', le_rfl⟩
  have z1l : Nx z1 z2 z1 := ⟨le_rfl, by exact_mod_cast hz'⟩
  have z2l : Nx z1 z2 z2 := ⟨by exact_mod_cast hz', le_rfl⟩
  have m3 : (M W : ℝ) ≤ f1 W ∧ (M W : ℝ) ≤ f2 W ∧ (M W : ℝ) ≤ f3 W := ⟨by exact_mod_cast m.2.2.1, by exact_mod_cast m.2.2.2.1, by exact_mod_cast m.2.2.2.2⟩
  have x3 : (g1 W : ℝ) ≤ X W ∧ (g2 W : ℝ) ≤ X W ∧ (g3 W : ℝ) ≤ X W := ⟨by exact_mod_cast x.2.2.1, by exact_mod_cast x.2.2.2.1, by exact_mod_cast x.2.2.2.2⟩
  have low (p' q' : ℝ) (h : (p' = x1 ∧ q' = x1) ∨ (p' = x1 ∧ q' = x2) ∨ (p' = x2 ∧ q' = x2)) (y z : ℝ) (hy : Nx y1 y2 y) (hz : Nx z1 z2 z) :
      0 ≤ ctl wb wc ((P W : ℝ) - 4611686018427387904 + 4294967296 * wa) p' q' y z ∧ 0 ≤ ctl (-wb) (-wc) (-((Q W : ℝ) - 4611686018427387904 + 4294967296 * wa)) p' q' y z := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨i1, i2⟩ := B1 y z hy hz
      exact ⟨tv_ctl (dpos _ _ hx1 hx1) (by linarith [m3.1]), tv_ctl (dpos _ _ hx1 hx1) (by rw [tv_neg]; linarith [x3.1])⟩
    · obtain ⟨i1, i2⟩ := B2 y z hy hz
      exact ⟨tv_ctl (dpos _ _ hx1 hx) (by linarith [m3.2.1]), tv_ctl (dpos _ _ hx1 hx) (by rw [tv_neg]; linarith [x3.2.1])⟩
    · obtain ⟨i1, i2⟩ := B3 y z hy hz
      exact ⟨tv_ctl (dpos _ _ hx hx) (by linarith [m3.2.2]), tv_ctl (dpos _ _ hx hx) (by rw [tv_neg]; linarith [x3.2.2])⟩
  have k1 := bern ha.1 ha.2 hb.1 hb.2 hc.1 hc.2 fun p' q' h => ⟨(low p' q' h _ _ y1l z1l).1, (low p' q' h _ _ y1l z2l).1, (low p' q' h _ _ y2l z1l).1, (low p' q' h _ _ y2l z2l).1⟩
  have k2 := bern ha.1 ha.2 hb.1 hb.2 hc.1 hc.2 fun p' q' h => ⟨(low p' q' h _ _ y1l z1l).2, (low p' q' h _ _ y1l z2l).2, (low p' q' h _ _ y2l z1l).2, (low p' q' h _ _ y2l z2l).2⟩
  have eF : F wa wb wc a b c * u ^ 2 = ((wb * ((b - a * c) / (1 - a ^ 2)) + wc * ((c - a * b) / (1 - a ^ 2))) * u - wa * u) * (S a b c * u) := by
    unfold F Tammes.Loc.P Tammes.Loc.Q; ring
  have ct (wb wc k : ℝ) : ctl wb wc k (a * u) (a * u) (b * u) (c * u) = ((wb * ((b - a * c) / (1 - a ^ 2)) + wc * ((c - a * b) / (1 - a ^ 2))) * u - k) * (2 * u ^ 2 * (1 - a ^ 2)) := by
    unfold ctl; field_simp; ring
  rw [ct] at k1 k2
  have pp : 0 < 2 * u ^ 2 * (1 - a ^ 2) := by positivity
  have k1 := nonneg_of_mul_nonneg_left k1 pp
  have k2 := nonneg_of_mul_nonneg_left k2 pp
  have eG : (-wb * ((b - a * c) / (1 - a ^ 2)) + -wc * ((c - a * b) / (1 - a ^ 2))) * u = -((wb * ((b - a * c) / (1 - a ^ 2)) + wc * ((c - a * b) / (1 - a ^ 2))) * u) := by ring
  rw [eG] at k2
  rw [eF]
  rw [u_val] at k1 k2 s1 s2 ⊢
  generalize (wb * ((b - a * c) / (1 - a ^ 2)) + wc * ((c - a * b) / (1 - a ^ 2))) * 4294967296 = G at *
  have s0 : 0 < S a b c * 4294967296 := mul_pos (S_pos D0) (by norm_num)
  generalize S a b c * 4294967296 = t at *
  constructor
  · rcases le_total 0 ((P W : ℝ) - 4611686018427387904) with n | n
    · refine le_trans (sub_le_sub_right (Nat.cast_le.mpr (min_le_left _ _)) _) ?_
      rw [val sl l1]
      exact mul_le_mul (by linarith) s1 hsl (by linarith)
    · refine le_trans (sub_le_sub_right (Nat.cast_le.mpr (min_le_right _ _)) _) ?_
      rw [val sh l2]
      exact (mul_le_mul_of_nonpos_left s2 n).trans (mul_le_mul_of_nonneg_right (by linarith) s0.le)
  · rcases le_total 0 ((Q W : ℝ) - 4611686018427387904) with n | n
    · refine le_trans ?_ (sub_le_sub_right (Nat.cast_le.mpr (le_max_right _ _)) _)
      rw [val sh l2]
      exact (mul_le_mul_of_nonneg_right (by linarith) s0.le).trans (mul_le_mul_of_nonneg_left s2 n)
    · refine le_trans ?_ (sub_le_sub_right (Nat.cast_le.mpr (le_max_left _ _)) _)
      rw [val sl l1]
      exact (mul_le_mul_of_nonneg_right (by linarith) s0.le).trans (mul_le_mul_of_nonpos_left s1 n)

end Tammes.Loc.K.Ps
#print axioms Tammes.Loc.K.Ps.cellF_sound
