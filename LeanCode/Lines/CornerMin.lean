import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # A lower bound of a function on a box by its values at the corners

`Dips f a b K`: on `[a, b]` the function `f` is at least the smaller one of its two end values, minus `K`.
* `Dips.of_deriv2`: this holds with `K = h ^ 2 * M / 2`, `h` = half of the length, if the second derivative is at most `M` and `0 ≤ M`.
* `box_min`: a function on a box of dimension three with this property in each variable is at least the least one of its values at the eight corners, minus the sum of the three `K`. -/

namespace Lines
open Set

/-- on `[a, b]`: `f` is at least the smaller end value minus `K` -/
def Dips (f : ℝ → ℝ) (a b K : ℝ) : Prop := ∀ t ∈ Icc a b, ∀ m, m ≤ f a → m ≤ f b → m - K ≤ f t

theorem Dips.mono {f : ℝ → ℝ} {a b K K' : ℝ} (h : Dips f a b K) (k : K ≤ K') : Dips f a b K' := fun t ht m h1 h2 => by
  have := h t ht m h1 h2; linarith

/-- linear interpolation minus `(t - a) * (b - t) * M / 2` -/
theorem chord_le {f f' f'' : ℝ → ℝ} {a b M : ℝ} (h1 : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (h2 : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (hM : ∀ t ∈ Icc a b, f'' t ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    (b - t) * f a + (t - a) * f b - (b - a) * ((t - a) * (b - t) * M / 2) ≤ (b - a) * f t := by
  have d1 : ∀ s ∈ Icc a b, HasDerivAt (fun s => f s - M / 2 * s ^ 2) (f' s - M * s) s := fun s hs =>
    ((h1 s hs).fun_sub ((hasDerivAt_pow 2 s).const_mul (M / 2))).congr_deriv (by push_cast; ring)
  have d2 : ∀ s ∈ Icc a b, HasDerivAt (fun s => f' s - M * s) (f'' s - M) s := fun s hs =>
    ((h2 s hs).fun_sub ((hasDerivAt_id' s).const_mul M)).congr_deriv (by ring)
  have i : interior (Icc a b) ⊆ Icc a b := interior_subset
  have cc : ConcaveOn ℝ (Icc a b) fun s => f s - M / 2 * s ^ 2 :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b) (fun s hs => (d1 s hs).continuousAt.continuousWithinAt)
      (fun s hs => (d1 s (i hs)).hasDerivWithinAt) (fun s hs => (d2 s (i hs)).hasDerivWithinAt) (fun s hs => by have := hM s (i hs); linarith)
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with e | l
  · subst e
    have : t = a := le_antisymm ht.2 ht.1
    subst this; simp
  have p : 0 < b - a := sub_pos.mpr l
  have q := cc.2 (left_mem_Icc.mpr l.le) (right_mem_Icc.mpr l.le)
    (div_nonneg (by linarith [ht.2]) p.le : 0 ≤ (b - t) / (b - a)) (div_nonneg (by linarith [ht.1]) p.le : 0 ≤ (t - a) / (b - a)) (by field_simp; ring)
  have e : ((b - t) / (b - a)) • a + ((t - a) / (b - a)) • b = t := by simp only [smul_eq_mul]; field_simp; ring
  rw [e] at q
  simp only [smul_eq_mul] at q
  have q' := mul_le_mul_of_nonneg_left q p.le
  have e2 : (b - a) * ((b - t) / (b - a) * (f a - M / 2 * a ^ 2) + (t - a) / (b - a) * (f b - M / 2 * b ^ 2))
      = (b - t) * (f a - M / 2 * a ^ 2) + (t - a) * (f b - M / 2 * b ^ 2) := by field_simp
  rw [e2] at q'
  nlinarith [q']

/-- **One variable**: the second derivative is at most `M`, `0 ≤ M`, and `h` is at least half of the length -/
theorem Dips.of_deriv2 {f f' f'' : ℝ → ℝ} {a b h M : ℝ} (h1 : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (h2 : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (hM : ∀ t ∈ Icc a b, f'' t ≤ M) (M0 : 0 ≤ M) (hh : b - a ≤ 2 * h) : Dips f a b (h ^ 2 * M / 2) := fun t ht m ma mb => by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with e | l
  · subst e
    have : t = a := le_antisymm ht.2 ht.1
    subst this
    have : 0 ≤ h ^ 2 * M / 2 := by positivity
    linarith
  have p : 0 < b - a := sub_pos.mpr l
  have c := chord_le h1 h2 hM ht
  have s1 : 0 ≤ b - t := by linarith [ht.2]
  have s2 : 0 ≤ t - a := by linarith [ht.1]
  have k : (t - a) * (b - t) ≤ h ^ 2 := by nlinarith [sq_nonneg ((t - a) - (b - t))]
  have k' : (t - a) * (b - t) * M / 2 ≤ h ^ 2 * M / 2 := by nlinarith [mul_le_mul_of_nonneg_right k M0]
  refine le_of_mul_le_mul_left ?_ p
  nlinarith [mul_le_mul_of_nonneg_left ma s1, mul_le_mul_of_nonneg_left mb s2, mul_le_mul_of_nonneg_left k' p.le]

/-- **Three variables**: the property in each variable gives a bound by the eight corners. The second and the third variable need it only at corners of the variables before. -/
theorem box_min {g : ℝ → ℝ → ℝ → ℝ} {a₁ b₁ a₂ b₂ a₃ b₃ K₁ K₂ K₃ m : ℝ}
    (h1 : ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃, Dips (fun x => g x y z) a₁ b₁ K₁)
    (h2 : ∀ x, x = a₁ ∨ x = b₁ → ∀ z ∈ Icc a₃ b₃, Dips (fun y => g x y z) a₂ b₂ K₂)
    (h3 : ∀ x, x = a₁ ∨ x = b₁ → ∀ y, y = a₂ ∨ y = b₂ → Dips (fun z => g x y z) a₃ b₃ K₃)
    (c : ∀ x, x = a₁ ∨ x = b₁ → ∀ y, y = a₂ ∨ y = b₂ → ∀ z, z = a₃ ∨ z = b₃ → m ≤ g x y z)
    {x y z : ℝ} (hx : x ∈ Icc a₁ b₁) (hy : y ∈ Icc a₂ b₂) (hz : z ∈ Icc a₃ b₃) : m - (K₁ + K₂ + K₃) ≤ g x y z := by
  have s3 : ∀ x, x = a₁ ∨ x = b₁ → ∀ y, y = a₂ ∨ y = b₂ → m - K₃ ≤ g x y z := fun x ex y ey =>
    h3 x ex y ey z hz m (c x ex y ey _ (.inl rfl)) (c x ex y ey _ (.inr rfl))
  have s2 : ∀ x, x = a₁ ∨ x = b₁ → m - K₃ - K₂ ≤ g x y z := fun x ex =>
    h2 x ex z hz y hy _ (s3 x ex _ (.inl rfl)) (s3 x ex _ (.inr rfl))
  have s1 := h1 y hy z hz x hx _ (s2 _ (.inl rfl)) (s2 _ (.inr rfl))
  linarith

end Lines
#print axioms Lines.Dips.of_deriv2
#print axioms Lines.box_min
