import Tammes.LocAngle
import Lines.CornerMin

/-! # Weighted angle sums of one triangle on a box of its three products

`gT wa wb wc p q r`: the triangle `a b c` with the products `p = ⟪b,c⟫`, `q = ⟪a,c⟫`, `r = ⟪a,b⟫`; `wa` times the angle at `a` plus `wb` times the angle at `b` plus `wc` times the angle at `c`.
Its second derivative in `p` is `T2 wa wb wc p r q`; the formulas for `q` and `r` follow by rotation.
* `tri_min`: on a box the sum `gT + lp * p + lq * q + lr * r` is at least the least value at the eight corners, minus `(hp ^ 2 * Mp + hq ^ 2 * Mq + hr ^ 2 * Mr) / 2`,
  where `hp`, `hq`, `hr` are the half widths and `Mp`, `Mq`, `Mr` are upper bounds (at least `0`) of the second derivatives. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Set

/-- the weighted sum of the three angles -/
def gT (wa wb wc p q r : ℝ) : ℝ := wa * angle p r q + wb * angle q p r + wc * angle r q p
/-- second derivative of the angle opposite to the side with the product `x` -/
def opp2 (x y z : ℝ) : ℝ := -Sx x y z
/-- the second derivative of `gT` in the product `x` of the side opposite to `a`; `y` belongs to the side `a b`, `z` to the side `a c` -/
def T2 (wa wb wc x y z : ℝ) : ℝ := wa * opp2 x y z + wb * Px x y z + wc * Px x z y

theorem gT_rot (wa wb wc p q r : ℝ) : gT wa wb wc p q r = gT wb wc wa q r p := by unfold gT; ring

theorem gT_deriv (wa wb wc : ℝ) {t q r : ℝ} (h : Good t r q) : HasDerivAt (fun t => gT wa wb wc t q r) (F wa wb wc t r q) t := by
  have := face_deriv wa wb wc (hasDerivAt_id' t) (hasDerivAt_const t q) (hasDerivAt_const t r) h
  exact this.congr_deriv (by ring)

theorem gT_deriv2 (wa wb wc : ℝ) {t q r : ℝ} (h : Good t r q) : HasDerivAt (fun t => F wa wb wc t r q) (T2 wa wb wc t r q) t := by
  have := hasDerivAt_F wa wb wc (hasDerivAt_id' t) (hasDerivAt_const t r) (hasDerivAt_const t q) h.d h.x
  exact this.congr_deriv (by unfold H T2 opp2; ring)

/-- one variable: the first product -/
theorem dips_p {wa wb wc l k q r a b h M : ℝ} (good : ∀ t ∈ Icc a b, Good t r q) (hM : ∀ t ∈ Icc a b, T2 wa wb wc t r q ≤ M) (M0 : 0 ≤ M) (hh : b - a ≤ 2 * h) :
    Dips (fun t => gT wa wb wc t q r + (l * t + k)) a b (h ^ 2 * M / 2) :=
  Dips.of_deriv2 (f' := fun t => F wa wb wc t r q + l) (f'' := fun t => T2 wa wb wc t r q)
    (fun t ht => (gT_deriv wa wb wc (good t ht)).add (by simpa using ((hasDerivAt_id' t).const_mul l).add_const k))
    (fun t ht => (gT_deriv2 wa wb wc (good t ht)).add_const l) hM M0 hh

/-- **The bound of one triangle on a box** -/
theorem tri_min {wa wb wc lp lq lr a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ M₁ M₂ M₃ m : ℝ}
    (good : ∀ p ∈ Icc a₁ b₁, ∀ q ∈ Icc a₂ b₂, ∀ r ∈ Icc a₃ b₃, Good p r q)
    (d1 : ∀ p ∈ Icc a₁ b₁, ∀ q ∈ Icc a₂ b₂, ∀ r ∈ Icc a₃ b₃, T2 wa wb wc p r q ≤ M₁)
    (d2 : ∀ p ∈ Icc a₁ b₁, ∀ q ∈ Icc a₂ b₂, ∀ r ∈ Icc a₃ b₃, T2 wb wc wa q p r ≤ M₂)
    (d3 : ∀ p ∈ Icc a₁ b₁, ∀ q ∈ Icc a₂ b₂, ∀ r ∈ Icc a₃ b₃, T2 wc wa wb r q p ≤ M₃)
    (M1 : 0 ≤ M₁) (M2 : 0 ≤ M₂) (M3 : 0 ≤ M₃) (hh1 : b₁ - a₁ ≤ 2 * h₁) (hh2 : b₂ - a₂ ≤ 2 * h₂) (hh3 : b₃ - a₃ ≤ 2 * h₃)
    (c : ∀ p, p = a₁ ∨ p = b₁ → ∀ q, q = a₂ ∨ q = b₂ → ∀ r, r = a₃ ∨ r = b₃ → m ≤ gT wa wb wc p q r + (lp * p + lq * q + lr * r))
    {p q r : ℝ} (hp : p ∈ Icc a₁ b₁) (hq : q ∈ Icc a₂ b₂) (hr : r ∈ Icc a₃ b₃) :
    m - (h₁ ^ 2 * M₁ + h₂ ^ 2 * M₂ + h₃ ^ 2 * M₃) / 2 ≤ gT wa wb wc p q r + (lp * p + lq * q + lr * r) := by
  have e1 := hp.1.trans hp.2
  have e2 := hq.1.trans hq.2
  have en1 : ∀ x, x = a₁ ∨ x = b₁ → x ∈ Icc a₁ b₁ := fun x h => by rcases h with rfl | rfl <;> simp [e1]
  have en2 : ∀ x, x = a₂ ∨ x = b₂ → x ∈ Icc a₂ b₂ := fun x h => by rcases h with rfl | rfl <;> simp [e2]
  have := box_min (g := fun p q r => gT wa wb wc p q r + (lp * p + lq * q + lr * r)) (K₁ := h₁ ^ 2 * M₁ / 2) (K₂ := h₂ ^ 2 * M₂ / 2) (K₃ := h₃ ^ 2 * M₃ / 2) (m := m)
    (fun q hq r hr => by
      have := dips_p (l := lp) (k := lq * q + lr * r) (fun t ht => good t ht q hq r hr) (fun t ht => d1 t ht q hq r hr) M1 hh1
      simpa only [add_assoc] using this)
    (fun p ep r hr => by
      have hp := en1 p ep
      have := dips_p (wa := wb) (wb := wc) (wc := wa) (l := lq) (k := lp * p + lr * r) (q := r) (r := p) (a := a₂) (b := b₂) (h := h₂) (M := M₂)
        (fun t ht => (good p hp t ht r hr).rot.rot) (fun t ht => d2 p hp t ht r hr) M2 hh2
      refine cast (congrArg (fun f => Dips f _ _ _) (funext fun t => ?_)) this
      rw [gT_rot wa wb wc]; ring)
    (fun p ep q eq => by
      have hp := en1 p ep
      have hq := en2 q eq
      have := dips_p (wa := wc) (wb := wa) (wc := wb) (l := lr) (k := lp * p + lq * q) (q := p) (r := q) (a := a₃) (b := b₃) (h := h₃) (M := M₃)
        (fun t ht => (good p hp q hq t ht).rot) (fun t ht => d3 p hp q hq t ht) M3 hh3
      refine cast (congrArg (fun f => Dips f _ _ _) (funext fun t => ?_)) this
      rw [gT_rot wa wb wc, gT_rot wb wc wa]; ring)
    c hp hq hr
  linarith

end Lines.TriS
#print axioms Lines.TriS.tri_min
