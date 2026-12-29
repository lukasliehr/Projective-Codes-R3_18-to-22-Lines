import Tammes.DegPrice

/-! # Prices of tiles that depend on colours of the vertices and of the opposite vertices

Every vertex has a colour `κ v` (the degree, or any other number). A corner of a tile has the pair (colour of the vertex, colour of the vertex across the opposite side).
The coefficients of an edge depend on the colours of its ends and of the two vertices opposite to it; `b` changes its sign when these two are exchanged.
`sum_colours`: if `P p q r / 2¹⁶` bounds the tiles with the pairs `p, q, r`, then `2 π Σ w ≤ Σ P` over the tiles (as a sum over darts, three times every tile), for
EVERY colouring. `sum_colours_int` is the same with integers `V ≤ 2 π w 2¹⁶`. Generic in the number of points. -/

namespace Tammes
open Finset Hull27
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- weights: `w` of a colour; `n, q, b` of an edge: colours of the ends, colour of the opposite vertex inside the tile, colour of the one outside -/
structure ColW where
  w : ℕ → ℤ
  n : ℕ → ℕ → ℕ → ℕ → ℤ
  q : ℕ → ℕ → ℕ → ℕ → ℤ
  b : ℕ → ℕ → ℕ → ℕ → ℤ

/-- symmetric in the ends; `n, q` symmetric and `b` antisymmetric in the opposite vertices -/
structure ColW.Ok (W : ColW) : Prop where
  n0 : ∀ i j k l, 0 ≤ W.n i j k l
  q0 : ∀ i j k l, 0 ≤ W.q i j k l
  ne : ∀ i j k l, W.n j i k l = W.n i j k l
  qe : ∀ i j k l, W.q j i k l = W.q i j k l
  be : ∀ i j k l, W.b j i k l = W.b i j k l
  no : ∀ i j k l, W.n i j l k = W.n i j k l
  qo : ∀ i j k l, W.q i j l k = W.q i j k l
  bo : ∀ i j k l, W.b i j l k = -W.b i j k l

/-- the side between the corners `p` and `q`, the third corner is `r` -/
def ColW.f (W : ColW) (p q r : ℕ × ℕ) : ℤ × ℤ × ℤ × ℤ := (W.w p.1 + W.w q.1, W.n p.1 q.1 r.1 r.2, W.q p.1 q.1 r.1 r.2, W.b p.1 q.1 r.1 r.2)

/-- the tiles whose corners have the pairs `p, q, r` -/
def ColTile (c0 : ℝ) (W : ColW) (P : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ) (p q r : ℕ × ℕ) : Prop := TileBound c0 (W.f p q r) (W.f q r p) (W.f r p q) (P p q r)

theorem ColW.Ok.f_comm {W : ColW} (h : W.Ok) (p q r : ℕ × ℕ) : W.f q p r = W.f p q r := by
  simp only [ColW.f, h.ne p.1 q.1, h.qe p.1 q.1, h.be p.1 q.1, add_comm (W.w q.1)]

/-- it is enough to know the bounds for `p ≤ q ≤ r` in the order of the numbers `code` -/
theorem ColTile.of_sorted {W : ColW} (hW : W.Ok) {P : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ} (code : ℕ × ℕ → ℕ) {ok : ℕ × ℕ → Prop}
    (Pr : ∀ p q r, P p q r = P q r p) (Ps : ∀ p q r, P p q r = P r q p)
    (h : ∀ p q r, ok p → ok q → ok r → code p ≤ code q → code q ≤ code r → ColTile c0 W P p q r) (p q r : ℕ × ℕ) (hp : ok p) (hq : ok q) (hr : ok r) :
    ColTile c0 W P p q r := by
  have rot {p q r} (h : ColTile c0 W P p q r) : ColTile c0 W P q r p := by unfold ColTile at h ⊢; rw [← Pr p q r]; exact TileBound.rot h
  have swap {p q r} (h : ColTile c0 W P p q r) : ColTile c0 W P r q p := by
    unfold ColTile at h ⊢
    rw [Ps p q r] at h
    rw [hW.f_comm q r p, hW.f_comm p q r, hW.f_comm r p q]
    exact TileBound.rot (TileBound.swap h)
  rcases le_total (code p) (code q) with a1 | a1 <;> rcases le_total (code q) (code r) with a2 | a2 <;> rcases le_total (code p) (code r) with a3 | a3
  · exact h p q r hp hq hr a1 a2
  · exact h p q r hp hq hr a1 a2
  · exact swap (rot (h p r q hp hr hq a3 a2))
  · exact rot (h r p q hr hp hq a3 a1)
  · exact swap (rot (rot (h q p r hq hp hr a1 a3)))
  · exact rot (rot (h q r p hq hr hp a2 a3))
  · exact swap (h r q p hr hq hp a2 a1)
  · exact swap (h r q p hr hq hp a2 a1)

/-- the pairs of the three corners of the tile on the left of the dart `x u`, `y = turn x u`: at `x`, at `u`, at `y` -/
def pairs (T : Atlas N) (κ : Fin N → ℕ) (x u : Fin N) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  ((κ x, κ (T.turn (T.turn x u) u)), (κ u, κ (T.turn x (T.turn x u))), (κ (T.turn x u), κ (T.turn u x)))

/-- **The inequality for an arbitrary colouring** -/
theorem sum_colours (r : T.Regular) (M' : Metric T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) {W : ColW} (hW : W.Ok) {P : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ}
    (κ : Fin N → ℕ) {ok : ℕ → Prop} (hκ : ∀ v, ok (κ v))
    (h : ∀ p q r : ℕ × ℕ, ok p.1 ∧ ok p.2 → ok q.1 ∧ ok q.2 → ok r.1 ∧ ok r.2 → ColTile c0 W P p q r) :
    3 * (2 * Real.pi * 2 ^ 16 * ((∑ v, W.w (κ v) : ℤ) : ℝ)) ≤ ((∑ x, ∑ u ∈ T.nbr x, P (pairs T κ x u).1 (pairs T κ x u).2.1 (pairs T κ x u).2.2 : ℤ) : ℝ) := by
  have cv : (0 : ℝ) < 1 - c0 := by linarith
  -- the coefficients of the dart `x u`
  let F := fun x u => W.f (κ x, 0) (κ u, 0) (κ (T.turn x u), κ (T.turn u x))
  let nn : Fin N → Fin N → ℝ := fun x u => ((F x u).2.1 * xs c0 (R x u) (g x u) + (F x u).2.2.1 * xs c0 (R x u) (g x u) ^ 2) / 2
  let bb : Fin N → Fin N → ℝ := fun x u => (F x u).2.2.2 * xs c0 (R x u) (g x u)
  let C : Fin N → Fin N → ℝ := fun x u => (P (pairs T κ x u).1 (pairs T κ x u).2.1 (pairs T κ x u).2.2 : ℝ) / 2 ^ 16 / 3
  have xe {x u} (e : T.edge x u) : 0 ≤ xs c0 (R x u) (g x u) := by
    have := s.2 _ _ (r.ne e)
    rw [M'.prd_eq e] at this
    exact div_nonneg (by linarith) cv.le
  have a1 := M'.prices r (fun v => (W.w (κ v) : ℝ)) nn bb C
    (fun x u e => by
      have a := xe e
      have b : (0 : ℝ) ≤ (F x u).2.1 := by exact_mod_cast hW.n0 _ _ _ _
      have c : (0 : ℝ) ≤ (F x u).2.2.1 := by exact_mod_cast hW.q0 _ _ _ _
      simp only [nn]; positivity)
    (fun x u e => by simp only [nn, F, ColW.f, xs, M'.prd_rev r e, hW.ne (κ x) (κ u), hW.qe (κ x) (κ u), hW.no (κ x) (κ u) (κ (T.turn x u)), hW.qo (κ x) (κ u) (κ (T.turn x u))])
    (fun x u e => by
      simp only [bb, F, ColW.f, xs, M'.prd_rev r e, hW.be (κ x) (κ u), hW.bo (κ x) (κ u) (κ (T.turn x u))]
      push_cast; ring)
    (fun x u y t => by
      have k (v) : ok (κ v) := hκ v
      have b0 := h (κ x, κ (T.turn y u)) (κ u, κ (T.turn x y)) (κ y, κ (T.turn u x)) ⟨k _, k _⟩ ⟨k _, k _⟩ ⟨k _, k _⟩
      have b1 := h (κ u, κ (T.turn x y)) (κ y, κ (T.turn u x)) (κ x, κ (T.turn y u)) ⟨k _, k _⟩ ⟨k _, k _⟩ ⟨k _, k _⟩
      have b2 := h (κ y, κ (T.turn u x)) (κ x, κ (T.turn y u)) (κ u, κ (T.turn x y)) ⟨k _, k _⟩ ⟨k _, k _⟩ ⟨k _, k _⟩
      have tl := M'.tile r s t
      have c0' := b0 _ _ _ _ tl
      have c1 := b1 _ _ _ _ tl.rot
      have c2 := b2 _ _ _ _ tl.rot.rot
      have e1 := M'.R_tri t
      have e2 := (M'.R_tri t.rot).trans e1
      rw [side_eq, side_eq, side_eq] at c0' c1 c2
      simp only [ColW.f] at c0' c1 c2
      simp only [C, pairs, nn, bb, F, ColW.f, t.a.next, t.b.next, t.c.next, e1, e2]
      push_cast at c0' c1 c2
      linarith)
  have a2 : ∑ x, ∑ u ∈ T.nbr x, C x u = ((∑ x, ∑ u ∈ T.nbr x, P (pairs T κ x u).1 (pairs T κ x u).2.1 (pairs T κ x u).2.2 : ℤ) : ℝ) / 2 ^ 16 / 3 := by
    push_cast; simp only [C, ← sum_div]
  rw [sum_sub_distrib, ← mul_sum, a2] at a1
  have a3 : ((∑ v, W.w (κ v) : ℤ) : ℝ) = ∑ v, (W.w (κ v) : ℝ) := by push_cast; rfl
  rw [a3]
  have a4 : 2 * Real.pi * ∑ v, (W.w (κ v) : ℝ) ≤ ((∑ x, ∑ u ∈ T.nbr x, P (pairs T κ x u).1 (pairs T κ x u).2.1 (pairs T κ x u).2.2 : ℤ) : ℝ) / 2 ^ 16 / 3 := by linarith
  rw [div_div, le_div_iff₀ (by norm_num)] at a4
  linarith

/-- the same with integers -/
theorem sum_colours_int (r : T.Regular) (M' : Metric T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) {W : ColW} (hW : W.Ok) {P : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ} {V : ℕ → ℤ}
    (κ : Fin N → ℕ) {ok : ℕ → Prop} (hκ : ∀ v, ok (κ v))
    (h : ∀ p q r : ℕ × ℕ, ok p.1 ∧ ok p.2 → ok q.1 ∧ ok q.2 → ok r.1 ∧ ok r.2 → ColTile c0 W P p q r)
    (hV : ∀ d, ok d → (V d : ℝ) ≤ 2 * Real.pi * W.w d * 2 ^ 16) :
    3 * ∑ v, V (κ v) ≤ ∑ x, ∑ u ∈ T.nbr x, P (pairs T κ x u).1 (pairs T κ x u).2.1 (pairs T κ x u).2.2 := by
  have a := sum_colours r M' s h1 hW κ hκ h
  have b : ((∑ v, V (κ v) : ℤ) : ℝ) ≤ 2 * Real.pi * 2 ^ 16 * ((∑ v, W.w (κ v) : ℤ) : ℝ) := by
    push_cast; rw [mul_sum]
    exact sum_le_sum fun v _ => by have := hV _ (hκ v); linarith
  have c : (3 : ℝ) * ((∑ v, V (κ v) : ℤ) : ℝ) ≤ ((∑ x, ∑ u ∈ T.nbr x, P (pairs T κ x u).1 (pairs T κ x u).2.1 (pairs T κ x u).2.2 : ℤ) : ℝ) := by linarith
  exact_mod_cast c

/-- The form that the search uses: for EVERY colouring with the colours 4 to 7, `M` of the three corners of a tile, every corner followed by the colour of the
vertex behind the opposite side -/
def Prices4 (T : Atlas N) (V : ℕ → ℤ) (M : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∀ c : Fin N → ℕ, (∀ v, 4 ≤ c v ∧ c v ≤ 7) →
    3 * ∑ v, V (c v) ≤ ∑ x, ∑ u ∈ T.nbr x,
      M (c x) (c (T.turn (T.turn x u) u)) (c u) (c (T.turn x (T.turn x u))) (c (T.turn x u)) (c (T.turn u x))

/-- **`Prices4` from the tile bounds** -/
theorem prices4 (r : T.Regular) (M' : Metric T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) {W : ColW} (hW : W.Ok) {P : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ} {V : ℕ → ℤ}
    {M : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ}
    (h : ∀ p q r : ℕ × ℕ, (4 ≤ p.1 ∧ p.1 ≤ 7) ∧ (4 ≤ p.2 ∧ p.2 ≤ 7) → (4 ≤ q.1 ∧ q.1 ≤ 7) ∧ (4 ≤ q.2 ∧ q.2 ≤ 7) → (4 ≤ r.1 ∧ r.1 ≤ 7) ∧ (4 ≤ r.2 ∧ r.2 ≤ 7) →
      ColTile c0 W P p q r)
    (hM : ∀ a a' b b' c c', 4 ≤ a ∧ a ≤ 7 → 4 ≤ a' ∧ a' ≤ 7 → 4 ≤ b ∧ b ≤ 7 → 4 ≤ b' ∧ b' ≤ 7 → 4 ≤ c ∧ c ≤ 7 → 4 ≤ c' ∧ c' ≤ 7 → P (a, a') (b, b') (c, c') ≤ M a a' b b' c c')
    (hV : ∀ d, 4 ≤ d ∧ d ≤ 7 → (V d : ℝ) ≤ 2 * Real.pi * W.w d * 2 ^ 16) : Prices4 T V M := fun c hc =>
  (sum_colours_int r M' s h1 hW c hc h hV).trans (sum_le_sum fun _ _ => sum_le_sum fun _ _ => hM _ _ _ _ _ _ (hc _) (hc _) (hc _) (hc _) (hc _) (hc _))

end Tammes
