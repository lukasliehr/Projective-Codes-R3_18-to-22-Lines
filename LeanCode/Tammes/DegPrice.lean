import Tammes.DegMark

/-! # Prices of tiles that depend on the three degrees

`sum_prices`: if `M i j k / 2¹⁶` bounds the tiles with the degrees `i, j, k` and `V d ≤ 2 π w d · 2¹⁶`, then the sum of `V` over the vertices is at most the sum of `M` over
the tiles (written as a sum over darts, which counts every tile three times). -/

namespace Tammes
open Finset Hull27
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

theorem TileBound.rot {f0 f1 f2 : ℤ × ℤ × ℤ × ℤ} {M : ℤ} (h : TileBound c0 f0 f1 f2 M) : TileBound c0 f1 f2 f0 M := fun R g0 g1 g2 t => by
  have := h R g2 g0 g1 t.rot.rot; linarith
theorem TileBound.swap {f0 f1 f2 : ℤ × ℤ × ℤ × ℤ} {M : ℤ} (h : TileBound c0 f0 f1 f2 M) : TileBound c0 f2 f1 f0 M := fun R g0 g1 g2 t => by
  have := h R g2 g1 g0 t.swap; linarith

/-- the tiles with the degrees `i, j, k`: weights `w`, convexity `n x + q x²` that depends on the degrees of the ends of the edge -/
def DegTile (c0 : ℝ) (w : ℕ → ℤ) (n q : ℕ → ℕ → ℤ) (M : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ) : Prop :=
  TileBound c0 (w i + w j, n i j, q i j, 0) (w j + w k, n j k, q j k, 0) (w k + w i, n k i, q k i, 0) (M i j k)

/-- it is enough to know the bounds for `i ≤ j ≤ k` -/
theorem DegTile.of_sorted {w : ℕ → ℤ} {n q : ℕ → ℕ → ℤ} {M : ℕ → ℕ → ℕ → ℤ} {a b : ℕ} (ns : ∀ i j, n i j = n j i) (qs : ∀ i j, q i j = q j i)
    (Mr : ∀ i j k, M i j k = M j k i) (Ms : ∀ i j k, M i j k = M k j i)
    (h : ∀ i j k, a ≤ i → i ≤ j → j ≤ k → k ≤ b → DegTile c0 w n q M i j k) (i j k : ℕ) (hi : a ≤ i ∧ i ≤ b) (hj : a ≤ j ∧ j ≤ b) (hk : a ≤ k ∧ k ≤ b) :
    DegTile c0 w n q M i j k := by
  have rot {i j k} (h : DegTile c0 w n q M i j k) : DegTile c0 w n q M j k i := by
    unfold DegTile at h ⊢; rw [← Mr i j k]; exact TileBound.rot h
  have swap {i j k} (h : DegTile c0 w n q M i j k) : DegTile c0 w n q M k j i := by
    unfold DegTile at h ⊢
    rw [Ms i j k] at h
    rw [ns k j, qs k j, ns j i, qs j i, ns i k, qs i k, add_comm (w k), add_comm (w j) (w i), add_comm (w i) (w k)]
    exact TileBound.rot (TileBound.swap h)
  rcases le_total i j with a1 | a1 <;> rcases le_total j k with a2 | a2 <;> rcases le_total i k with a3 | a3
  · exact h i j k hi.1 a1 a2 hk.2
  · exact h i j k hi.1 a1 a2 hk.2
  · exact swap (rot (h i k j hi.1 a3 a2 hj.2))
  · exact rot (h k i j hk.1 a3 a1 hj.2)
  · exact swap (rot (rot (h j i k hj.1 a1 a3 hk.2)))
  · exact rot (rot (h j k i hj.1 a2 a3 hi.2))
  · exact swap (h k j i hk.1 a2 a1 hi.2)
  · exact swap (h k j i hk.1 a2 a1 hi.2)

theorem sum_prices (r : T.Regular) (M' : Metric T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) {w V : ℕ → ℤ} {n q : ℕ → ℕ → ℤ} {M : ℕ → ℕ → ℕ → ℤ} {a b : ℕ}
    (deg : ∀ v, a ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ b) (ns : ∀ i j, n i j = n j i) (qs : ∀ i j, q i j = q j i)
    (n0 : ∀ i j, 0 ≤ n i j) (q0 : ∀ i j, 0 ≤ q i j)
    (h : ∀ i j k, a ≤ i ∧ i ≤ b → a ≤ j ∧ j ≤ b → a ≤ k ∧ k ≤ b → DegTile c0 w n q M i j k)
    (hV : ∀ d, a ≤ d → d ≤ b → (V d : ℝ) ≤ 2 * Real.pi * w d * 2 ^ 16) :
    3 * ∑ v, V (T.nbr v).card ≤ ∑ x, ∑ u ∈ T.nbr x, M (T.nbr x).card (T.nbr u).card (T.nbr (T.turn x u)).card := by
  have cv : (0 : ℝ) < 1 - c0 := by linarith
  let d := fun v => (T.nbr v).card
  let nn : Fin N → Fin N → ℝ := fun x u => (n (d x) (d u) * xs c0 (R x u) (g x u) + q (d x) (d u) * xs c0 (R x u) (g x u) ^ 2) / 2
  have xe {x u} (e : T.edge x u) : 0 ≤ xs c0 (R x u) (g x u) := by
    have := s.2 _ _ (r.ne e)
    rw [M'.prd_eq e] at this
    exact div_nonneg (by linarith) cv.le
  have a1 := M'.prices r (fun v => (w (d v) : ℝ)) nn (fun _ _ => 0) (fun x u => (M (d x) (d u) (d (T.turn x u)) : ℝ) / 2 ^ 16 / 3)
    (fun x u e => by
      have a := xe e
      have b : (0 : ℝ) ≤ n (d x) (d u) := by exact_mod_cast n0 _ _
      have c : (0 : ℝ) ≤ q (d x) (d u) := by exact_mod_cast q0 _ _
      simp only [nn]; positivity)
    (fun x u e => by simp only [nn, xs, M'.prd_rev r e, ns (d u), qs (d u)]) (fun _ _ _ => by simp) (fun x u y t => by
      have b0 := h _ _ _ (deg x) (deg u) (deg y)
      have b1 := h _ _ _ (deg u) (deg y) (deg x)
      have b2 := h _ _ _ (deg y) (deg x) (deg u)
      have tl := M'.tile r s t
      have c0' := b0 _ _ _ _ tl
      have c1 := b1 _ _ _ _ tl.rot
      have c2 := b2 _ _ _ _ tl.rot.rot
      have e1 := M'.R_tri t
      have e2 := (M'.R_tri t.rot).trans e1
      rw [side_eq, side_eq, side_eq] at c0' c1 c2
      rw [t.a.next, t.b.next, t.c.next]
      simp only [nn, d, e1, e2]
      push_cast at c0' c1 c2
      simp only [zero_mul] at c0' c1 c2
      linarith)
  have a2 : ∑ x, ((V (d x) : ℝ) - ∑ u ∈ T.nbr x, (M (d x) (d u) (d (T.turn x u)) : ℝ) / 3) ≤ 0 := by
    have : ∑ x, ((V (d x) : ℝ) - ∑ u ∈ T.nbr x, (M (d x) (d u) (d (T.turn x u)) : ℝ) / 3)
        ≤ 2 ^ 16 * ∑ x, (2 * Real.pi * (w (d x) : ℝ) - ∑ u ∈ T.nbr x, (M (d x) (d u) (d (T.turn x u)) : ℝ) / 2 ^ 16 / 3) := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      have b := hV _ (deg x).1 (deg x).2
      rw [mul_sub, mul_sum]
      have e : ∑ u ∈ T.nbr x, (2 : ℝ) ^ 16 * ((M (d x) (d u) (d (T.turn x u)) : ℝ) / 2 ^ 16 / 3) = ∑ u ∈ T.nbr x, (M (d x) (d u) (d (T.turn x u)) : ℝ) / 3 :=
        sum_congr rfl fun u _ => by ring
      rw [e]; simp only [d] at b ⊢; linarith
    exact this.trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) a1)
  have a3 : (3 : ℝ) * ∑ v, (V (d v) : ℝ) ≤ ∑ x, ∑ u ∈ T.nbr x, (M (d x) (d u) (d (T.turn x u)) : ℝ) := by
    simp only [sum_sub_distrib, ← sum_div] at a2
    linarith
  exact_mod_cast a3

end Tammes
