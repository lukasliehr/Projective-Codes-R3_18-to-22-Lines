import Tammes.Ref

/-! # Consequences for a case: separation, number of contacts, products near those of the table -/

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace Tammes.RefK.IsRef
variable {N M : ℕ} {T : Fin N → Fin 3 → ℤ} {K Z : List (ℕ × ℕ)} {lo hi : ℕ} {c : ℝ} {X : Fin N → V}

/-- a pair in either order -/
def In (L : List (ℕ × ℕ)) (a b : ℕ) : Prop := (a, b) ∈ L ∨ (b, a) ∈ L
instance (L a b) : Decidable (In L a b) := inferInstanceAs (Decidable (_ ∨ _))

theorem pair (H : IsRef T K Z lo hi c X) {a b : Fin N} (ab : a ≠ b) (nz : ¬ In Z a b) : ⟪X a, X b⟫ ≤ c ∧ (⟪X a, X b⟫ = c ↔ In K a b) := by
  have key : ∀ a b : Fin N, a < b → ¬ In Z a b → ⟪X a, X b⟫ ≤ c ∧ (⟪X a, X b⟫ = c ↔ In K a b) := by
    intro a b ab nz
    by_cases k : In K a b
    · have e : ⟪X a, X b⟫ = c := by
        rcases k with k | k
        · exact H.con a b k
        · rw [real_inner_comm]; exact H.con b a k
      exact ⟨e.le, fun _ => k, fun _ => e⟩
    · have l := H.sep a b ab (fun h => k (Or.inl h)) (fun h => nz (Or.inl h))
      exact ⟨l.le, fun e => absurd e l.ne, fun h => absurd h k⟩
  rcases lt_or_gt_of_ne ab with h | h
  · exact key a b h nz
  · have := key b a h (fun h => nz h.symm)
    rw [real_inner_comm]; exact ⟨this.1, this.2.trans or_comm⟩

/-- a part of the points, numbered by `s` -/
theorem sepc (H : IsRef T K Z lo hi c X) (s : Fin M → Fin N) (hs : ∀ i j, i < j → s i ≠ s j ∧ ¬ In Z (s i) (s j)) : Sep c (X ∘ s) := by
  refine ⟨fun i => H.sph _, fun i j ij => ?_⟩
  rcases lt_or_gt_of_ne ij with h | h
  · exact (H.pair (hs i j h).1 (hs i j h).2).1
  · show ⟪X (s i), X (s j)⟫ ≤ c
    rw [real_inner_comm]; exact (H.pair (hs j i h).1 (hs j i h).2).1

theorem card (H : IsRef T K Z lo hi c X) (s : Fin M → Fin N) (hs : ∀ i j, i < j → s i ≠ s j ∧ ¬ In Z (s i) (s j)) {k : ℕ}
    (hk : (univ.filter fun p : Fin M × Fin M => p.1 < p.2 ∧ In K (s p.1) (s p.2)).card = k) :
    {p : Fin M × Fin M | p.1 < p.2 ∧ ⟪(X ∘ s) p.1, (X ∘ s) p.2⟫ = c}.ncard = k := by
  rw [← hk, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, coe_filter, mem_univ, true_and]
  exact and_congr_right fun h => (H.pair (hs _ _ h).1 (hs _ _ h).2).2

end IsRef

/-! ## Products near those of the table -/

/-- `10²⁴` times the inner product of two rows of the table -/
def tp {N : ℕ} (T : Fin N → Fin 3 → ℤ) (i j : Fin N) : ℤ := T i 0 * T j 0 + T i 1 * T j 1 + T i 2 * T j 2

theorem coord_le {v : V} (h : ‖v‖ = 1) (m : Fin 3) : |v m| ≤ 1 := by
  have := PiLp.norm_apply_le v m
  rwa [h, Real.norm_eq_abs] at this

theorem prod_near {N : ℕ} {T : Fin N → Fin 3 → ℤ} {X : Fin N → V} (sph : OnSphere X)
    (tab : ∀ i m, |X i m - (T i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) (i j : Fin N) : |⟪X i, X j⟫ - (tp T i j : ℝ) / 10 ^ 24| ≤ 61 / 10 ^ 12 := by
  have one (m : Fin 3) : |X i m * X j m - (T i m : ℝ) / 10 ^ 12 * ((T j m : ℝ) / 10 ^ 12)| ≤ 201 / 10 ^ 13 := by
    have a := (tab i m).le
    have b := (tab j m).le
    have p := coord_le (sph i) m
    have q := coord_le (sph j) m
    generalize X i m = x at *; generalize X j m = y at *
    generalize (T i m : ℝ) / 10 ^ 12 = s at *; generalize (T j m : ℝ) / 10 ^ 12 = t at *
    have e : x * y - s * t = (x - s) * y + x * (y - t) - (x - s) * (y - t) := by ring
    rw [e]
    have x1 : |(x - s) * y| ≤ 1 / 10 ^ 11 * 1 := by rw [abs_mul]; exact mul_le_mul a q (abs_nonneg _) (by norm_num)
    have x2 : |x * (y - t)| ≤ 1 * (1 / 10 ^ 11) := by rw [abs_mul]; exact mul_le_mul p b (abs_nonneg _) zero_le_one
    have x3 : |(x - s) * (y - t)| ≤ 1 / 10 ^ 11 * (1 / 10 ^ 11) := by rw [abs_mul]; exact mul_le_mul a b (abs_nonneg _) (by norm_num)
    rw [abs_le] at x1 x2 x3 ⊢
    constructor <;> norm_num at x1 x2 x3 ⊢ <;> linarith
  have e : ⟪X i, X j⟫ - (tp T i j : ℝ) / 10 ^ 24 = (X i 0 * X j 0 - (T i 0 : ℝ) / 10 ^ 12 * ((T j 0 : ℝ) / 10 ^ 12))
      + (X i 1 * X j 1 - (T i 1 : ℝ) / 10 ^ 12 * ((T j 1 : ℝ) / 10 ^ 12)) + (X i 2 * X j 2 - (T i 2 : ℝ) / 10 ^ 12 * ((T j 2 : ℝ) / 10 ^ 12)) := by
    unfold tp; simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; push_cast; ring
  rw [e]
  have a := abs_le.mp (one 0)
  have b := abs_le.mp (one 1)
  have d := abs_le.mp (one 2)
  rw [abs_le]
  constructor <;> norm_num at a b d ⊢ <;> linarith

end Tammes.RefK
