import Lines.Main18

/-! # From the uniqueness of the best `n` lines: no `n` lines at a smaller threshold

If all `n` lines with coherence at most `c` are congruent to `X`, and two lines of `X` have the product `c`, then no `n` lines have coherence at most `d < c`. The proof for `n - 1` lines needs this
(saturation), so the maps of the best configuration need no certificates at the smaller threshold. -/

noncomputable section
namespace Lines
open Tammes
open scoped RealInnerProductSpace
variable {n : ℕ} {c d : ℝ} {X : Fin n → V}

theorem SNoneL.of_unique (lt : d < c) (far : ∃ i j, i ≠ j ∧ |⟪X i, X j⟫| = c) (u : ∀ Y : Fin n → V, SepL c Y → CongruentL Y X) : SNoneL n d := fun Y s => by
  obtain ⟨R, σ, ε, e, k⟩ := u Y (s.mono lt.le)
  obtain ⟨i, j, ne, q⟩ := far
  have a := s.2 (σ.symm i) (σ.symm j) (σ.symm.injective.ne ne)
  have one : ∀ m, |ε m| = 1 := fun m => by rcases e m with r | r <;> rw [r] <;> norm_num
  rw [k, k, σ.apply_symm_apply, σ.apply_symm_apply, real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul, one, one, one_mul, one_mul, LinearIsometryEquiv.inner_map_map, q] at a
  exact absurd a (not_le.mpr lt)

/-- the same with the number `k ≠ 0` of the pairs with the product `c` -/
theorem SNoneL.of_card {k : ℕ} (lt : d < c) (card : {p : Fin n × Fin n | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = k) (h0 : k ≠ 0) (u : ∀ Y : Fin n → V, SepL c Y → CongruentL Y X) :
    SNoneL n d := by
  obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero (card.trans_ne h0)
  exact SNoneL.of_unique lt ⟨p.1, p.2, ne_of_lt hp.1, hp.2⟩ u
end Lines
end
#print axioms Lines.SNoneL.of_card
