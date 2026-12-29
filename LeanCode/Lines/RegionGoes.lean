import Lines.RegionTree
import Lines.RegionMk

/-! # A region around the best configuration, with bounds of the inner products themselves

The regions of `RefL.region` are given relative to the table of the best configuration (`NearR .. (prodT T)`), in their own unit. The trees of boxes and of states use bounds of the products themselves (`Goes`).
`goes_abs` passes from the first form to the second; the two units may differ. -/

noncomputable section
namespace Lines.LocK
open Tammes Tammes.Loc Tammes.Loc.K Real
open scoped RealInnerProductSpace
variable {N n : ℕ}

/-- every entry of `B` (relative to the table `T`, unit `1 / q`) contains an entry of `B'` (bounds of the products themselves, unit `1 / q'`) for the same edge -/
def absR (T : List (List Int)) (q q' : ℕ) (B B' : List (Rg N)) : Bool :=
  B.all fun r => B'.any fun s => (decide (s.a = r.a ∧ s.b = r.b) && decide ((gr T r.a r.b * q - r.lo * 1000000000000000000000000) * q' ≤ -s.lo * (q * 1000000000000000000000000))) &&
    (!r.up || (s.up && decide ((s.hi : ℤ) * (q * 1000000000000000000000000) ≤ (gr T r.a r.b * q + r.hi * 1000000000000000000000000) * q')))

/-- **a region relative to the table, as a region of the products themselves** -/
theorem goes_abs {h : N = n + n} {c : ℝ} {X : Fin n → V} {q q' : ℕ} {M : List (Triple N)} {T : List (List Int)} {B B' : List (Rg N)}
    (e : ∀ Z : Fin n → V, SepL c Z → NearR B q M (prodT T) (lift h Z) → CongruentL Z X) (q0 : 0 < q) (q0' : 0 < q') (ok : absR T q q' B B' = true) : Goes h c X q' M B' := fun Z hZ k => by
  refine e Z hZ ⟨fun r hr => ?_, k.2⟩
  obtain ⟨s, hs, t⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok r hr)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at t
  obtain ⟨⟨⟨a, b⟩, k1⟩, k2⟩ := t
  obtain ⟨w1, w2⟩ := k.1 s hs
  rw [a, b] at w1 w2
  simp only [prodI, Int.cast_zero, zero_div, sub_zero] at w1 w2
  have a0 : (0:ℝ) < q := by exact_mod_cast q0
  have a0' : (0:ℝ) < q' := by exact_mod_cast q0'
  have k1 : ((gr T r.a r.b : ℝ) * q - r.lo * 1000000000000000000000000) * q' ≤ -(s.lo : ℝ) * (q * 1000000000000000000000000) := by exact_mod_cast k1
  have k2 : r.up = true → s.up = true ∧ (s.hi : ℝ) * (q * 1000000000000000000000000) ≤ ((gr T r.a r.b : ℝ) * q + r.hi * 1000000000000000000000000) * q' := fun u => by
    obtain ⟨u', k2⟩ := k2.resolve_left (by rw [u]; decide)
    exact ⟨u', by exact_mod_cast k2⟩
  unfold prodT
  generalize (gr T r.a r.b : ℝ) = G at *
  generalize ⟪lift h Z r.a, lift h Z r.b⟫ = z at *
  refine ⟨?_, fun u => ?_⟩
  · have : G / 10 ^ 24 - r.lo / q ≤ -(s.lo : ℝ) / q' := by
      rw [div_sub_div _ _ (by positivity) a0.ne', div_le_div_iff₀ (by positivity) a0']; linarith
    rw [← neg_div] at w1
    linarith
  · obtain ⟨u', k2⟩ := k2 u
    have : (s.hi : ℝ) / q' ≤ G / 10 ^ 24 + r.hi / q := by
      rw [div_add_div _ _ (by positivity) a0.ne', div_le_div_iff₀ a0' (by positivity)]; linarith
    linarith [w2 u']
end Lines.LocK
#print axioms Lines.LocK.goes_abs
