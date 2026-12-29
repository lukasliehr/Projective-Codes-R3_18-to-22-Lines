import Lines.OutCover18

/-! # From the register of a search to the maps with an end and the excluded maps

`Cover R W O`: every map of the register `R` belongs to the maps `W` with an end (the maps of the best configuration, for 21 lines seven of them) or to the excluded maps `O`. With bit masks (`Cover.of_masks`) no numerals are
compared pairwise. `SSearchL.cover` brings the search into the form of `lines<n>_of_search`. -/

noncomputable section
namespace Lines
open Tammes Hull27 Lines.Pair
variable {n N : ℕ} [NeZero N] {h : N = n + n} {c0 : ℝ} {R R' W W' O O' : List ℕ} {m w : ℕ}

theorem of_mem_pick : ∀ {L : List ℕ} {m F : ℕ}, F ∈ pick m L → ∃ i, ∃ hi : i < L.length, m.testBit i = true ∧ L[i] = F
  | [], _, _, k => absurd k List.not_mem_nil
  | G :: L, m, F, k => by
    have tail : F ∈ pick (m / 2) L → ∃ i, ∃ hi : i < (G :: L).length, m.testBit i = true ∧ (G :: L)[i] = F := fun k => by
      obtain ⟨i, hi, b, e⟩ := of_mem_pick k
      exact ⟨i + 1, Nat.succ_lt_succ hi, by rw [Nat.testBit_succ]; exact b, e⟩
    unfold pick at k
    cases q : Nat.beq (m % 2) 1 with
    | false => rw [q] at k; exact tail k
    | true =>
      rw [q] at k
      rcases List.mem_cons.mp k with rfl | k
      · exact ⟨0, Nat.succ_pos _, by rw [Nat.testBit_zero]; exact decide_eq_true (Nat.eq_of_beq_eq_true q), rfl⟩
      · exact tail k

/-- the maps with the numbers `m` are excluded: the same as a list -/
theorem Done.out (a : Done h c0 R m) : ∀ F ∈ Lines.pick m R, SOutL h c0 (mapL h F) := fun F hF => by
  obtain ⟨i, hi, b, rfl⟩ := of_mem_pick hF
  exact a i hi b

/-- the numbers of the excluded maps as one literal -/
theorem Done.to {m' : ℕ} (a : Done h c0 R m) (e : m = m') : Done h c0 R m' := e ▸ a

/-- every map of the register `R` has an end (`W`) or is excluded (`O`) -/
def Cover (R W O : List ℕ) : Prop := ∀ F ∈ R, F ∈ W ∨ F ∈ O

/-- the maps `W` have the numbers `w` in the register, the excluded maps the numbers `m`, and together these are all numbers -/
theorem Cover.of_masks {k : ℕ} (l : R.length = k) (e : m ||| w = 2 ^ k - 1) (ew : eqQ (pick w R) W = true) : Cover R W (pick m R) := fun F hF => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF
  have b : (m ||| w).testBit i = true := by rw [e, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (l ▸ hi)
  rw [Nat.testBit_or, Bool.or_eq_true] at b
  exact b.elim (fun b => Or.inr (mem_pick hi b)) fun b => Or.inl (eqQ_sound ew ▸ mem_pick hi b)

/-- a register without a map with an end -/
theorem Cover.none : Cover R [] R := fun _ hF => Or.inr hF

theorem Cover.append (a : Cover R W O) (b : Cover R' W' O') : Cover (R ++ R') (W ++ W') (O ++ O') := fun F hF =>
  (List.mem_append.mp hF).elim (fun k => (a F k).imp (List.mem_append_left _) (List.mem_append_left _)) fun k => (b F k).imp (List.mem_append_right _) (List.mem_append_right _)

/-- **The search in the form of the main theorems.** -/
theorem SSearchL.cover {P : Atlas N → Prop} (s : SSearchL h c0 P (R.map (mapL h))) (k : Cover R W O) : SSearchL h c0 P (W.map (mapL h) ++ O.map (mapL h)) := fun X T T' g hX H K => by
  obtain ⟨l, hl, r⟩ := s X T T' g hX H K
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hl
  exact ⟨_, (k F hF).elim (fun q => List.mem_append_left _ (List.mem_map_of_mem q)) fun q => List.mem_append_right _ (List.mem_map_of_mem q), r⟩
end Lines
end
#print axioms Lines.Done.out
#print axioms Lines.Cover.of_masks
#print axioms Lines.SSearchL.cover
