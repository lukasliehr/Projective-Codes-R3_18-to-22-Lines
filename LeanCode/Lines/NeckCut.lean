import Lines.Neck

/-! # Cut at the edges between the degrees `a` and `d`

`edge_split` (decisions-166): either a line of degree `a` has a neighbour of degree `d`; then one of the stars of the lines of degree `d` WITH A LETTER `a` occurs (`every` of Lines/Neck.lean gives all stars of the lines of
degree `d`, read from any neighbour). Or no line of degree `a` has a neighbour of degree `d` (`NoEdge`); then no star of degree `a` with a letter `d` occurs (`NoEdge.star`).
`front_split`: if every star of a line of degree `a` is in the list `A` or has a letter `d`, then a star of `A` occurs, or a star of degree `d` with a letter `a`. So the stars `A` can be searched first, and all others start at the
line of degree `d` under the assumption that no star of `A` occurs. Only words, no geometry, no computation. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Count.Neck
open Tammes Hull27 Hull27.Atlas Lines.Gen Lines.Price
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {a d : ℕ}

/-- no line of degree `a` has a neighbour of degree `d` -/
def NoEdge (T : Atlas N) (a d : ℕ) : Prop := ∀ v u, T.edge v u → (T.nbr v).card = a → d ∉ T.word v u

/-- a letter of a star is the degree of a neighbour -/
theorem letter (r : T.Regular) {v u : Fin N} (e : T.edge v u) {x : ℕ} (h : x ∈ T.word v u) : ∃ y, T.edge v y ∧ (T.nbr y).card = x := by
  unfold Atlas.word at h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
  exact ⟨T.ringAt v u i, ringAt_edge r e i, rfl⟩
/-- the star read from the neighbour `u` begins with the degree of `u` -/
theorem head_mem (r : T.Regular) {v u : Fin N} (e : T.edge v u) : (T.nbr u).card ∈ T.word v u := by
  unfold Atlas.word
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by have := r.degree v; omega), rfl⟩
theorem same_mem {W w : List ℕ} (s : same W w = true) (x : ℕ) : x ∈ W ↔ x ∈ w := by
  obtain ⟨k, -, s⟩ := List.any_eq_true.mp s
  rcases Bool.or_eq_true _ _ |>.mp s with e | e
  · rw [← beq_iff_eq.mp e]; exact List.mem_rotate.symm
  · rw [← beq_iff_eq.mp e, List.mem_rotate, List.mem_reverse]
/-- a line of degree `a` with a neighbour of degree `d`: a star of degree `d` with a letter `a` occurs -/
theorem hub_of (E : Quo T τ) {All : List (List ℕ)} (cov : ∀ v u, T.edge v u → (T.nbr v).card = d → ∃ W ∈ All, same W (T.word v u) = true) {v u : Fin N} (e : T.edge v u) (hv : (T.nbr v).card = a) (h : d ∈ T.word v u) :
    ∃ W ∈ All.filter fun W => W.contains a, Occ T W := by
  obtain ⟨y, ed, hy⟩ := letter E.reg e h
  obtain ⟨W, hW, s⟩ := cov y v (E.reg.rev ed) hy
  refine ⟨W, List.mem_filter.mpr ⟨hW, List.contains_iff_mem.mpr ((same_mem s a).mpr ?_)⟩, same_ok E (E.reg.rev ed) s⟩
  rw [← hv]; exact head_mem E.reg (E.reg.rev ed)
/-- **The cut at the edges `a` - `d`** -/
theorem edge_split (E : Quo T τ) {All : List (List ℕ)} (cov : ∀ v u, T.edge v u → (T.nbr v).card = d → ∃ W ∈ All, same W (T.word v u) = true) : (∃ W ∈ All.filter fun W => W.contains a, Occ T W) ∨ NoEdge T a d := by
  by_cases q : NoEdge T a d
  · exact Or.inr q
  unfold NoEdge at q
  push Not at q
  obtain ⟨v, u, e, hv, h⟩ := q
  exact Or.inl (hub_of E cov e hv h)
/-- then the stars of degree `a` with a letter `d` do not occur -/
theorem NoEdge.star (q : NoEdge T a d) {W : List ℕ} (l : W.length = a) (h : d ∈ W) : ¬ Occ T W := by
  rintro ⟨v, u, e, rfl⟩
  exact q v u e ((word_length v u).symm.trans l) h
/-- **Some stars of degree `a` first, then the stars of degree `d` with a letter `a`**: `Fs` is a cover by stars of the lines of degree `a`; each of them is in `A` or has a letter `d` -/
theorem front_split (E : Quo T τ) {All Fs A : List (List ℕ)} (cov : ∀ v u, T.edge v u → (T.nbr v).card = d → ∃ W ∈ All, same W (T.word v u) = true) (first : ∃ W ∈ Fs, Occ T W)
    (t : (Fs.all fun W => W.length == a && (A.contains W || W.contains d)) = true) : (∃ W ∈ A, Occ T W) ∨ ∃ W ∈ All.filter fun W => W.contains a, Occ T W := by
  obtain ⟨W, hW, o⟩ := first
  have t := List.all_eq_true.mp t W hW
  rw [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at t
  rcases t.2 with h | h
  · exact Or.inl ⟨W, h, o⟩
  · obtain ⟨v, u, e, rfl⟩ := o
    exact Or.inr (hub_of E cov e ((word_length v u).symm.trans t.1) h)

section
variable {n : ℕ} {h : N = n + n} [NeZero N] {c0 : ℝ} {Dm low c dg : ℕ} {qs : List ℕ} {All : List (List ℕ)}
/-- `edge_split` for the family `InF`; `ev` is the theorem `every` of a cover `L<n>.Hub..` -/
theorem cutF (h0 : 0 ≤ c0) (h2 : 1 ≤ 2 * c0 ^ 2) (ev : ∀ T, InF h c0 Dm low c dg qs T → ∀ v u, T.edge v u → (T.nbr v).card = d → ∃ W ∈ All, same W (T.word v u) = true) (a : ℕ) :
    ∀ T, InF h c0 Dm low c dg qs T → (∃ W ∈ All.filter fun W => W.contains a, Occ T W) ∨ NoEdge T a d := by
  intro T I
  have ev := ev T I
  obtain ⟨Y, R, g, H, s, K, q, hq, k⟩ := I
  exact edge_split ⟨H.reg, H.linked, H.map, H.anti.inv, H.not_tau h0 h2, fun e => H.not_both h0 h2 e⟩ ev
/-- `front_split` for the family `InF` -/
theorem frontF (h0 : 0 ≤ c0) (h2 : 1 ≤ 2 * c0 ^ 2) (ev : ∀ T, InF h c0 Dm low c dg qs T → ∀ v u, T.edge v u → (T.nbr v).card = d → ∃ W ∈ All, same W (T.word v u) = true) {Fs A : List (List ℕ)}
    (first : ∀ T, InF h c0 Dm low c dg qs T → ∃ W ∈ Fs, Occ T W) (t : (Fs.all fun W => W.length == a && (A.contains W || W.contains d)) = true) :
    ∀ T, InF h c0 Dm low c dg qs T → (∃ W ∈ A, Occ T W) ∨ ∃ W ∈ All.filter fun W => W.contains a, Occ T W := by
  intro T I
  have ev := ev T I
  have first := first T I
  obtain ⟨Y, R, g, H, s, K, q, hq, k⟩ := I
  exact front_split ⟨H.reg, H.linked, H.map, H.anti.inv, H.not_tau h0 h2, fun e => H.not_both h0 h2 e⟩ ev first t
end
end Lines.Count.Neck
end
#print axioms Lines.Count.Neck.edge_split
#print axioms Lines.Count.Neck.NoEdge.star
#print axioms Lines.Count.Neck.front_split
