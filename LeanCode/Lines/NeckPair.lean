import Lines.NeckCut

/-! # Cut at the edges between the degrees `a` and `d`, by the two neighbours on the rim

A line `y` of degree `a` on the rim of a line `v` of degree `d` stands between two lines of the rim, of degrees `p` and `q`. Read from `v`, the star of `y` is `d, p, .., q`. So the stars of degree `a` with a letter `d` fall into
classes, one for each pair `p`, `q`. If all stars of the classes `S` are finished (they are in `A`), then only the rims are left in which NO line of degree `a` stands between two degrees of a pair of `S`: `pair_split`.
With `S` = all pairs this is `front_split` of Lines/NeckCut.lean. Only words, no geometry. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Count.Neck
open Tammes Hull27 Hull27.Atlas Lines.Gen Lines.Price
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {a d : ℕ}

theorem ringAt_mod (r : T.Regular) {v u : Fin N} (e : T.edge v u) (i : ℕ) : T.ringAt v u (i % (T.nbr v).card) = T.ringAt v u i := by
  unfold Atlas.ringAt
  rw [← ring_period r e]
  exact Function.iterate_mod_minimalPeriod_eq
/-- the letter number `i`, counted around the star -/
def lett (w : List ℕ) (i : ℕ) : ℕ := w.getD (i % w.length) 0
theorem lett_word (r : T.Regular) {v u : Fin N} (e : T.edge v u) (i : ℕ) : lett (T.word v u) i = (T.nbr (T.ringAt v u i)).card := by
  have p : 0 < (T.nbr v).card := by have := r.degree v; omega
  have h : i % (T.nbr v).card < (T.word v u).length := by rw [word_length]; exact Nat.mod_lt _ p
  unfold lett
  rw [word_length, List.getD_eq_getElem _ _ h]
  simp only [Atlas.word, List.getElem_map, List.getElem_range]
  rw [ringAt_mod r e]
/-- the star of the line number `j + 1` of the rim, read from the centre: the first letter after the centre is the line before it, the last letter is the line after it -/
theorem star_of_rim (r : T.Regular) {v u : Fin N} (e : T.edge v u) (j : ℕ) :
    lett (T.word (T.ringAt v u (j + 1)) v) 0 = (T.nbr v).card ∧ lett (T.word (T.ringAt v u (j + 1)) v) 1 = (T.nbr (T.ringAt v u j)).card ∧
      lett (T.word (T.ringAt v u (j + 1)) v) ((T.nbr (T.ringAt v u (j + 1))).card - 1) = (T.nbr (T.ringAt v u (j + 2))).card := by
  have ed := r.rev (ringAt_edge r e (j + 1))
  have t1 := r.corner (r.rev (ringAt_edge r e j))
  rw [← ringAt_succ] at t1
  have t2 := r.corner (r.rev (ringAt_edge r e (j + 1)))
  rw [← ringAt_succ] at t2
  refine ⟨by rw [lett_word r ed]; rfl, ?_, ?_⟩
  · rw [lett_word r ed, ringAt_succ, ringAt_zero, t1.b.next]
  · rw [lett_word r ed]
    have p : 0 < (T.nbr (T.ringAt v u (j + 1))).card := by have := r.degree (T.ringAt v u (j + 1)); omega
    have h := ringAt_add_card r ed 0
    rw [Nat.zero_add, ringAt_zero] at h
    rw [show (T.nbr (T.ringAt v u (j + 1))).card = ((T.nbr (T.ringAt v u (j + 1))).card - 1) + 1 by omega, ringAt_succ] at h
    have k := t2.c.next
    rw [r.inj (r.rev (ringAt_edge r ed _)) t2.c.edge (h.trans k.symm)]
/-- the words of length `n` with letters of `ds` -/
def tup (ds : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (tup ds n).flatMap fun w => ds.map fun x => x :: w
theorem tup_mem {ds : List ℕ} : ∀ {n : ℕ} {w : List ℕ}, w.length = n → (∀ x ∈ w, x ∈ ds) → w ∈ tup ds n
  | 0, w, h, _ => by rw [List.length_eq_zero_iff.mp h]; exact List.mem_singleton.mpr rfl
  | n + 1, [], h, _ => by simp at h
  | n + 1, x :: w, h, l => List.mem_flatMap.mpr ⟨w, tup_mem (by simpa using h) fun y hy => l y (List.mem_cons_of_mem _ hy), List.mem_map.mpr ⟨x, l x (List.mem_cons_self ..), rfl⟩⟩
/-- every star `d, p, .., q` of degree `a` with letters of `ds` is in `A`, up to rotation and reflection, for the pairs of `S` -/
def pairsOK (ds : List ℕ) (a d : ℕ) (A : List (List ℕ)) (S : List (ℕ × ℕ)) : Bool :=
  decide (2 < a) && S.all fun p => (tup ds (a - 3)).all fun z => A.any fun W => same W (d :: p.1 :: (z ++ [p.2]))
/-- the rim `W` has a letter `a` between two letters of a pair of `S` -/
def hit2 (a : ℕ) (S : List (ℕ × ℕ)) (W : List ℕ) : Bool := (List.range W.length).any fun j => lett W (j + 1) == a && S.contains (lett W j, lett W (j + 2))
/-- a list by its letters: the first two, the middle, the last -/
theorem split_word {w : List ℕ} {ds : List ℕ} (a2 : 2 < a) (wl : w.length = a) (hl : ∀ x ∈ w, x ∈ ds) : ∃ z ∈ tup ds (a - 3), w = lett w 0 :: lett w 1 :: (z ++ [lett w (a - 1)]) := by
  match w, wl, hl with
  | [], wl, _ => simp at wl; omega
  | [_], wl, _ => simp at wl; omega
  | x :: p :: rest, wl, hl =>
    have rl : rest.length = a - 2 := by simp at wl; omega
    have ne : rest ≠ [] := by rintro rfl; simp at rl; omega
    refine ⟨rest.dropLast, tup_mem (by rw [List.length_dropLast, rl]; omega) fun y hy => hl y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_mem_dropLast hy))), ?_⟩
    have e2 : lett (x :: p :: rest) (a - 1) = rest.getLast ne := by
      unfold lett
      rw [Nat.mod_eq_of_lt (by rw [wl]; omega), List.getD_eq_getElem _ _ (by rw [wl]; omega), List.getLast_eq_getElem]
      have : a - 1 = (rest.length - 1) + 1 + 1 := by omega
      simp only [this, List.getElem_cons_succ]
    have e0 : lett (x :: p :: rest) 0 = x := by unfold lett; rw [Nat.zero_mod]; rfl
    have e1 : lett (x :: p :: rest) 1 = p := by unfold lett; rw [Nat.mod_eq_of_lt (by rw [wl]; omega)]; rfl
    rw [e0, e1, e2, List.dropLast_append_getLast ne]

/-- **The cut by the two neighbours on the rim**: `All` is a cover by the stars of the lines of degree `d`; each rim is left (in `Rs`), or it has a letter `a` in a pair of `S`; then one of the stars `A` occurs -/
theorem pair_split (E : Quo T τ) {ds : List ℕ} (letters : ∀ v, (T.nbr v).card ∈ ds) {All Rs A : List (List ℕ)} {S : List (ℕ × ℕ)} (cov : ∃ W ∈ All, Occ T W) (len : (All.all fun W => W.length == d) = true)
    (ok : pairsOK ds a d A S = true) (t : (All.all fun W => Rs.contains W || hit2 a S W) = true) : (∃ W ∈ A, Occ T W) ∨ ∃ W ∈ Rs, Occ T W := by
  obtain ⟨W, hW, o⟩ := cov
  have r := E.reg
  have l := beq_iff_eq.mp (List.all_eq_true.mp len W hW)
  rcases Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp t W hW) with h | h
  · exact Or.inr ⟨W, List.contains_iff_mem.mp h, o⟩
  left
  obtain ⟨v, u, e, rfl⟩ := o
  obtain ⟨j, -, h⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, lett_word r e, lett_word r e, lett_word r e] at h
  obtain ⟨ha, hS⟩ := h
  obtain ⟨s0, s1, s2⟩ := star_of_rim r e j
  have ed := r.rev (ringAt_edge r e (j + 1))
  unfold pairsOK at ok
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨a2, ok⟩ := ok
  have ok := List.all_eq_true.mp ok _ hS
  rw [word_length] at l
  obtain ⟨z, hz, q⟩ := split_word (ds := ds) a2 ((word_length _ v).trans ha) fun x hx => by
    obtain ⟨y, -, hy⟩ := letter r ed hx
    rw [← hy]; exact letters y
  rw [ha] at s2
  rw [s0, s1, s2, l] at q
  obtain ⟨W', hW', s⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok z hz)
  exact ⟨W', hW', same_ok E ed (by rw [q]; exact s)⟩

section
variable {n : ℕ} {h : N = n + n} [NeZero N] {c0 : ℝ} {Dm low c dg : ℕ} {qs : List ℕ} {All : List (List ℕ)}
/-- `pair_split` for the family `InF` -/
theorem pairF (h0 : 0 ≤ c0) (h2 : 1 ≤ 2 * c0 ^ 2) (cov : ∀ T, InF h c0 Dm low c dg qs T → ∃ W ∈ All, Occ T W) {ds : List ℕ} {Rs A : List (List ℕ)} {S : List (ℕ × ℕ)} (dsOK : ((List.range c).all fun i => ds.contains (dgr dg i)) = true)
    (len : (All.all fun W => W.length == d) = true) (ok : pairsOK ds a d A S = true) (t : (All.all fun W => Rs.contains W || hit2 a S W) = true) :
    ∀ T, InF h c0 Dm low c dg qs T → (∃ W ∈ A, Occ T W) ∨ ∃ W ∈ Rs, Occ T W := by
  intro T I
  have cov := cov T I
  obtain ⟨Y, R, g, H, s, K, q, hq, k⟩ := I
  refine pair_split ⟨H.reg, H.linked, H.map, H.anti.inv, H.not_tau h0 h2, fun e => H.not_both h0 h2 e⟩ (fun v => ?_) cov len ok t
  obtain ⟨i, hi, e⟩ := k.1 v
  rw [e]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp dsOK i (List.mem_range.mpr hi))
end
end Lines.Count.Neck
end
#print axioms Lines.Count.Neck.pair_split
#print axioms Lines.Count.Neck.pairF
