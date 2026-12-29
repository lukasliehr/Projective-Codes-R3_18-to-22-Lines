import Lines.FamCov

/-! # A family in groups of lists of degrees, with root stars that are finished for all lists

A family `Is` (root stars `Ws`, search `F`) is divided into groups `Js`, each with its own classes, prices, order `Vs` and search `G`. A root star that is finished for ALL lists need not be searched again in a group.
ITS RESULT IS CONDITIONAL: star number `i` is finished if the stars before it in the OLD order do not occur. Hence it may stand at the place `k` of the order `Vs` only if every star before `i` in `Ws` stands before `k` in `Vs`,
or has a degree that the group does not have (`moveOK`; otherwise the argument would be a circle). `DvR.searchMix`: every star of `Vs` is finished in the group or taken over in this way; then every triangulation
of the group that has one of the stars `Vs` is a map of the first or of the second register. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price Lines.Forbid

/-- the star has a degree that is not in `ds` -/
def alien (ds W : List ℕ) : Bool := W.any fun d => !ds.contains d
/-- every star before the number `i` of the old order `Ws` stands before the place `k` of `Vs`, or has a degree outside of `ds` -/
def moveOK (ds : List ℕ) (Ws Vs : List (List ℕ)) (i k : ℕ) : Bool := (Ws.take i).all fun W => (Vs.take k).contains W || alien ds W
/-- every place of `Vs` is one of the places `B` (finished in the group), or its star is one of the numbers `A` of the old order and may be taken over -/
def mixOK (ds : List ℕ) (Ws Vs : List (List ℕ)) (A B : List ℕ) : Bool :=
  (List.range Vs.length).all fun k => B.contains k || A.any fun i => (Ws[i]? == Vs[k]?) && moveOK ds Ws Vs i k
/-- every star of the cover `Cs` is a star of `Vs`, or has a degree outside of `ds` -/
def covOK (ds : List ℕ) (Cs Vs : List (List ℕ)) : Bool := Cs.all fun W => Vs.contains W || alien ds W

section
variable {N n : ℕ} {T : Atlas N}
theorem alien_ok {ds W : List ℕ} (d : ∀ v, (T.nbr v).card ∈ ds) (a : alien ds W = true) : ¬ Occ T W := by
  rintro ⟨v, u, -, rfl⟩
  obtain ⟨x, hx, no⟩ := List.any_eq_true.mp a
  simp only [Atlas.word, List.mem_map] at hx
  obtain ⟨i, -, rfl⟩ := hx
  rw [List.contains_iff_mem.mpr (d _)] at no
  exact absurd no (by decide)
theorem cov_of {ds : List ℕ} {Cs Vs : List (List ℕ)} (d : ∀ v, (T.nbr v).card ∈ ds) (t : covOK ds Cs Vs = true) (c : ∃ W ∈ Cs, Occ T W) : ∃ W ∈ Vs, Occ T W := by
  obtain ⟨W, hW, o⟩ := c
  rcases Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp t W hW) with m | a
  · exact ⟨W, List.contains_iff_mem.mp m, o⟩
  · exact (alien_ok d a o).elim
theorem Early.move {ds : List ℕ} {Ws Vs : List (List ℕ)} {i k : ℕ} (d : ∀ v, (T.nbr v).card ∈ ds) (t : moveOK ds Ws Vs i k = true) : Early Ws i T → Early Vs k T := by
  rintro ⟨j, hj, W, e, o⟩
  have m : W ∈ Ws.take i := List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_take_of_lt hj, e]⟩
  rcases Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp t W m) with q | a
  · obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp (List.contains_iff_mem.mp q)
    have lk : l < k := by
      by_contra no
      rw [List.getElem?_take_eq_none (not_lt.mp no)] at hl
      cases hl
    exact ⟨l, lk, W, by rwa [List.getElem?_take_of_lt lk] at hl, o⟩
  · exact (alien_ok d a o).elim
/-- the first star of the order that occurs -/
theorem mixCov {G : Prop} {Vs : List (List ℕ)} (cov : ∃ W ∈ Vs, Occ T W) (w : ∀ (k : ℕ) (W : List ℕ), Vs[k]? = some W → Occ T W → G ∨ Early Vs k T) : G := by
  classical
  have ex : ∃ i : ℕ, ∃ W, Vs[i]? = some W ∧ Occ T W := by
    obtain ⟨W, hW, o⟩ := cov
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hW
    exact ⟨i, W, hi, o⟩
  obtain ⟨W, hW, o⟩ := Nat.find_spec ex
  rcases w _ W hW o with g | ⟨j, hj, W', a, b⟩
  · exact g
  · exact (Nat.find_min ex hj ⟨W', a, b⟩).elim
end

variable {N : ℕ} [NeZero N] {F G : FamD} {h : N = F.n + F.n} {h' : N = G.n + G.n} {Is Js : Atlas N → Prop} {Ws Vs : List (List ℕ)}
theorem FamOk.degs (X : FamOk F h Is Ws) {T : Atlas N} (I : Is T) : ∀ v, (T.nbr v).card ∈ F.ds :=
  (X.ctx I (not_early_zero (Ws := Ws)) (M := 0) (len := 0) (G := True) (fun _ q => absurd q (Nat.not_lt_zero _)) fun _ q => absurd q (Nat.not_lt_zero _)).env.deg
/-- **The meaning of a finished root star**: if it occurs, the triangulation is a map of the register or has a star with a smaller number -/
theorem DvR.star (X : FamOk F h Is Ws) {L : List ℕ} (dis : ∀ w ∈ L, distinct 0 (dcode (full h (triQ N F.n w))) = true) {r : ℕ} {W : List ℕ}
    (d : DvR F (NoF (F := F) Is h) (· ∈ L) r (.st (root F.D F.Z F.G W))) {T : Atlas N} (I : Is T) (o : Occ T W) : OneOf h L T ∨ Early Ws r T := by
  obtain ⟨v, u, ed, o⟩ := o
  have x := X.ctx I (not_early_zero (Ws := Ws)) (M := 0) (len := 0) (G := True) (fun _ q => absurd q (Nat.not_lt_zero _)) fun _ q => absurd q (Nat.not_lt_zero _)
  have f : FitW T v u W := ⟨by rw [← o, word_length], fun j hj => Or.inr (by subst o; rw [List.getD_eq_getElem _ _ hj]; simp only [Atlas.word, List.getElem_map, List.getElem_range])⟩
  exact d.sound X (Goal := OneOf h L) (fun _ no => no) (fun w hw => ⟨dis w hw, fun _ _ σ a b => ⟨w, hw, σ, a, b⟩⟩) T I (root_ok x.env x.start ed f)
/-- **The result of a group of lists, with root stars that are finished for the whole family** -/
theorem DvR.searchMix (X : FamOk F h Is Ws) (Y : FamOk G h' Js Vs) {L K A B : List ℕ} (disL : ∀ w ∈ L, distinct 0 (dcode (full h (triQ N F.n w))) = true)
    (disK : ∀ w ∈ K, distinct 0 (dcode (full h' (triQ N G.n w))) = true) (t : mixOK G.ds Ws Vs A B = true)
    (old : ∀ (i : ℕ) (W : List ℕ), i ∈ A → Ws[i]? = some W → DvR F (NoF (F := F) Is h) (· ∈ L) i (.st (root F.D F.Z F.G W)))
    (own : ∀ (k : ℕ) (W : List ℕ), k ∈ B → Vs[k]? = some W → DvR G (NoF (F := G) Js h') (· ∈ K) k (.st (root G.D G.Z G.G W)))
    {T : Atlas N} (I : Is T) (J : Js T) (cov : ∃ W ∈ Vs, Occ T W) : OneOf h L T ∨ OneOf h' K T :=
  mixCov cov fun k W e o => by
    have hk : k < Vs.length := by by_contra no; rw [List.getElem?_eq_none (not_lt.mp no)] at e; cases e
    rcases Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp t k (List.mem_range.mpr hk)) with b | a
    · exact ((own k W (List.contains_iff_mem.mp b) e).star Y disK J o).imp Or.inr id
    · obtain ⟨i, hi, q⟩ := List.any_eq_true.mp a
      rw [Bool.and_eq_true, beq_iff_eq, e] at q
      exact ((old i W hi q.1).star X disL I o).imp Or.inl (Early.move (Y.degs J) q.2)
/-- **The result of a family that starts at a line of a large degree with its whole rim given.** The rims `Ws` in front are ordered as before (there may be none, or a few cheap ones); all other rims `Rs` are independent of each other:
each of them is finished under the assumption only that the rims `Ws` do not occur. So the dictionary does not grow with the number of rims, and every finished state serves for all rims `Rs`. -/
theorem DvR.searchHub (X : FamOk F h Is Ws) {L : List ℕ} {Rs : List (List ℕ)} (dis : ∀ w ∈ L, distinct 0 (dcode (full h (triQ N F.n w))) = true)
    (front : ∀ (r : ℕ) (W : List ℕ), Ws[r]? = some W → DvR F (NoF (F := F) Is h) (· ∈ L) r (.st (root F.D F.Z F.G W)))
    (rest : ∀ W ∈ Rs, DvR F (NoF (F := F) Is h) (· ∈ L) Ws.length (.st (root F.D F.Z F.G W))) {T : Atlas N} (I : Is T) (cov : ∃ W ∈ Ws ++ Rs, Occ T W) : OneOf h L T := by
  by_cases q : ∃ W ∈ Ws, Occ T W
  · exact mixCov q fun k W e o => (front k W e).star X dis I o
  · obtain ⟨W, hW, o⟩ := cov
    rcases List.mem_append.mp hW with m | m
    · exact (q ⟨W, m, o⟩).elim
    · exact ((rest W m).star X dis I o).resolve_right fun ⟨_, _, W', e, o'⟩ => q ⟨W', List.mem_of_getElem? e, o'⟩
/-- all rims are independent of each other: the order is empty -/
theorem DvR.searchFree (X : FamOk F h Is []) {L : List ℕ} {Rs : List (List ℕ)} (dis : ∀ w ∈ L, distinct 0 (dcode (full h (triQ N F.n w))) = true)
    (all : ∀ W ∈ Rs, DvR F (NoF (F := F) Is h) (· ∈ L) 0 (.st (root F.D F.Z F.G W))) {T : Atlas N} (I : Is T) (cov : ∃ W ∈ Rs, Occ T W) : OneOf h L T :=
  DvR.searchHub (Ws := []) X dis (fun _ _ e => by cases e) all I cov
omit [NeZero N] in
/-- a small map that does not occur in the family does not occur in a part of it -/
theorem NoF.mono (s : ∀ T, Js T → Is T) {w : ℕ} (no : NoF (F := F) Is h w) : NoF (F := F) Js h w := fun T J => no T (s T J)
end Lines.Gen
end
#print axioms Lines.Gen.DvR.searchMix
#print axioms Lines.Gen.DvR.searchFree
#print axioms Lines.Gen.cov_of
