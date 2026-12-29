import Lines.FamLev

/-! # Families that are parts of a case split

`DvR.searchPart`: some stars of an order are finished, the others are the list `R`: a triangulation in which a star of the order occurs is a map of the register, or a star of `R` occurs. `DvR.searchRest` is the case where the first stars are open.
`Some1.mono`: a longer list of stars. Used for the cut at the edge between a line of degree 4 and a line of the largest degree `d`: the stars of degree 4 with a letter `d` are finished first, then the remaining families may forbid them. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price Lines.Forbid
/-- every star of the order `Vs` is finished (its number is in `A`) or stands in the list `R` -/
def partOK (Vs : List (List ℕ)) (A : List ℕ) (R : List (List ℕ)) : Bool := (List.range Vs.length).all fun k => A.contains k || R.contains (Vs.getD k [])
theorem Some1.mono {N : ℕ} [NeZero N] {A B : List (List ℕ)} (s : (A.all fun W => B.contains W) = true) {T : Atlas N} : Some1 A T → Some1 B T := fun ⟨W, m, o⟩ => ⟨W, List.contains_iff_mem.mp (List.all_eq_true.mp s W m), o⟩
variable {N : ℕ} [NeZero N] {F : FamD} {h : N = F.n + F.n} {Is : Atlas N → Prop}
/-- **The finished stars of an order**: a map of the register, or one of the stars `R` occurs -/
theorem DvR.searchPart {Vs : List (List ℕ)} (X : FamOk F h Is Vs) {L A : List ℕ} {R : List (List ℕ)} (dis : ∀ w ∈ L, distinct 0 (dcode (full h (triQ N F.n w))) = true) (t : partOK Vs A R = true)
    (own : ∀ (k : ℕ) (W : List ℕ), k ∈ A → Vs[k]? = some W → DvR F (NoF (F := F) Is h) (· ∈ L) k (.st (root F.D F.Z F.G W))) {T : Atlas N} (I : Is T) (cov : Some1 Vs T) : OneOf h L T ∨ Some1 R T :=
  mixCov cov fun k W e o => by
    have z := List.all_eq_true.mp t k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp e).1)
    rw [List.getD_eq_getElem?_getD, e, Option.getD_some] at z
    rcases (Bool.or_eq_true ..).mp z with a | a
    · exact ((own k W (List.contains_iff_mem.mp a) e).star X dis I o).imp Or.inl id
    · exact Or.inl (Or.inr ⟨W, List.contains_iff_mem.mp a, o⟩)
/-- if the order contains a star for every possible choice of neighbours, one of its stars occurs -/
theorem some_start {Vs : List (List ℕ)} (X : FamOk F h Is Vs) (d0 : 0 < F.d) (full : (Vs.all fun W => W.all (· != 0)) = true) (st : startWords F.D F.ds Vs F.d F.Z F.G = true) {T : Atlas N} (I : Is T) : Some1 Vs T := by
  have x := X.ctx I (not_early_zero (Ws := Vs)) (M := 0) (len := 0) (G := True) (fun _ q => absurd q (Nat.not_lt_zero _)) fun _ q => absurd q (Nat.not_lt_zero _)
  obtain ⟨W, hW, v, u, ed, f1, f2⟩ := every_ok x.env x.start (X.root I) (startWords_ok d0 st)
  refine ⟨W, hW, v, u, ed, ?_⟩
  refine List.ext_getElem (by rw [word_length, f1]) fun j a b => ?_
  have z := List.all_eq_true.mp (List.all_eq_true.mp full _ hW) _ (List.getElem_mem b)
  have := (f2 j b).resolve_left (by rw [List.getD_eq_getElem _ _ b]; simpa using z)
  rw [List.getD_eq_getElem _ _ b] at this
  rw [this]; simp only [Atlas.word, List.getElem_map, List.getElem_range]
end Lines.Gen
end
#print axioms Lines.Gen.DvR.searchPart
#print axioms Lines.Gen.some_start
#print axioms Lines.Gen.Some1.mono
