import Lines.FamR

/-! # A family with a covering list of root stars

`DvR.search` (Lines/FamR.lean) needs a finished unit for EVERY possible star around a line of the root degree (`startWords`). Here the list `Ws` may be shorter: it is enough that every triangulation of the family
has at least one of the stars `Ws` (`cov`, for example from a count of the stars against the numbers of the edges and triangles). `Ws` is again an order: below the star number `r` the stars before it are forbidden. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price Lines.Forbid
variable {N n : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)}
/-- **The start stars of a covering list, in this order** -/
theorem famCov {h : N = n + n} [NeZero N] {C : Cls} {M len Z0 G0 : ℕ} {G : Prop} {Wl : List (List ℕ)} (x : Ctx h T C (fun _ => 0) M len Z0 G0 G) (cov : ∃ W ∈ Wl, Occ T W)
    (w : ∀ (i : ℕ) (W : List ℕ), Wl[i]? = some W → Fd h T C.D (G ∨ Early Wl i T) (root C.D Z0 G0 W)) : G := by
  classical
  have ex : ∃ i : ℕ, ∃ W, Wl[i]? = some W ∧ Occ T W := by
    obtain ⟨W, hW, o⟩ := cov
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hW
    exact ⟨i, _, List.getElem?_eq_getElem hi, o⟩
  obtain ⟨W, hW, v, u, ed, o⟩ := Nat.find_spec ex
  have f : FitW T v u W := ⟨by rw [← o, word_length], fun j hj => Or.inr (by subst o; rw [List.getD_eq_getElem _ _ hj]; simp only [Atlas.word, List.getElem_map, List.getElem_range])⟩
  rcases w _ W hW (root_ok x.env x.start ed f) with g | ⟨j, hj, W', a, b⟩
  · exact g
  · exact (Nat.find_min ex hj ⟨W', a, b⟩).elim

variable [NeZero N] {F : FamD} {h : N = F.n + F.n} {Is : Atlas N → Prop} {Ws : List (List ℕ)}
/-- **The result of a family with a covering list of root stars**: every triangulation is one of the maps `L` -/
theorem DvR.searchCov (X : FamOk F h Is Ws) {L : List ℕ} (dis : ∀ w ∈ L, distinct 0 (dcode (full h (triQ N F.n w))) = true) (cov : ∀ T, Is T → ∃ W ∈ Ws, Occ T W)
    (all : ∀ (r : ℕ) (W : List ℕ), Ws[r]? = some W → DvR F (NoF (F := F) Is h) (· ∈ L) r (.st (root F.D F.Z F.G W))) {T : Atlas N} (I : Is T) : OneOf h L T :=
  famCov (X.ctx I (not_early_zero (Ws := Ws)) (M := 0) (len := 0) (fun _ q => absurd q (Nat.not_lt_zero _)) fun _ q => absurd q (Nat.not_lt_zero _)) (cov T I)
    fun r W e => (all r W e).sound X (fun _ no => no) (fun w hw => ⟨dis w hw, fun _ _ σ a b => ⟨w, hw, σ, a, b⟩⟩) T I
end Lines.Gen
end
#print axioms Lines.Gen.DvR.searchCov
