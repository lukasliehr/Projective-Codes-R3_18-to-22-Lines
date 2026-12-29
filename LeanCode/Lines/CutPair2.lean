import Lines.CutPairF
import Lines.FamNoEdge

/-! # The join at a line of large degree with two cases

`cut_pair2`. A line of degree `d` exists; `Vs` are all rims of such lines. The stars of degree `a` with a letter `d` between the letters of a pair of `S` are finished (`As`), the rims `R1` are finished without a further assumption, and
the rims `R2`, which have no letter `a`, are finished in the case that no line of degree `a` touches a line of degree `d` (`Neck.NoEdge`, Lines/FamNoEdge.lean). If such an edge exists, the rim of its line of degree `d` has a letter `a`, so
it is not one of `R2`. `split2`: one walk through the cover; `R1` and `R2` stand in its order. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price Lines.Forbid Lines.Count
def eqW : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: v, y :: w => Nat.beq x y && eqW v w
  | _, _ => false
/-- each rim of the cover has a letter `a` between a pair of `S`, or it is the next one of `R1`, or it is the next one of `R2` and has no letter `a` -/
def split2 (a : ℕ) (S : List (ℕ × ℕ)) : List (List ℕ) → List (List ℕ) → List (List ℕ) → Bool
  | [], _, _ => true
  | W :: Vs, R1, R2 => bif hitF a S W then split2 a S Vs R1 R2 else
    match R1 with
    | [] => (match R2 with
      | [] => false
      | Y :: R2 => eqW Y W && (W.all fun x => !Nat.beq x a) && split2 a S Vs [] R2)
    | X :: R1' => bif eqW X W then split2 a S Vs R1' R2 else (match R2 with
      | [] => false
      | Y :: R2 => eqW Y W && (W.all fun x => !Nat.beq x a) && split2 a S Vs (X :: R1') R2)
theorem eqW_ok : ∀ {v w : List ℕ}, eqW v w = true → v = w
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: v, y :: w, h => by
    have h := (Bool.and_eq_true _ _).mp h
    rw [Nat.eq_of_beq_eq_true h.1, eqW_ok h.2]
theorem split2_ok {a : ℕ} {S : List (ℕ × ℕ)} : ∀ {Vs R1 R2 : List (List ℕ)}, split2 a S Vs R1 R2 = true → ∀ W ∈ Vs, hitF a S W = true ∨ W ∈ R1 ∨ W ∈ R2 ∧ a ∉ W
  | [], _, _, _, _, m => (List.not_mem_nil m).elim
  | V :: Vs, R1, R2, h, W, m => by
    have non : ∀ {W : List ℕ}, (W.all fun x => !Nat.beq x a) = true → a ∉ W := fun {W} t m => by
      have := List.all_eq_true.mp t a m
      rw [Nat.beq_refl] at this; exact Bool.noConfusion this
    unfold split2 at h
    cases e : hitF a S V
    · rw [e, cond_false] at h
      have tail : ∀ {Q1 Q2 : List (List ℕ)}, split2 a S Vs Q1 Q2 = true → (∀ w ∈ Q1, w ∈ R1) → (∀ w ∈ Q2, w ∈ R2) → W ∈ Vs → hitF a S W = true ∨ W ∈ R1 ∨ W ∈ R2 ∧ a ∉ W := fun t h1 h2 m =>
        (split2_ok t W m).imp id fun q => q.imp (h1 _) fun q => ⟨h2 _ q.1, q.2⟩
      split at h
      · split at h
        · exact Bool.noConfusion h
        · simp only [Bool.and_eq_true] at h
          rcases List.mem_cons.mp m with rfl | m
          · exact Or.inr (Or.inr ⟨by rw [eqW_ok h.1.1]; exact List.mem_cons_self, non h.1.2⟩)
          · exact tail h.2 (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q) m
      · rename_i X R1'
        cases e1 : eqW X V
        · rw [e1, cond_false] at h
          split at h
          · exact Bool.noConfusion h
          · simp only [Bool.and_eq_true] at h
            rcases List.mem_cons.mp m with rfl | m
            · exact Or.inr (Or.inr ⟨by rw [eqW_ok h.1.1]; exact List.mem_cons_self, non h.1.2⟩)
            · exact tail h.2 (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q) m
        · rw [e1, cond_true] at h
          rcases List.mem_cons.mp m with rfl | m
          · exact Or.inr (Or.inl (by rw [eqW_ok e1]; exact List.mem_cons_self))
          · exact tail h (fun _ q => List.mem_cons_of_mem _ q) (fun _ q => q) m
    · rw [e, cond_true] at h
      rcases List.mem_cons.mp m with rfl | m
      · exact Or.inl e
      · exact split2_ok h W m
variable {N : ℕ} {T : Atlas N}
/-- **The join**: `A`: what follows if a star of `As` occurs, `B`: if a rim of `R1` occurs, `C`: if no line of degree `a` touches a line of degree `d` and a rim of `R2` occurs -/
theorem cut_pair2 {ds : List ℕ} {a d : ℕ} {As Vs R1 R2 : List (List ℕ)} {S : List (ℕ × ℕ)} {A B C : Prop} {τ : Equiv.Perm (Fin N)} (E : Quo T τ) (cls : ∀ v, (T.nbr v).card ∈ ds) (len : (Vs.all fun W => W.length == d) = true)
    (ok : Neck.pairsOK ds a d As S = true) (sub : split2 a S Vs R1 R2 = true) (cov : ∃ W ∈ Vs, Occ T W) (every : ∀ v u, T.edge v u → (T.nbr v).card = d → ∃ W ∈ Vs, same W (T.word v u) = true)
    (ha : (∃ W ∈ As, Occ T W) → A) (hb : (∃ W ∈ R1, Occ T W) → B) (hc : Neck.NoEdge T a d → (∃ W ∈ R2, Occ T W) → C) : A ∨ B ∨ C := by
  have one : ∀ W ∈ Vs, Occ T W → hitF a S W = true → A := fun W m o h => ha <| by
    have l : W.length = d := beq_iff_eq.mp (List.all_eq_true.mp len W m)
    rcases Neck.pair_split (Rs := []) (All := [W]) E cls ⟨W, List.mem_singleton.mpr rfl, o⟩ (by simp [l]) ok (by simp [hitF_ok h]) with s | ⟨W, m, -⟩
    · exact s
    · exact absurd m List.not_mem_nil
  by_cases q : Neck.NoEdge T a d
  · obtain ⟨W, m, o⟩ := cov
    rcases split2_ok sub W m with h | h | h
    · exact Or.inl (one W m o h)
    · exact Or.inr (Or.inl (hb ⟨W, h, o⟩))
    · exact Or.inr (Or.inr (hc q ⟨W, h.1, o⟩))
  · rcases Neck.edge_split (a := a) E every with ⟨W, m, o⟩ | q'
    · obtain ⟨m, c⟩ := List.mem_filter.mp m
      rcases split2_ok sub W m with h | h | h
      · exact Or.inl (one W m o h)
      · exact Or.inr (Or.inl (hb ⟨W, h, o⟩))
      · exact absurd (List.contains_iff_mem.mp c) h.2
    · exact absurd q' q
end Lines.Gen
end
#print axioms Lines.Gen.cut_pair2
