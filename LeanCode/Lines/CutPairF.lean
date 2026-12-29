import Lines.NeckPair
import Lines.NeckCut
import Lines.FamCut

/-! # `cut_pair` with a fast test of the rims

`hitF a S W`: a letter `a` between two letters of a pair of `S`, by one walk along the rim (the rim is continued by its first two letters). `hitF_ok`: then `Neck.hit2` holds. `cut_pairF` is `cut_pair` with this test, for lists of many
thousand rims. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price Lines.Forbid Lines.Count
/-- the pair is in the list -/
def inS (S : List (ℕ × ℕ)) (p r : ℕ) : Bool := S.any fun s => Nat.beq s.1 p && Nat.beq s.2 r
/-- walk along the rim; `p`, `q` are the last two letters -/
def goF (a : ℕ) (S : List (ℕ × ℕ)) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => false
  | p, q, r :: l => (Nat.beq q a && inS S p r) || goF a S q r l
def hitF (a : ℕ) (S : List (ℕ × ℕ)) : List ℕ → Bool
  | x :: y :: l => goF a S x y (l ++ [x, y])
  | _ => false
theorem inS_ok {S : List (ℕ × ℕ)} {p r : ℕ} (h : inS S p r = true) : S.contains (p, r) = true := by
  obtain ⟨s, m, h⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
  exact List.contains_iff_mem.mpr (by rw [← h.1, ← h.2]; exact m)
theorem goF_ok {a : ℕ} {S : List (ℕ × ℕ)} : ∀ (l : List ℕ) (p q : ℕ), goF a S p q l = true → ∃ i < l.length, (p :: q :: l).getD (i + 1) 0 = a ∧ S.contains ((p :: q :: l).getD i 0, (p :: q :: l).getD (i + 2) 0) = true
  | [], _, _, h => Bool.noConfusion h
  | r :: l, p, q, h => by
    rcases (Bool.or_eq_true ..).mp h with h | h
    · rw [Bool.and_eq_true, Nat.beq_eq] at h
      exact ⟨0, Nat.succ_pos _, h.1, inS_ok h.2⟩
    · obtain ⟨i, hi, e, c⟩ := goF_ok l q r h
      exact ⟨i + 1, Nat.succ_lt_succ hi, e, c⟩
theorem lett_wrap (x y : ℕ) (l : List ℕ) {k : ℕ} (h : k < l.length + 4) : (x :: y :: (l ++ [x, y])).getD k 0 = Neck.lett (x :: y :: l) k := by
  unfold Neck.lett
  have e : x :: y :: (l ++ [x, y]) = (x :: y :: l) ++ [x, y] := rfl
  have n : (x :: y :: l).length = l.length + 2 := rfl
  rcases lt_or_ge k (l.length + 2) with c | c
  · rw [e, Nat.mod_eq_of_lt (by rw [n]; exact c), List.getD_append _ _ _ _ (by rw [n]; exact c)]
  · obtain rfl | rfl : k = l.length + 2 ∨ k = l.length + 3 := by omega
    · rw [e, List.getD_append_right _ _ _ _ (by rw [n]), n, Nat.sub_self, Nat.mod_self]; rfl
    · rw [e, List.getD_append_right _ _ _ _ (by rw [n]; omega), n, show l.length + 3 - (l.length + 2) = 1 by omega, show l.length + 3 = 1 + (l.length + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; rfl
theorem hitF_ok {a : ℕ} {S : List (ℕ × ℕ)} : ∀ {W : List ℕ}, hitF a S W = true → Neck.hit2 a S W = true
  | [], h => Bool.noConfusion h
  | [_], h => Bool.noConfusion h
  | x :: y :: l, h => by
    obtain ⟨i, hi, e, c⟩ := goF_ok _ _ _ h
    rw [List.length_append] at hi
    have hi : i < l.length + 2 := hi
    rw [lett_wrap x y l (by omega)] at e
    rw [lett_wrap x y l (by omega), lett_wrap x y l (by omega)] at c
    exact List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, by rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨e, c⟩⟩
variable {N : ℕ} {T : Atlas N}
/-- **The join**, with the fast test: `A`: what follows if a star of `As` occurs, `B`: what follows if a rim of `Rs` occurs -/
theorem cut_pairF {ds : List ℕ} {a d : ℕ} {As Vs Rs : List (List ℕ)} {S : List (ℕ × ℕ)} {A B : Prop} {τ : Equiv.Perm (Fin N)} (E : Quo T τ) (cls : ∀ v, (T.nbr v).card ∈ ds) (len : (Vs.all fun W => W.length == d) = true)
    (ok : Neck.pairsOK ds a d As S = true) (sub : ((Vs.filter fun W => !hitF a S W) == Rs) = true) (cov : ∃ W ∈ Vs, Occ T W) (ha : (∃ W ∈ As, Occ T W) → A) (hb : (∃ W ∈ Rs, Occ T W) → B) : A ∨ B := by
  refine (Neck.pair_split (Rs := Rs) E cls cov len ok (List.all_eq_true.mpr fun W m => ?_)).imp ha hb
  cases h : hitF a S W
  · rw [Bool.or_eq_true, List.contains_iff_mem, ← eq_of_beq sub]
    exact Or.inl (List.mem_filter.mpr ⟨m, by rw [h]; rfl⟩)
  · rw [hitF_ok h, Bool.or_true]
end Lines.Gen
end
#print axioms Lines.Gen.cut_pairF
