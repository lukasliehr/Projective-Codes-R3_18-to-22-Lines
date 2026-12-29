import Lines.ForbidLK
import Lines.ForbidB

/-! # Small forbidden maps: the local table of a batch -/

noncomputable section
open scoped Classical
namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)}
/-- the small maps of all blocks of the list do not occur -/
def Src (T : Atlas N) (τ : Equiv.Perm (Fin N)) (S : List (ℕ × ℕ × List ℕ)) : Prop := ∀ e ∈ S, Part T τ e.1 0 e.2.1
theorem Src.nil : Src T τ [] := fun _ h => absurd h List.not_mem_nil
theorem Src.cons {Q n : ℕ} {ps : List ℕ} {S : List (ℕ × ℕ × List ℕ)} (h : Part T τ Q 0 n) (hs : Src T τ S) : Src T τ ((Q, n, ps) :: S) := fun e he => by
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hs e he
theorem getF_ok {P Q n : ℕ} (h : Part T τ Q 0 n) : ∀ {ps : List ℕ}, getF P Q n ps = true → ∀ p ∈ ps, None T τ (patAt P (p >>> 6))
  | [], _, _, hp => absurd hp List.not_mem_nil
  | x :: ps, ok, p, hp => by
    obtain ⟨h1, h2⟩ := and2_iff.mp ok
    obtain ⟨h3, h4⟩ := and2_iff.mp h1
    rcases List.mem_cons.mp hp with rfl | hp
    · have k := beq_iff.mp h4
      show None T τ (patK (codeK P (p >>> 6)))
      rw [show codeK P (p >>> 6) = codeK Q (Nat.land p 63) from k]
      exact h _ (Nat.zero_le _) (blt_iff.mp h3)
    · exact getF_ok h h2 p hp
theorem mskF_bit {j : ℕ} : ∀ {ps : List ℕ} {M : ℕ}, (mskF ps M).testBit j = true → M.testBit j = true ∨ ∃ p ∈ ps, p >>> 6 = j
  | [], _, h => .inl h
  | x :: ps, M, h => by
    rcases mskF_bit (ps := ps) (M := Nat.lor M (Nat.shiftLeft 1 (Nat.shiftRight x 6))) h with k | ⟨p, hp, k⟩
    · rw [shl, one_mul] at k
      have k : (M ||| 2 ^ (x >>> 6)).testBit j = true := k
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at k
      rcases k with k | k
      · exact .inl k
      · exact .inr ⟨x, List.mem_cons_self, k⟩
    · exact .inr ⟨p, List.mem_cons_of_mem _ hp, k⟩
theorem srcF_ok {P len : ℕ} : ∀ {S : List (ℕ × ℕ × List ℕ)} {M : ℕ}, Src T τ S → srcF P len S M = true → ∀ j < len, M.testBit j = true ∨ None T τ (patAt P j)
  | [], M, _, h, j, hj => by
    have h : M + 1 = Nat.shiftLeft 1 len := beq_iff.mp h
    rw [shl, one_mul] at h
    left
    rw [show M = 2 ^ len - 1 by omega, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  | e :: S, M, hs, h, j, hj => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    rcases srcF_ok (S := S) (fun q hq => hs q (List.mem_cons_of_mem _ hq)) h2 j hj with k | k
    · rcases mskF_bit k with k | ⟨p, hp, k⟩
      · exact .inl k
      · exact .inr (k ▸ getF_ok (hs e List.mem_cons_self) h1 p hp)
    · exact .inr k
/-- **The local table**: none of its small maps occurs. -/
theorem Src.tab {P len : ℕ} {S : List (ℕ × ℕ × List ℕ)} (hs : Src T τ S) (h : srcF P len S 0 = true) : ∀ j < len, None T τ (patAt P j) := fun j hj =>
  (srcF_ok hs h j hj).resolve_left (by rw [Nat.zero_testBit]; exact Bool.false_ne_true)
end Lines.Forbid
end
#print axioms Lines.Forbid.Src.tab
