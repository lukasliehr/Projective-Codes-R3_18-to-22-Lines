import Lines.CertPairEnd
import Lines.Goal18

/-! # Many sets of excluded triangulations together

`Done L m`: the triangulations of the register `L` whose numbers are the bits of `m` are excluded. A set of certificates gives its numbers as a bit mask (`Done.pick`, one comparison for each map of the set), the sets are
joined (`Done.or`), and all bits together are the whole register (`Done.all`). The numerals of the maps are never compared pairwise: they agree in the last 64 bits, and the kernel would be slow with many pairs. -/

noncomputable section
namespace Lines
open Tammes Hull27 Lines.Pair
variable {n N : ℕ} [NeZero N] {h : N = n + n} {c0 : ℝ} {L A : List ℕ} {m m' : ℕ}

/-- the elements of the list whose numbers are bits of `m` -/
def pick : ℕ → List ℕ → List ℕ
  | _, [] => []
  | m, F :: L => bif Nat.beq (m % 2) 1 then F :: pick (m / 2) L else pick (m / 2) L
def eqQ : List ℕ → List ℕ → Bool
  | [], [] => true
  | F :: L, G :: M => bif Nat.beq F G then eqQ L M else false
  | _, _ => false

theorem eqQ_sound : ∀ {L M : List ℕ}, eqQ L M = true → L = M
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h Bool.false_ne_true
  | _ :: _, [], h => absurd h Bool.false_ne_true
  | F :: L, G :: M, h => by
    unfold eqQ at h
    cases e : Nat.beq F G with
    | false => rw [e] at h; exact absurd h Bool.false_ne_true
    | true => rw [e] at h; rw [Nat.eq_of_beq_eq_true e, eqQ_sound (L := L) (M := M) h]

theorem mem_pick : ∀ {L : List ℕ} {m i : ℕ} (hi : i < L.length), m.testBit i = true → L[i] ∈ pick m L
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | F :: L, m, 0, _, b => by
    have e : m % 2 = 1 := by rw [Nat.testBit_zero] at b; exact of_decide_eq_true b
    unfold pick
    rw [e]
    exact List.mem_cons_self
  | F :: L, m, i + 1, hi, b => by
    have hi' : i < L.length := Nat.lt_of_succ_lt_succ hi
    have k : L[i] ∈ pick (m / 2) L := mem_pick hi' (by rw [Nat.testBit_succ] at b; exact b)
    unfold pick
    cases Nat.beq (m % 2) 1 with
    | true => exact List.mem_cons_of_mem _ k
    | false => exact k

/-- the maps of `L` with the numbers in `m` are excluded -/
def Done (h : N = n + n) (c0 : ℝ) (L : List ℕ) (m : ℕ) : Prop := ∀ i (hi : i < L.length), m.testBit i = true → SOutL h c0 (mapL h L[i])

theorem Done.pick (k : ∀ F ∈ A, SOutL h c0 (mapL h F)) (e : eqQ (Lines.pick m L) A = true) : Done h c0 L m := fun _ hi b => k _ (eqQ_sound e ▸ mem_pick hi b)

theorem Done.or (a : Done h c0 L m) (b : Done h c0 L m') : Done h c0 L (m ||| m') := fun i hi t => by
  rw [Nat.testBit_or, Bool.or_eq_true] at t
  exact t.elim (a i hi) (b i hi)

/-- **All maps of the register are excluded.** -/
theorem Done.all {k : ℕ} (a : Done h c0 L m) (l : L.length = k) (e : m = 2 ^ k - 1) : ∀ F ∈ L, SOutL h c0 (mapL h F) := fun F hF => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF
  exact a i hi (by rw [e, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (l ▸ hi))

/-- the register without number `k`, the map of the best configuration -/
theorem ShowsL.erase {T : Atlas N} {W : ℕ} {k : ℕ} (s : ShowsL h L T) (e : L[k]? = some W) : ShowsL h ([W] ++ L.eraseIdx k) T := by
  obtain ⟨F, hF, s⟩ := s
  refine ⟨F, ?_, s⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF
  rw [List.mem_append, List.mem_singleton, List.mem_eraseIdx_iff_getElem]
  by_cases q : i = k
  · left
    subst q
    rw [List.getElem?_eq_getElem hi] at e
    exact Option.some.inj e
  · exact Or.inr ⟨i, hi, q, rfl⟩
end Lines
end
#print axioms Lines.Done.pick
#print axioms Lines.Done.all
#print axioms Lines.ShowsL.erase
