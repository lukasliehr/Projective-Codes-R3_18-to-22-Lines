import Lines.TriWalk

/-! # A fast test that two lists are permutations of each other

`permN`: both lists have no repetition and give the same number with the bits `i`, `i` in the list. `permT`: the same for triples below `K`, with the code `a K^2 + b K + c`.
`List.isPerm` needs quadratically many comparisons of triples and more than 4 GB in the kernel for the 252 triples of a map with 44 vertices. -/

noncomputable section
namespace Lines.TriS
open Tammes.Loc.K Tammes.Loc.K.Ps

def bitsOk (l : List Nat) (acc : Nat) (k : Nat → Bool) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) k (fun c _ ih acc => nd (Nat.beq (Nat.land 1 (Nat.shiftRight acc c)) 0) (fc (Nat.lor acc (Nat.shiftLeft 1 c)) ih)) l acc

theorem bitsOk_sound {k : ℕ → Bool} : ∀ {l : List ℕ} {acc : ℕ}, bitsOk l acc k = true → l.Nodup ∧ (∀ c ∈ l, acc.testBit c = false) ∧ ∃ m, k m = true ∧ ∀ i, m.testBit i = true ↔ (acc.testBit i = true ∨ i ∈ l)
  | [], acc, h => ⟨List.nodup_nil, by simp, acc, h, by simp⟩
  | c :: l, acc, h => by
    change nd (Nat.beq (Nat.land 1 (Nat.shiftRight acc c)) 0) (fc (Nat.lor acc (Nat.shiftLeft 1 c)) fun a => bitsOk l a k) = true at h
    rw [nd_iff, fc_eq] at h
    obtain ⟨h0, h⟩ := h
    have h0 : acc.testBit c = false := by
      have e : 1 &&& (acc >>> c) = 0 := Nat.eq_of_beq_eq_true h0
      unfold Nat.testBit; rw [e]; rfl
    obtain ⟨nd', out, m, km, bits⟩ := bitsOk_sound h
    have tb (i : ℕ) : (Nat.lor acc (Nat.shiftLeft 1 c)).testBit i = true ↔ (acc.testBit i = true ∨ i = c) := by
      show (acc ||| 1 <<< c).testBit i = true ↔ _
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (a | ⟨a, b⟩)
        · exact .inl a
        · right
          rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at b
          omega
      · rintro (a | rfl)
        · exact .inl a
        · right; simp
    refine ⟨List.nodup_cons.mpr ⟨fun hc => ?_, nd'⟩, fun d hd => ?_, m, km, fun i => ?_⟩
    · have a := out c hc
      have b := (tb c).mpr (.inr rfl)
      rw [a] at b; cases b
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact h0
      · rw [← Bool.not_eq_true]; intro q
        have a := out d hd
        have b := (tb d).mpr (.inl q)
        rw [a] at b; cases b
    · rw [bits, tb, List.mem_cons, or_assoc]

def permN (A B : List Nat) : Bool := bitsOk A 0 fun m => bitsOk B 0 fun m' => Nat.beq m m'

theorem permN_sound {A B : List ℕ} (h : permN A B = true) : A.Perm B := by
  obtain ⟨n1, -, m, h, b1⟩ := bitsOk_sound h
  obtain ⟨n2, -, m', h, b2⟩ := bitsOk_sound h
  have e : m = m' := Nat.eq_of_beq_eq_true h
  subst e
  refine (List.perm_ext_iff_of_nodup n1 n2).mpr fun i => ?_
  have a := b1 i
  have b := b2 i
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at a b
  exact a.symm.trans b

def cod (K : Nat) (t : Nat × Nat × Nat) : Nat := Nat.add (Nat.mul (Nat.add (Nat.mul t.1 K) t.2.1) K) t.2.2
def permT (K : Nat) (A B : List (Nat × Nat × Nat)) : Bool :=
  A.all (fun t => nd (Nat.blt t.2.1 K) (Nat.blt t.2.2 K)) && B.all (fun t => nd (Nat.blt t.2.1 K) (Nat.blt t.2.2 K)) && permN (A.map (cod K)) (B.map (cod K))

theorem permT_sound {K : ℕ} {A B : List (ℕ × ℕ × ℕ)} (h : permT K A B = true) : A.Perm B := by
  simp only [permT, Bool.and_eq_true, List.all_eq_true, nd_iff, Nat.blt_eq] at h
  obtain ⟨⟨a, b⟩, h⟩ := h
  have dec : ∀ {L : List (ℕ × ℕ × ℕ)}, (∀ t ∈ L, t.2.1 < K ∧ t.2.2 < K) → (L.map (cod K)).map (fun x => ((x / K / K, x / K % K, x % K) : ℕ × ℕ × ℕ)) = L := fun {L} hL => by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id L]
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨u, v, w⟩ := t
    obtain ⟨h1, h2⟩ := hL _ ht
    have K0 : 0 < K := by simp only at h2; omega
    simp only at h1 h2
    simp only [Function.comp, cod, Nat.add_eq, Nat.mul_eq, id]
    have e1 : ((u * K + v) * K + w) / K = u * K + v := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ K0, Nat.div_eq_of_lt h2, Nat.zero_add]
    have e2 : (u * K + v) / K = u := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ K0, Nat.div_eq_of_lt h1, Nat.zero_add]
    have e3 : (u * K + v) % K = v := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
    have e4 : ((u * K + v) * K + w) % K = w := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
    rw [e1, e2, e3, e4]
  rw [← dec a, ← dec b]
  exact (permN_sound h).map _

end Lines.TriS
#print axioms Lines.TriS.permT_sound
