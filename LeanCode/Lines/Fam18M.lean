import Lines.Fam18D
import Lines.Fam18MK

/-! # The test of the complete maps with numbers only

Every map of the register must have different darts (`distinct 0 (dcode ..)`, hypothesis `dis` of `Dv.search`). The definition works with `Fin N`, and its sets of darts agree in their last 64 bits, so the
kernel finds them all in the same place of its table: 24 maps of 18 lines took 19 s, 12 maps 5 s. `disAll` (`Lines/Fam18MK.lean`) uses natural numbers with counters in the last 64 bits. `dis_of`: this is enough. `dis_split`: a register in parts. -/

noncomputable section
namespace Lines.Gen
open Tammes Hull27 Lines.Pair Tammes.CertK
open Tammes.FaceK (force and2)

theorem dis2_ok : ∀ (l : List ℕ) (B s : ℕ), s + l.length < 2 ^ 64 → dis2 l (B <<< 64 + s) = true → distinct B l = true
  | [], _, _, _, _ => rfl
  | c :: l, B, s, hs, t => by
    change and2 (Nat.beq (((B <<< 64 + s) >>> (c + 64)) &&& 1) 0) (force (((B <<< 64 + s) ||| 1 <<< (c + 64)) + 1) (dis2 l)) = true at t
    rw [and2_iff', forceB] at t
    obtain ⟨t1, t2⟩ := t
    rw [List.length_cons] at hs
    have b0 : (B <<< 64 + s) >>> (c + 64) = B >>> c := by
      rw [Nat.shiftLeft_eq, Nat.add_comm c 64, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 64, show (B * 2 ^ 64 + s) / 2 ^ 64 = B by omega]
    have e : (B <<< 64 + s) ||| 1 <<< (c + 64) = (B ||| 1 <<< c) <<< 64 + s := by
      have hs' : s < 2 ^ 64 := by omega
      rw [Nat.shiftLeft_add_eq_or_of_lt hs', Nat.shiftLeft_add_eq_or_of_lt hs', Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.or_assoc, Nat.or_assoc, Nat.or_comm s]
    rw [b0] at t1
    rw [e, Nat.add_assoc] at t2
    change and2 (Nat.beq ((B >>> c) &&& 1) 0) (distinct (B ||| 1 <<< c) l) = true
    rw [and2_iff']
    exact ⟨t1, dis2_ok l _ (s + 1) (by omega) t2⟩

variable {n N : ℕ} [NeZero N] (h : N = n + n)
theorem dcode_eq (w : ℕ) : dcode (full h (triQ N n w)) = codeL N n w := by
  have fv : ∀ x, (fin N x).1 = x % N := fun _ => rfl
  have tv : ∀ x : Fin N, (tau h x).1 = tauN n x.1 := fun x => by rw [tau_val, tauN_eq]
  simp only [dcode, full, triQ, codeL, Tammes.Gen.dartsOf, mateT, List.flatMap_append, List.map_append, List.flatMap_map, List.map_flatMap, List.map_map, List.map_cons, List.map_nil, tv, fv, Function.comp_def]
theorem decQ_length : ∀ m F, (decQ m F).length = m
  | 0, _ => rfl
  | m + 1, F => congrArg (· + 1) (decQ_length m _)
theorem codeL_length (w : ℕ) : (codeL N n w).length = 6 * (2 * n - 2) := by
  simp only [codeL, List.length_append, List.length_flatMap, List.length_cons, List.length_nil, List.map_const', List.sum_replicate, decQ_length, smul_eq_mul]; omega
theorem disAll_ok (n32 : n ≤ 32) : ∀ (l : List ℕ) (i : ℕ), disAll N n l i = true → ∀ w ∈ l, distinct 0 (codeL N n w) = true
  | [], _, _, _, hw => absurd hw List.not_mem_nil
  | w' :: l, i, t, w, hw => by
    unfold disAll at t
    rw [and2_iff', forceB, forceB] at t
    have e : (w' <<< 64 + i % 1048576) >>> 64 = w' := by
      have := Nat.mod_lt i (show 0 < 1048576 by norm_num)
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
    change dis2 (codeL N n ((w' <<< 64 + i % 1048576) >>> 64)) (i % 1048576 * 65536) = true ∧ _ at t
    rw [e] at t
    rcases List.mem_cons.mp hw with rfl | hw
    · refine dis2_ok _ 0 (i % 1048576 * 65536) ?_ (by rw [Nat.zero_shiftLeft, Nat.zero_add]; exact t.1)
      rw [codeL_length]
      have := Nat.mod_lt i (show 0 < 1048576 by norm_num)
      omega
    · exact disAll_ok n32 l _ t.2 w hw
/-- **All maps of the list have different darts.** -/
theorem dis_of (n32 : n ≤ 32) {l : List ℕ} (t : disAll N n l 1 = true) : ∀ w ∈ l, distinct 0 (dcode (full h (triQ N n w))) = true := fun w hw => by
  rw [dcode_eq]; exact disAll_ok n32 l 1 t w hw
/-- a list in two parts -/
theorem dis_split (k : ℕ) {l : List ℕ} {P : ℕ → Prop} (a : ∀ w ∈ l.take k, P w) (b : ∀ w ∈ l.drop k, P w) : ∀ w ∈ l, P w := fun w hw => by
  rw [← List.take_append_drop k l, List.mem_append] at hw
  exact hw.elim (a w) (b w)
end Lines.Gen
end
#print axioms Lines.Gen.dis_of
