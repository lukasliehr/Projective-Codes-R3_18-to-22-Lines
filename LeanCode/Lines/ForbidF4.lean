import Lines.ForbidF3

/-! # The loops of the fast test: edges -/

noncomputable section
open Finset
namespace Lines.Forbid
open Lines.Gen (anti distinct)

/-! ### Spec of an edge -/
def polN (p : ℕ) : Poly := ((p % 16384 : ℕ), (p / 16384 % 16384 : ℕ), (p / 268435456 % 16384 : ℕ))
def ek (e : ℕ) : ℕ := Nat.land e 4095
def ep (e : ℕ) : ℕ := Nat.land (Nat.shiftRight e 12) 4398046511103
def ex (e : ℕ) : ℕ := Nat.land (Nat.shiftRight e 54) 32767
def ey (e : ℕ) : ℕ := Nat.land (Nat.shiftRight e 69) 32767
def edN (e : ℕ) : Ed := ⟨ek e, polN (ep e), (ex e : ℤ) - 16384, (ey e : ℤ) - 16384⟩
def tabN : ℕ → ℕ → List ℕ
  | 0, _ => []
  | r + 1, W => W :: tabN r (Nat.shiftRight W 84)
/-- an entry of the table of the sides -/
def en (p x : ℕ) : ℕ := Nat.add p (Nat.add (Nat.mul 4398046511104 x) 4611686018427387904)
theorem en_eq (p x : ℕ) : en p x = p + (4398046511104 * x + 4611686018427387904) := rfl
def sds (e : ℕ) : List (ℕ × ℕ) := [(ek e, en (ep e) (ex e)), (ek e ^^^ 65, en (ep e) (ey e))]
def ens (e : ℕ) : List ℕ := [Nat.shiftRight (ek e) 7, Nat.land (Nat.shiftRight (ek e) 1) 31]
theorem ep_lt (e : ℕ) : ep e < 4398046511104 := by unfold ep; rw [mask42]; exact Nat.mod_lt _ (by decide)
theorem ex_lt (e : ℕ) : ex e < 32768 := by unfold ex; rw [mask15b]; exact Nat.mod_lt _ (by decide)
theorem ey_lt (e : ℕ) : ey e < 32768 := by unfold ey; rw [mask15b]; exact Nat.mod_lt _ (by decide)
theorem ek_lt (e : ℕ) : ek e < 4096 := by unfold ek; rw [mask4095]; exact Nat.mod_lt _ (by decide)

/-- what the test of an edge says -/
structure EdOk (M S p0 z e : ℕ) : Prop where
  x1 : 1 ≤ ex e
  y1 : 1 ≤ ey e
  seen : Seen M (ek e)
  conv : ep e = p0 ∨ (M.testBit (ek e) = true ∧ M.testBit (ek e ^^^ 65) = true)
  bal : ((dig 20 1048575 S (ek e) : ℕ) : ℤ) ≤ (if M.testBit (ek e) = true then (ex e : ℤ) - 16384 + z else 0) + if M.testBit (ek e ^^^ 65) = true then (ey e : ℤ) - 16384 + z else 0

theorem tb (M k : ℕ) : Nat.land (Nat.shiftRight M k) 1 = if M.testBit k = true then 1 else 0 := by
  rw [mask1]
  have t : (M >>> k).testBit 0 = M.testBit k := by rw [Nat.testBit_shiftRight, add_zero]
  rw [Nat.testBit_zero] at t
  show M >>> k % 2 = _
  rw [← t]
  simp only [decide_eq_true_eq]
  split_ifs with h
  · exact h
  · omega
theorem even_and (k : ℕ) : Nat.land k 64 = 0 ↔ even k = true := by unfold even; exact beq_iff.symm

theorem bl_ok {z p0 p x y m : ℕ} : ∀ {a b : Bool}, bl z p0 p x y m (if a = true then 1 else 0) (if b = true then 1 else 0) = true → (a = true ∨ b = true) ∧ (p = p0 ∨ (a = true ∧ b = true)) ∧
    (m : ℤ) ≤ (if a = true then (x : ℤ) - 16384 + z else 0) + if b = true then (y : ℤ) - 16384 + z else 0
  | true, true, h => by
    have h : m + 32768 ≤ x + y + 2 * z := ble_iff.mp h
    refine ⟨.inl rfl, .inr ⟨rfl, rfl⟩, ?_⟩
    simp only [if_true]; omega
  | true, false, h => by
    have h : Tammes.FaceK.and2 true (Tammes.FaceK.and2 (Nat.beq p p0) (Nat.ble (m + 16384) (1 * x + 0 * y + z))) = true := h
    obtain ⟨-, h⟩ := and2_iff.mp h
    obtain ⟨h1, h⟩ := and2_iff.mp h
    have h := ble_iff.mp h
    refine ⟨.inl rfl, .inl (beq_iff.mp h1), ?_⟩
    simp only [if_true, Bool.false_eq_true, if_false]; omega
  | false, true, h => by
    have h : Tammes.FaceK.and2 true (Tammes.FaceK.and2 (Nat.beq p p0) (Nat.ble (m + 16384) (0 * x + 1 * y + z))) = true := h
    obtain ⟨-, h⟩ := and2_iff.mp h
    obtain ⟨h1, h⟩ := and2_iff.mp h
    have h := ble_iff.mp h
    refine ⟨.inr rfl, .inl (beq_iff.mp h1), ?_⟩
    simp only [if_true, Bool.false_eq_true, if_false]; omega
  | false, false, h => by
    have h : Tammes.FaceK.and2 false (Tammes.FaceK.and2 (Nat.beq p p0) (Nat.ble (m + 16384) (0 * x + 0 * y + z))) = true := h
    exact absurd (and2_iff.mp h).1 Bool.false_ne_true

theorem lE2_ok {M S p0 z o T B k p x y k' : ℕ} {K : ℕ → ℕ → Bool} (kl : k < 4096) (h : lE2 M S p0 z o T B k p x y k' K = true) :
    (o < k ∧ Nat.land k 64 = 0 ∧ 1 ≤ x ∧ 1 ≤ y) ∧ bl z p0 p x y (dig 20 1048575 S k) (Nat.land (Nat.shiftRight M k) 1) (Nat.land (Nat.shiftRight M k') 1) = true ∧
      K (T + (put 64 (en p x) k + put 64 (en p y) k')) (B + (put 8 1 (Nat.shiftRight k 7) + put 8 1 (Nat.land (Nat.shiftRight k 1) 31))) = true := by
  unfold lE2 at h
  obtain ⟨h1, h⟩ := and2_iff.mp h
  obtain ⟨h2, h⟩ := and2_iff.mp h
  have h1 : o + 4096 * (Nat.land k 64 + (1 - x * y)) < k := blt_iff.mp h1
  have z0 : Nat.land k 64 + (1 - x * y) = 0 := by omega
  have xy : 0 < x * y := by omega
  exact ⟨⟨by omega, by omega, Nat.pos_of_mul_pos_right xy, Nat.pos_of_mul_pos_left xy⟩, h2, h⟩
theorem num_sds (W : ℕ) : num 64 Prod.fst Prod.snd (sds W) = put 64 (en (ep W) (ex W)) (ek W) + put 64 (en (ep W) (ey W)) (ek W ^^^ 65) := by
  unfold sds; rw [put_eq, put_eq, num_cons, num_cons, num_nil, add_zero]
theorem num_ens (W : ℕ) : num 8 id (fun _ => 1) (ens W) = put 8 1 (Nat.shiftRight (ek W) 7) + put 8 1 (Nat.land (Nat.shiftRight (ek W) 1) 31) := by
  unfold ens; rw [put_eq, put_eq, num_cons, num_cons, num_nil, add_zero]; rfl
theorem lpE_ok {M S p0 z : ℕ} : ∀ {r W o T B : ℕ} {K : ℕ → ℕ → Bool}, lpE M S p0 z r W o T B K = true →
    grow o ((tabN r W).map edN) = true ∧ (∀ e ∈ tabN r W, EdOk M S p0 z e) ∧
    K (T + num 64 Prod.fst Prod.snd ((tabN r W).flatMap sds)) (B + num 8 id (fun _ => 1) ((tabN r W).flatMap ens)) = true
  | 0, W, o, T, B, K, h => ⟨rfl, fun _ h => absurd h List.not_mem_nil, h⟩
  | r + 1, W, o, T, B, K, h => by
    have h : lE2 M S p0 z o T B (ek W) (ep W) (ex W) (ey W) (ek W ^^^ 65) (fun T B => lpE M S p0 z r (Nat.shiftRight W 84) (ek W) T B K) = true := h
    obtain ⟨⟨h1, h3, h4, h5⟩, h2, h⟩ := lE2_ok (ek_lt W) h
    obtain ⟨i1, i2, i3⟩ := lpE_ok h
    have e : tabN (r + 1) W = W :: tabN r (Nat.shiftRight W 84) := rfl
    rw [e]
    refine ⟨?_, fun q hq => ?_, ?_⟩
    · have g : grow o ((W :: tabN r (Nat.shiftRight W 84)).map edN) = (Nat.blt o (ek W) && (even (ek W) && grow (ek W) ((tabN r (Nat.shiftRight W 84)).map edN))) := rfl
      rw [g, i1, blt_iff.mpr h1, (even_and _).mp h3]; rfl
    · rcases List.mem_cons.mp hq with rfl | hq
      · rw [tb, tb] at h2
        obtain ⟨b1, b2, b3⟩ := bl_ok h2
        exact ⟨h4, h5, b1, b2, b3⟩
      · exact i2 q hq
    · rw [List.flatMap_cons, List.flatMap_cons, num_append, num_append, num_sds, num_ens, ← add_assoc T, ← add_assoc B]
      exact i3

/-! ### The digits of the table of the sides -/
theorem sds_at : ∀ {l : List ℕ} {o : ℕ}, grow o (l.map edN) = true → ∀ c, at_ Prod.fst Prod.snd (l.flatMap sds) c = 0 ∨
    ∃ e ∈ l, (c = ek e ∧ at_ Prod.fst Prod.snd (l.flatMap sds) c = en (ep e) (ex e)) ∨ (c = ek e ^^^ 65 ∧ at_ Prod.fst Prod.snd (l.flatMap sds) c = en (ep e) (ey e))
  | [], _, _, c => .inl rfl
  | e :: l, o, h, c => by
    have h : (Nat.blt o (ek e) && (even (ek e) && grow (ek e) (l.map edN))) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    have gr := (grow_spec h3).1
    have od : even (ek e ^^^ 65) = false := by rw [even_xor, h2]; rfl
    have ne : ek e ≠ ek e ^^^ 65 := fun k => by rw [← k, h2] at od; exact Bool.noConfusion od
    have ih := sds_at h3 c
    have a : at_ Prod.fst Prod.snd ((e :: l).flatMap sds) c = (if ek e = c then en (ep e) (ex e) else 0) + ((if ek e ^^^ 65 = c then en (ep e) (ey e) else 0) + 0) + at_ Prod.fst Prod.snd (l.flatMap sds) c := by
      rw [List.flatMap_cons, at_append]; unfold sds; rw [at_cons, at_cons, at_nil]
    have lt (f : ℕ) (hf : f ∈ l) : ek e < ek f ∧ even (ek f) = true := gr (edN f) (List.mem_map_of_mem hf)
    have no (h : c = ek e ∨ c = ek e ^^^ 65) : at_ Prod.fst Prod.snd (l.flatMap sds) c = 0 := by
      rcases ih with ih | ⟨f, hf, ⟨k, -⟩ | ⟨k, -⟩⟩
      · exact ih
      · obtain ⟨f1, f2⟩ := lt f hf
        rcases h with h | h
        · omega
        · rw [← k, h, od] at f2; exact Bool.noConfusion f2
      · obtain ⟨f1, f2⟩ := lt f hf
        have of : even (ek f ^^^ 65) = false := by rw [even_xor, f2]; rfl
        rcases h with h | h
        · rw [← k, h, h2] at of; exact Bool.noConfusion of
        · have := congrArg (· ^^^ 65) (h.symm.trans k)
          simp only [xor_xor65] at this
          omega
    rw [a]
    by_cases c1 : ek e = c
    · right; refine ⟨e, List.mem_cons_self, .inl ⟨c1.symm, ?_⟩⟩
      rw [if_pos c1, if_neg (fun k => ne (c1.trans k.symm)), no (.inl c1.symm)]; ring
    · by_cases c2 : ek e ^^^ 65 = c
      · right; refine ⟨e, List.mem_cons_self, .inr ⟨c2.symm, ?_⟩⟩
        rw [if_neg c1, if_pos c2, no (.inr c2.symm)]; ring
      · rw [if_neg c1, if_neg c2, zero_add, zero_add, zero_add]
        rcases ih with ih | ⟨f, hf, ih⟩
        · exact .inl ih
        · exact .inr ⟨f, List.mem_cons_of_mem _ hf, ih⟩
theorem en_lt {p x : ℕ} (hp : p < 4398046511104) (hx : x < 32768) : en p x < 18446744073709551616 := by rw [en_eq]; omega
theorem sds_lt {l : List ℕ} {o : ℕ} (h : grow o (l.map edN) = true) (c : ℕ) : at_ Prod.fst Prod.snd (l.flatMap sds) c < 2 ^ 64 := by
  rcases sds_at h c with h | ⟨e, -, ⟨-, h⟩ | ⟨-, h⟩⟩
  · rw [h]; exact Nat.two_pow_pos _
  · rw [h]; exact en_lt (ep_lt e) (ex_lt e)
  · rw [h]; exact en_lt (ep_lt e) (ey_lt e)

/-- the number of edges at a vertex -/
theorem ens_at (i : ℕ) : ∀ l : List ℕ, (∀ e ∈ l, ek e / 128 ≠ ek e % 64 / 2) →
    at_ id (fun _ => 1) (l.flatMap ens) i = (l.map edN).countP fun e => Nat.beq (Nat.div e.k 128) i || Nat.beq (Nat.div (Nat.mod e.k 64) 2) i
  | [], _ => rfl
  | e :: l, h => by
    rw [List.flatMap_cons, at_append, ens_at i l fun q hq => h q (List.mem_cons_of_mem _ hq), List.map_cons, List.countP_cons]
    have ne := h e List.mem_cons_self
    have s1 : Nat.shiftRight (ek e) 7 = ek e / 128 := shr _ _
    have s2 : Nat.land (Nat.shiftRight (ek e) 1) 31 = ek e % 64 / 2 := by rw [mask31, shr]; omega
    unfold ens
    rw [at_cons, at_cons, at_nil, s1, s2]
    show (if ek e / 128 = i then 1 else 0) + ((if ek e % 64 / 2 = i then 1 else 0) + 0) + _ = _ + if (Nat.beq (ek e / 128) i || Nat.beq (ek e % 64 / 2) i) = true then 1 else 0
    rw [add_comm]
    congr 1
    simp only [Bool.or_eq_true, beq_iff]
    split_ifs <;> omega
end Lines.Forbid
end
