import Lines.ForbidF1

/-! # Many classes at the same time: one number with a digit of 128 bits for every class -/

noncomputable section
open Finset
namespace Lines.Forbid

/-- the number with the digits `f 0, …, f (k - 1)` -/
def pk (k : ℕ) (f : ℕ → ℕ) : ℕ := ∑ c ∈ range k, f c * (2 ^ 128) ^ c
variable {k : ℕ}
theorem pk_congr {f g : ℕ → ℕ} (h : ∀ c < k, f c = g c) : pk k f = pk k g := sum_congr rfl fun c hc => by rw [h c (mem_range.mp hc)]
theorem pk_add (f g : ℕ → ℕ) : pk k f + pk k g = pk k fun c => f c + g c := by unfold pk; rw [← sum_add_distrib]; exact sum_congr rfl fun c _ => by ring
theorem pk_mul (f : ℕ → ℕ) (a : ℕ) : pk k f * a = pk k fun c => f c * a := by unfold pk; rw [sum_mul]; exact sum_congr rfl fun c _ => by ring
theorem pk_sub {f g : ℕ → ℕ} (h : ∀ c < k, g c ≤ f c) : pk k f - pk k g = pk k fun c => f c - g c := by
  have e : pk k f = (pk k fun c => f c - g c) + pk k g := by rw [pk_add]; exact pk_congr fun c hc => (Nat.sub_add_cancel (h c hc)).symm
  rw [e, Nat.add_sub_cancel]
theorem pk_dig {f : ℕ → ℕ} (h : ∀ c < k, f c < 2 ^ 128) {c : ℕ} (hc : c < k) : pk k f / 2 ^ (128 * c) % 2 ^ 128 = f c := by
  have e : pk k f = pk k fun c => if c < k then f c else 0 := pk_congr fun c hc => (if_pos hc).symm
  rw [e, pow_mul]
  refine (digits (2 ^ 128) (by positivity) k (fun c => if c < k then f c else 0) (fun j => ?_) c hc).trans (if_pos hc)
  split_ifs with j
  · exact h _ j
  · positivity
/-- bit 127 of a digit -/
theorem pk_bit {f : ℕ → ℕ} (h : ∀ c < k, f c < 2 ^ 128) {c : ℕ} (hc : c < k) : (pk k f).testBit (128 * c + 127) = true ↔ 2 ^ 127 ≤ f c := by
  have b : (pk k f / 2 ^ (128 * c) % 2 ^ 128).testBit 127 = (pk k f).testBit (128 * c + 127) := by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm 127]; simp
  rw [← b, pk_dig h hc, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have := h c hc
  norm_num at this ⊢
  omega
theorem pk_one (h : I * 340282366920938463463374607431768211455 + 1 = 2 ^ (128 * k)) : I = pk k fun _ => 1 := by
  have e : (pk k fun _ => 1) * 340282366920938463463374607431768211455 + 1 = 2 ^ (128 * k) := by
    clear h
    unfold pk
    rw [pow_mul]
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, pow_succ (2 ^ 128) k, ← ih]; ring
  omega
theorem pk_self {A : ℕ} (h : A < 2 ^ (128 * k)) : A = pk k (qf A) := by
  have e (n : ℕ) : pk n (qf A) = A % (2 ^ 128) ^ n := by
    unfold pk
    induction n with
    | zero => rw [sum_range_zero, pow_zero, Nat.mod_one]
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.mod_pow_succ, mul_comm]
      congr 2
      unfold qf
      rw [show (340282366920938463463374607431768211455 : ℕ) = 2 ^ 128 - 1 by norm_num, dig_eq, pow_mul]
  rw [e, ← pow_mul, Nat.mod_eq_of_lt h]

/-! ### The family -/
/-- what the test `famOK` says -/
structure Fam (I k : ℕ) (ds : List Dg) : Prop where
  one : I = pk k fun _ => 1
  dg : ∀ e ∈ ds, e.A = pk k (qf e.A) ∧ e.m < 256 ∧ ∀ c < k, qf e.A c ≤ e.m
theorem all_le {A m : ℕ} : ∀ {k : ℕ}, (Nat.rec (motive := fun _ => Bool) true (fun c ih => Tammes.FaceK.and2 (Nat.ble (qf A c) m) ih) k : Bool) = true → ∀ c < k, qf A c ≤ m
  | 0, _, c, h => absurd h (Nat.not_lt_zero c)
  | k + 1, a, c, hc => by
    obtain ⟨b1, b2⟩ := and2_iff.mp a
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h | rfl
    · exact all_le b2 c h
    · exact ble_iff.mp b1
theorem famOK_ok {I : ℕ} : ∀ {ds : List Dg}, famOK I k ds = true → Fam I k ds := by
  intro ds h
  unfold famOK at h
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  refine ⟨pk_one (by rw [beq_iff, shl, one_mul] at h1; exact h1), ?_⟩
  clear h h1
  induction ds with
  | nil => exact fun e h => absurd h List.not_mem_nil
  | cons e l ih =>
    obtain ⟨a1, h2⟩ := and2_iff.mp h2
    obtain ⟨a2, h2⟩ := and2_iff.mp h2
    obtain ⟨a3, h2⟩ := and2_iff.mp h2
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨pk_self (by rw [blt_iff, shl, one_mul] at a1; exact a1), blt_iff.mp a2, all_le a3⟩
    · exact ih h2 q hq

theorem xS_pk {ds : List Dg} (h : ∀ e ∈ ds, e.A = pk k (qf e.A)) (W : ℕ) : xS Dg.A ds W = pk k fun c => xS (fun e => qf e.A c) ds W := by
  induction ds generalizing W with
  | nil => unfold xS pk; simp
  | cons e l ih =>
    rw [xS_cons, ih fun q hq => h q (List.mem_cons_of_mem _ hq), h e List.mem_cons_self, pk_mul, pk_add]; rfl
theorem yS_pk {ds : List Dg} (h : ∀ e ∈ ds, e.A = pk k (qf e.A)) (W : ℕ) : yS Dg.A ds W = pk k fun c => yS (fun e => qf e.A c) ds W := by
  induction ds generalizing W with
  | nil => unfold yS pk; simp
  | cons e l ih =>
    rw [yS_cons, ih fun q hq => h q (List.mem_cons_of_mem _ hq), h e List.mem_cons_self, pk_mul, pk_add]; rfl
theorem xS_mono {f g : Dg → ℕ} {ds : List Dg} (h : ∀ e ∈ ds, f e ≤ g e) (W : ℕ) : xS f ds W ≤ xS g ds W := by
  induction ds generalizing W with
  | nil => exact le_rfl
  | cons e l ih => exact Nat.add_le_add (Nat.mul_le_mul_right _ (h e List.mem_cons_self)) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _)
theorem yS_mono {f g : Dg → ℕ} {ds : List Dg} (h : ∀ e ∈ ds, f e ≤ g e) (W : ℕ) : yS f ds W ≤ yS g ds W := by
  induction ds generalizing W with
  | nil => exact le_rfl
  | cons e l ih => exact Nat.add_le_add (Nat.mul_le_mul_right _ (h e List.mem_cons_self)) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _)
theorem land_iff {a b i : ℕ} : (Nat.land a b).testBit i = true ↔ a.testBit i = true ∧ b.testBit i = true := by
  show (a &&& b).testBit i = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true]
theorem ge_bit {A I m : ℕ} (hI : I = pk k fun _ => 1) (hA : A = pk k (qf A)) (h : ∀ c < k, qf A c < 256) {c : ℕ} (hc : c < k) (hm : m ≤ qf A c) (B : ℕ) (hB : B = 2 ^ 127) :
    (A + I * (B - m)).testBit (128 * c + 127) = true := by
  have e : A + I * (B - m) = pk k fun c => qf A c + (B - m) := by
    rw [hI, pk_mul]
    conv_lhs => rw [hA]
    rw [pk_add]
    exact pk_congr fun c _ => by rw [one_mul]
  have t : (2 : ℕ) ^ 128 = 2 * 2 ^ 127 := by norm_num
  have t' : (256 : ℕ) ≤ 2 ^ 127 := by norm_num
  rw [e]
  refine (pk_bit (fun j hj => ?_) hc).mpr ?_
  · have := h j hj; rw [t, hB]; generalize 2 ^ 127 = z at *; omega
  · have := h c hc; rw [hB]; generalize 2 ^ 127 = z at *; omega
theorem eS_cons (I N : ℕ) (e : Dg) (l : List Dg) (E : ℕ) : eS I N (e :: l) E = eS I N l (Nat.land E (e.A + I * (b127 - dig 8 255 N e.d))) := rfl
/-- the bit of a class with enough points of every degree -/
theorem eS_bit {I N : ℕ} {b : ℕ} : ∀ {ds : List Dg} {E : ℕ}, (∀ e ∈ ds, (e.A + I * (b127 - dig 8 255 N e.d)).testBit b = true) → E.testBit b = true → (eS I N ds E).testBit b = true
  | [], E, _, h => h
  | e :: l, E, hN, h => by
    rw [eS_cons]
    exact eS_bit (fun q hq => hN q (List.mem_cons_of_mem _ hq)) (land_iff.mpr ⟨h, hN e List.mem_cons_self⟩)
theorem Fam.bit {I N : ℕ} {ds : List Dg} (F : Fam I k ds) {c : ℕ} (hc : c < k) (hN : ∀ e ∈ ds, dig 8 255 N e.d ≤ qf e.A c) {E : ℕ} (h : E.testBit (128 * c + 127) = true) : (eS I N ds E).testBit (128 * c + 127) = true :=
  eS_bit (fun e he => ge_bit F.one (F.dg e he).1 (fun j hj => lt_of_le_of_lt ((F.dg e he).2.2 j hj) (F.dg e he).2.1) hc (hN e he) b127 (by unfold b127; norm_num)) h
theorem start_bit {I c : ℕ} (hI : I = pk k fun _ => 1) (hc : c < k) : (Nat.shiftLeft I 127).testBit (128 * c + 127) = true := by
  rw [shl, hI, pk_mul]
  exact (pk_bit (fun j _ => by norm_num) hc).mpr (by norm_num)
/-- **the last comparison for all classes** -/
theorem tt_ok {I E U V x y : ℕ} {f g : ℕ → ℕ} (hI : I = pk k fun _ => 1) (hf : ∀ c < k, f c ≤ U) (hg : ∀ c < k, g c ≤ V) (h : tt I (pk k f) (pk k g) E U V x y = true) {c : ℕ} (hc : c < k)
    (hE : E.testBit (128 * c + 127) = true) : g c + y < f c + x := by
  unfold tt at h
  obtain ⟨h1, h⟩ := and2_iff.mp h
  obtain ⟨h2, h⟩ := and2_iff.mp h
  have h1 := blt_iff.mp h1
  have h2 := blt_iff.mp h2
  rw [beq_iff.mp h |>.symm] at hE
  have b := (land_iff.mp hE).2
  have h1 : U + x < b127 := h1
  have h2 : V + y < b127 := h2
  unfold b127 at h1 h2
  have b : (pk k f + I * (x + 170141183460469231731687303715884105727) - (pk k g + I * y)).testBit (128 * c + 127) = true := b
  rw [hI, pk_mul, pk_mul, pk_add, pk_add, pk_sub fun j hj => by have := hf j hj; have := hg j hj; omega] at b
  have b := (pk_bit (fun j hj => by have := hf j hj; have := hg j hj; norm_num; omega) hc).mp b
  have := hf c hc
  have := hg c hc
  norm_num at b
  omega
end Lines.Forbid
end
