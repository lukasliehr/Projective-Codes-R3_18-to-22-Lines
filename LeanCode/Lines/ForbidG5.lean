import Lines.ForbidG4

/-! # The cheaper rows: lanes of 40 bits -/

noncomputable section
open Finset
namespace Lines.Forbid.G
local notation "dg" => dig 40 1099511627775

/-! ### Digits of sums, products, bit operations -/
theorem dg_eq (X k : ℕ) : dg X k = X / (2 ^ 40) ^ k % 2 ^ 40 := by
  have := dig_eq 40 X k
  rw [pow_mul] at this
  exact this
theorem dg_lt (X k : ℕ) : dg X k < 2 ^ 40 := by rw [dg_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem dg_bit (X k i : ℕ) : (dg X k).testBit i = (decide (i < 40) && X.testBit (40 * k + i)) := by
  have e : dg X k = (X >>> (40 * k)) &&& (2 ^ 40 - 1) := rfl
  rw [e, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, Bool.and_comm]
theorem dg_land (A B k : ℕ) : dg (Nat.land A B) k = Nat.land (dg A k) (dg B k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  show _ = (dg A k &&& dg B k).testBit i
  rw [dg_bit, Nat.testBit_and, dg_bit, dg_bit]
  show (decide (i < 40) && (A &&& B).testBit _) = _
  rw [Nat.testBit_and]
  cases decide (i < 40) <;> simp
theorem dg_lor (A B k : ℕ) : dg (Nat.lor A B) k = Nat.lor (dg A k) (dg B k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  show _ = (dg A k ||| dg B k).testBit i
  rw [dg_bit, Nat.testBit_or, dg_bit, dg_bit]
  show (decide (i < 40) && (A ||| B).testBit _) = _
  rw [Nat.testBit_or]
  cases decide (i < 40) <;> simp
theorem dg_xor (A B k : ℕ) : dg (Nat.xor A B) k = Nat.xor (dg A k) (dg B k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  show _ = (dg A k ^^^ dg B k).testBit i
  rw [dg_bit, Nat.testBit_xor, dg_bit, dg_bit]
  show (decide (i < 40) && (A ^^^ B).testBit _) = _
  rw [Nat.testBit_xor]
  cases decide (i < 40) <;> simp
theorem dg_shr (X j k : ℕ) : dg (Nat.shiftRight X (40 * j)) k = dg X (k + j) := by
  rw [dg_eq, dg_eq, shr, pow_mul, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm j k]
theorem dg_shl0 (X : ℕ) : dg (Nat.shiftLeft X 40) 0 = 0 := by rw [dg_eq, shl, pow_zero, Nat.div_one, Nat.mul_mod_left]
theorem dg_shl (X k : ℕ) : dg (Nat.shiftLeft X 40) (k + 1) = dg X k := by
  
  have e : X * 2 ^ 40 / (2 ^ 40) ^ (k + 1) = X / (2 ^ 40) ^ k := by
    have p : (2 ^ 40) ^ (k + 1) = (2 ^ 40) ^ k * 2 ^ 40 := pow_succ _ _
    rw [p]; exact Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 40)
  rw [dg_eq, dg_eq, shl, e]
theorem c_add {T A B : ℕ} (h : ∀ j, A / T ^ j % T + B / T ^ j % T < T) : ∀ k, A % T ^ k + B % T ^ k < T ^ k
  | 0 => by rw [pow_zero, Nat.mod_one, Nat.mod_one]; exact Nat.one_pos
  | k + 1 => by
    have ih := c_add h k
    have := h k
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, pow_succ]
    generalize A / T ^ k % T = a at *
    generalize B / T ^ k % T = b at *
    generalize T ^ k = q at *
    have := Nat.mul_le_mul_left q this
    rw [Nat.succ_eq_add_one, mul_add, mul_add, mul_one] at this
    omega
theorem c_mul {T A c : ℕ} (h : ∀ j, c * (A / T ^ j % T) < T) : ∀ k, c * (A % T ^ k) < T ^ k
  | 0 => by rw [pow_zero, Nat.mod_one, mul_zero]; exact Nat.one_pos
  | k + 1 => by
    have ih := c_mul h k
    have := h k
    rw [Nat.mod_pow_succ, pow_succ]
    generalize A / T ^ k % T = a at *
    generalize A % T ^ k = r at *
    generalize T ^ k = q at *
    have := Nat.mul_le_mul_left q this
    rw [Nat.succ_eq_add_one, mul_add, mul_one] at this
    rw [mul_add, mul_left_comm]
    omega
theorem dg_add {A B : ℕ} (h : ∀ j, dg A j + dg B j < 2 ^ 40) (k : ℕ) : dg (A + B) k = dg A k + dg B k := by
  have c := c_add (T := 2 ^ 40) (A := A) (B := B) fun j => by have := h j; rwa [dg_eq, dg_eq] at this
  have d := Nat.add_div_eq_of_add_mod_lt (c k)
  have := h k
  rw [dg_eq, dg_eq] at this
  rw [dg_eq, d, dg_eq, dg_eq, Nat.add_mod_of_add_mod_lt this]
theorem dg_mul {A c : ℕ} (h : ∀ j, c * dg A j < 2 ^ 40) (k : ℕ) : dg (c * A) k = c * dg A k := by
  have p := c_mul (T := 2 ^ 40) (A := A) (c := c) fun j => by have := h j; rwa [dg_eq] at this
  have q0 : 0 < (2 ^ 40) ^ k := Nat.pow_pos (Nat.two_pow_pos _)
  have d : c * A / (2 ^ 40) ^ k = c * (A / (2 ^ 40) ^ k) := by
    have e := Nat.div_add_mod A ((2 ^ 40) ^ k)
    have f : c * A = c * (A % (2 ^ 40) ^ k) + c * (A / (2 ^ 40) ^ k) * (2 ^ 40) ^ k := by
      conv_lhs => rw [← e]
      ring
    rw [f, Nat.add_mul_div_right _ _ q0, Nat.div_eq_of_lt (p k), zero_add]
  have := h k
  rw [dg_eq] at this
  rw [dg_eq, d, dg_eq, ← Nat.mod_eq_of_lt this, Nat.mul_mod_mod]
theorem dg_zero {X k n : ℕ} (h : X < 2 ^ (40 * n)) (hk : n ≤ k) : dg X k = 0 := by
  rw [dg_eq, Nat.div_eq_of_lt, Nat.zero_mod]
  rw [pow_mul] at h
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (Nat.two_pow_pos _) hk)
theorem dg_sum (X : ℕ) : ∀ n, X % (2 ^ 40) ^ n = ∑ k ∈ range n, dg X k * (2 ^ 40) ^ k
  | 0 => by rw [pow_zero, Nat.mod_one, sum_range_zero]
  | n + 1 => by rw [sum_range_succ, ← dg_sum X n, dg_eq X n, mul_comm _ ((2 ^ 40) ^ n)]; exact Nat.mod_pow_succ
/-- all bits below `28` -/
theorem compl28 {l : ℕ} (h : l < 2 ^ 28) : Nat.xor 268435455 l = 268435455 - l := by
  have e : (BitVec.ofNat 28 l ^^^ BitVec.allOnes 28).toNat = l ^^^ 268435455 := by
    rw [BitVec.toNat_xor, BitVec.toNat_allOnes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  rw [BitVec.xor_allOnes, BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at e
  show 268435455 ^^^ l = _
  rw [Nat.xor_comm, ← e]

/-! ### The masks -/
/-- lanes of the edges -/
def ev (k : ℕ) : Bool := Nat.blt k 4096 && Nat.beq (k / 64 % 2) 0
def chkJ : Bool := (List.range 4096).all fun k => Nat.beq (dg J0 k) (bif ev k && Nat.beq (k % 2) 0 then 1 else 0) && (Nat.beq (dg J k) (bif ev k then 1 else 0) && (Nat.beq (dg Mt k)
  (bif Nat.beq (k / 128) (k % 64 / 2) then 1099511627775 else 1098974756864) && (bif ev k then Nat.beq (Nat.xor k 65) (bif Nat.beq (k % 2) 0 then k + 65 else k + 63) else true)))
theorem chkJ_ok : chkJ = true := by decide +kernel
theorem J0_lt : J0 < 2 ^ (40 * 4096) := by decide +kernel
theorem J_lt : J < 2 ^ (40 * 4096) := by decide +kernel
theorem ev_iff {k : ℕ} : ev k = true ↔ k < 4096 ∧ k / 64 % 2 = 0 := by unfold ev; rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
theorem ev_big {k : ℕ} (h : 4096 ≤ k) : ev k = false := by rw [Bool.eq_false_iff]; intro j; have := (ev_iff.mp j).1; omega
theorem J0_dg (k : ℕ) : dg J0 k = bif ev k && Nat.beq (k % 2) 0 then 1 else 0 := by
  rcases Nat.lt_or_ge k 4096 with h | h
  · have := List.all_eq_true.mp chkJ_ok k (List.mem_range.mpr h)
    rw [Bool.and_eq_true] at this
    exact Nat.beq_eq.mp this.1
  · rw [dg_zero J0_lt h, ev_big h]; rfl
theorem J_dg (k : ℕ) : dg J k = bif ev k then 1 else 0 := by
  rcases Nat.lt_or_ge k 4096 with h | h
  · have := List.all_eq_true.mp chkJ_ok k (List.mem_range.mpr h)
    rw [Bool.and_eq_true, Bool.and_eq_true] at this
    exact Nat.beq_eq.mp this.2.1
  · rw [dg_zero J_lt h, ev_big h]; rfl
theorem Mt_dg {k : ℕ} (h : k < 4096) : dg Mt k = bif Nat.beq (k / 128) (k % 64 / 2) then 1099511627775 else 1098974756864 := by
  have := List.all_eq_true.mp chkJ_ok k (List.mem_range.mpr h)
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at this
  exact Nat.beq_eq.mp this.2.2.1
theorem xor_ev {k : ℕ} (h : ev k = true) : k ^^^ 65 = if k % 2 = 0 then k + 65 else k + 63 := by
  have := List.all_eq_true.mp chkJ_ok k (List.mem_range.mpr (ev_iff.mp h).1)
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, h, cond_true] at this
  have := Nat.beq_eq.mp this.2.2.2
  rw [show k ^^^ 65 = Nat.xor k 65 from rfl, this]
  by_cases c : k % 2 = 0
  · rw [if_pos c, c]; rfl
  · rw [if_neg c, Bool.eq_false_iff.mpr fun j => c (Nat.beq_eq.mp j)]; rfl
theorem mulJ {c : ℕ} (hc : c < 2 ^ 40) (k : ℕ) : dg (Nat.mul J c) k = bif ev k then c else 0 := by
  have e : Nat.mul J c = c * J := Nat.mul_comm _ _
  have b (j : ℕ) : c * dg J j < 2 ^ 40 := by rw [J_dg]; cases ev j; · simp
                                             · rw [cond_true, mul_one]; exact hc
  rw [e, dg_mul b, J_dg]; cases ev k <;> simp
theorem mulJ0 {c : ℕ} (hc : c < 2 ^ 40) (k : ℕ) : dg (Nat.mul J0 c) k = bif ev k && Nat.beq (k % 2) 0 then c else 0 := by
  have e : Nat.mul J0 c = c * J0 := Nat.mul_comm _ _
  have b (j : ℕ) : c * dg J0 j < 2 ^ 40 := by
    rw [J0_dg]; cases (ev j && Nat.beq (j % 2) 0)
    · simp
    · rw [cond_true, mul_one]; exact hc
  rw [e, dg_mul b, J0_dg]; cases (ev k && Nat.beq (k % 2) 0) <;> simp
theorem M0_dg (k : ℕ) : dg M0 k = bif ev k && Nat.beq (k % 2) 0 then 536870911 else 0 := by unfold M0; exact mulJ0 (by norm_num) k
theorem l_zero (a : ℕ) : Nat.land a 0 = 0 := Nat.and_zero a
theorem l29 (a : ℕ) : Nat.land a 536870911 = a % 536870912 := by
  have := Nat.and_two_pow_sub_one_eq_mod a 29
  rwa [show (2 : ℕ) ^ 29 = 536870912 by norm_num] at this
theorem l14 (a : ℕ) : Nat.land a 16383 = a % 16384 := Nat.and_two_pow_sub_one_eq_mod a 14
theorem lh (a : ℕ) : Nat.land a 268419072 = a / 16384 % 16384 * 16384 := by
  have e : (268419072 : ℕ) = 16383 <<< 14 := by decide
  have f : a / 16384 % 16384 * 16384 = ((a >>> 14) &&& (2 ^ 14 - 1)) <<< 14 := by rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [f, e]
  apply Nat.eq_of_testBit_eq
  intro i
  show (a &&& _).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases h : 14 ≤ i
  · rw [show 14 + (i - 14) = i by omega]
    simp only [h, ge_iff_le, decide_true, Bool.true_and]; rfl
  · simp only [h, ge_iff_le, decide_false, Bool.false_and, Bool.and_false]
/-- a present dart -/
def on (x : ℕ) : ℕ := x / 268435456 % 2
theorem pre_dg (E k : ℕ) : dg (pre E) k = bif ev k then on (dg E k) else 0 := by
  unfold pre
  rw [dg_land, J_dg]
  cases ev k with
  | false => exact l_zero _
  | true =>
    rw [cond_true, cond_true]
    have m1 (a : ℕ) : Nat.land a 1 = a % 2 := Nat.and_two_pow_sub_one_eq_mod a 1
    rw [m1]
    unfold on
    have h : (dg (Nat.shiftRight E 28) k).testBit 0 = (dg E k).testBit 28 := by
      rw [dg_bit, dg_bit]
      show (_ && (E >>> 28).testBit _) = _
      rw [Nat.testBit_shiftRight, Nat.add_comm 28]; rfl
    rw [Nat.testBit_zero, Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at h
    have e : (2 : ℕ) ^ 28 = 268435456 := by norm_num
    rw [e] at h
    omega
theorem on_le (x : ℕ) : on x ≤ 1 := by unfold on; omega
theorem opp_dg (Z k : ℕ) : dg (opp Z) k = bif ev k then dg Z (k ^^^ 65) % 536870912 else 0 := by
  have a (k : ℕ) : dg (Nat.land (Nat.shiftRight Z 2600) M0) k = bif ev k && Nat.beq (k % 2) 0 then dg Z (k + 65) % 536870912 else 0 := by
    rw [dg_land, M0_dg, show (2600 : ℕ) = 40 * 65 from rfl, dg_shr]
    cases (ev k && Nat.beq (k % 2) 0); exacts [l_zero _, l29 _]
  have b (k : ℕ) : dg (Nat.land (Nat.shiftRight Z 2560) M0) k = bif ev k && Nat.beq (k % 2) 0 then dg Z (k + 64) % 536870912 else 0 := by
    rw [dg_land, M0_dg, show (2560 : ℕ) = 40 * 64 from rfl, dg_shr]
    cases (ev k && Nat.beq (k % 2) 0); exacts [l_zero _, l29 _]
  have c (k : ℕ) : dg (Nat.shiftLeft (Nat.land (Nat.shiftRight Z 2560) M0) 40) k = bif ev k && Nat.beq (k % 2) 1 then dg Z (k + 63) % 536870912 else 0 := by
    cases k with
    | zero => rw [dg_shl0]; rfl
    | succ k =>
      rw [dg_shl, b]
      have e : (ev k && Nat.beq (k % 2) 0) = (ev (k + 1) && Nat.beq ((k + 1) % 2) 1) := by
        rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true, ev_iff, ev_iff, Nat.beq_eq, Nat.beq_eq]
        omega
      rw [e, show k + 1 + 63 = k + 64 by omega]
  have m (x : ℕ) : x % 536870912 < 536870912 := Nat.mod_lt _ (by norm_num)
  have h40 : (2 : ℕ) ^ 40 = 1099511627776 := by norm_num
  have h : ∀ j, dg (Nat.land (Nat.shiftRight Z 2600) M0) j + dg (Nat.shiftLeft (Nat.land (Nat.shiftRight Z 2560) M0) 40) j < 2 ^ 40 := by
    intro j
    rw [a, c, h40]
    have := m (dg Z (j + 65)); have := m (dg Z (j + 63))
    cases (ev j && Nat.beq (j % 2) 0) <;> cases (ev j && Nat.beq (j % 2) 1) <;> simp only [cond_true, cond_false] <;> omega
  have e : opp Z = Nat.land (Nat.shiftRight Z 2600) M0 + Nat.shiftLeft (Nat.land (Nat.shiftRight Z 2560) M0) 40 := rfl
  rw [e, dg_add h, a, c]
  cases i : ev k with
  | false => rfl
  | true =>
    rw [xor_ev i]
    rcases Nat.mod_two_eq_zero_or_one k with q | q
    · rw [q, if_pos rfl]; exact Nat.add_zero _
    · rw [q, if_neg one_ne_zero]; exact Nat.zero_add _

/-! ### The test of the edges -/
theorem le_r (a b : ℕ) : Nat.land a b ≤ b := Nat.and_le_right
theorem m28 {t : ℕ} (h : t < 536870912) (k : Nat.land t 268435456 = 268435456) : 268435456 ≤ t := by
  by_contra c
  have c : t < 2 ^ 28 := by rw [show (2 : ℕ) ^ 28 = 268435456 by norm_num]; omega
  have e : Nat.land t (2 ^ 28) = 0 := by
    show t &&& 2 ^ 28 = 0
    rw [Nat.and_two_pow, Nat.testBit_lt_two_pow c]; rfl
  rw [show (2 : ℕ) ^ 28 = 268435456 by norm_num] at e
  omega
/-- what the test says about one edge: `a`, `b` the lanes of its darts, `s` the sum of the multipliers -/
structure EdL (z h a b s : ℕ) : Prop where
  hh : a / 16384 % 16384 * 16384 + h * on b = b / 16384 % 16384 * 16384 + h * on a
  ld : s + 8192 * (on a + on b) ≤ a % 16384 + b % 16384 + z * (on a + on b)
theorem edT2_ok {S z h E O : ℕ} (hz : z ≤ 8192) (hh : h < 268435456) (hS : ∀ k, dg S k < 1048576) (hO : ∀ k, dg O k < 536870912) (t : edT2 S z h E O (pre E) (pre O) = true) {k : ℕ} (hk : ev k = true) : EdL z h (dg E k) (dg O k) (dg S k) := by
  obtain ⟨t1, t2⟩ := and2_iff.mp t
  have t1 := beq_iff.mp t1
  have t2 := beq_iff.mp t2
  have T : (2 : ℕ) ^ 40 = 1099511627776 := by norm_num
  have g (a b : ℕ) : Nat.mul a b = b * a := Nat.mul_comm a b
  have pl (E j : ℕ) : dg (pre E) j ≤ 1 := by rw [pre_dg]; cases ev j; exacts [Nat.zero_le _, on_le _]
  have mh (j : ℕ) : dg Mh j = bif ev j then 268419072 else 0 := by unfold Mh; exact mulJ (by norm_num) j
  have mx (j : ℕ) : dg Mx j = bif ev j then 16383 else 0 := by unfold Mx; exact mulJ (by norm_num) j
  have ml (j : ℕ) : dg Ml j = bif ev j then 268435455 else 0 := by unfold Ml; exact mulJ (by norm_num) j
  have mb (j : ℕ) : dg Mb j = bif ev j then 268435456 else 0 := by unfold Mb; exact mulJ (by norm_num) j
  constructor
  · have d (E Q : ℕ) : dg (Nat.add (Nat.land E Mh) (Nat.mul (pre Q) h)) k = dg E k / 16384 % 16384 * 16384 + h * on (dg Q k) := by
      have m (j : ℕ) : dg (Nat.mul (pre Q) h) j = h * dg (pre Q) j := by
        rw [g]; exact dg_mul (fun i => by have := Nat.mul_le_mul_left h (pl Q i); rw [T]; omega) j
      have a : ∀ j, dg (Nat.land E Mh) j + dg (Nat.mul (pre Q) h) j < 2 ^ 40 := fun j => by
        have b1 : dg (Nat.land E Mh) j ≤ 268419072 := by rw [dg_land, mh]; refine (le_r _ _).trans ?_; cases ev j; exacts [Nat.zero_le _, le_rfl]
        have b2 := Nat.mul_le_mul_left h (pl Q j)
        rw [m, T]; omega
      have e : Nat.add (Nat.land E Mh) (Nat.mul (pre Q) h) = Nat.land E Mh + Nat.mul (pre Q) h := rfl
      rw [e, dg_add a, m, dg_land, mh, pre_dg, hk, cond_true, cond_true, lh]
    have t := congrArg (fun X => dg X k) t1
    rwa [d, d] at t
  · have pq (j : ℕ) : dg (Nat.add (pre E) (pre O)) j = dg (pre E) j + dg (pre O) j :=
      dg_add (fun i => by have := pl E i; have := pl O i; rw [T]; omega) j
    have b (c : ℕ) (hc : c ≤ 8192) (i : ℕ) : c * (dg (pre E) i + dg (pre O) i) ≤ 16384 := by
      have := pl E i; have := pl O i
      calc c * (dg (pre E) i + dg (pre O) i) ≤ 8192 * 2 := Nat.mul_le_mul hc (by omega)
        _ = 16384 := by norm_num
    have mz (j : ℕ) : dg (Nat.mul z (Nat.add (pre E) (pre O))) j = z * (dg (pre E) j + dg (pre O) j) := by
      rw [← pq]; exact dg_mul (fun i => by rw [pq, T]; have := b z hz i; omega) j
    have m8 (j : ℕ) : dg (Nat.mul 8192 (Nat.add (pre E) (pre O))) j = 8192 * (dg (pre E) j + dg (pre O) j) := by
      rw [← pq]; exact dg_mul (fun i => by rw [pq, T]; have := b 8192 le_rfl i; omega) j
    have xx (X j : ℕ) : dg (Nat.land X Mx) j ≤ 16383 := by rw [dg_land, mx]; refine (le_r _ _).trans ?_; cases ev j; exacts [Nat.zero_le _, le_rfl]
    have a1 (j : ℕ) : dg (Nat.add (Nat.land E Mx) (Nat.land O Mx)) j = dg (Nat.land E Mx) j + dg (Nat.land O Mx) j :=
      dg_add (fun i => by have := xx E i; have := xx O i; rw [T]; omega) j
    have a2 (j : ℕ) : dg (Nat.add (Nat.add (Nat.land E Mx) (Nat.land O Mx)) (Nat.mul z (Nat.add (pre E) (pre O)))) j = dg (Nat.land E Mx) j + dg (Nat.land O Mx) j + z * (dg (pre E) j + dg (pre O) j) := by
      rw [← a1, ← mz]
      exact dg_add (fun i => by rw [a1, mz, T]; have := xx E i; have := xx O i; have := b z hz i; omega) j
    have a3 (j : ℕ) : dg (Nat.add S (Nat.mul 8192 (Nat.add (pre E) (pre O)))) j = dg S j + 8192 * (dg (pre E) j + dg (pre O) j) := by
      rw [← m8]
      exact dg_add (fun i => by rw [m8, T]; have := hS i; have := b 8192 le_rfl i; omega) j
    have a4 (j : ℕ) : dg (Nat.xor Ml (Nat.add S (Nat.mul 8192 (Nat.add (pre E) (pre O))))) j < 268435456 := by
      rw [dg_xor, a3, show (268435456 : ℕ) = 2 ^ 28 by norm_num]
      refine Nat.xor_lt_two_pow ?_ ?_
      · rw [ml]; cases ev j <;> norm_num
      · have := hS j; have := b 8192 le_rfl j; rw [show (2 : ℕ) ^ 28 = 268435456 by norm_num]; omega
    have jl (j : ℕ) : dg J j ≤ 1 := by rw [J_dg]; cases ev j; exacts [Nat.zero_le _, le_rfl]
    have a5 (j : ℕ) : dg (Nat.add J (Nat.xor Ml (Nat.add S (Nat.mul 8192 (Nat.add (pre E) (pre O)))))) j = dg J j + dg (Nat.xor Ml (Nat.add S (Nat.mul 8192 (Nat.add (pre E) (pre O))))) j :=
      dg_add (fun i => by have := jl i; have := a4 i; rw [T]; omega) j
    have a6 : dg (Nat.add (Nat.add (Nat.add (Nat.land E Mx) (Nat.land O Mx)) (Nat.mul z (Nat.add (pre E) (pre O)))) (Nat.add J (Nat.xor Ml (Nat.add S (Nat.mul 8192 (Nat.add (pre E) (pre O))))))) k =
        dg (Nat.land E Mx) k + dg (Nat.land O Mx) k + z * (dg (pre E) k + dg (pre O) k) + (dg J k + dg (Nat.xor Ml (Nat.add S (Nat.mul 8192 (Nat.add (pre E) (pre O))))) k) := by
      rw [← a2, ← a5]
      exact dg_add (fun i => by rw [a2, a5, T]; have := xx E i; have := xx O i; have := b z hz i; have := jl i; have := a4 i; omega) k
    have t := congrArg (fun X => dg X k) t2
    rw [dg_land, a6, mb, hk, cond_true] at t
    have s0 := hS k
    have b0 := b 8192 le_rfl k
    have t := m28 (by have := xx E k; have := xx O k; have := b z hz k; have := jl k; have := a4 k; omega) t
    rw [dg_xor, a3, ml, hk, cond_true, compl28 (by rw [show (2 : ℕ) ^ 28 = 268435456 by norm_num]; omega), J_dg, hk, cond_true, dg_land, dg_land, mx, hk, cond_true, l14, l14] at t
    rw [pre_dg, pre_dg, hk, cond_true, cond_true] at t b0
    omega
/-- **The test of the edges**: lanes below `2^29`, empty lanes for codes with one line only, and `EdL` for every edge -/
theorem edT_ok {Z S z h : ℕ} (hz : z ≤ 8192) (hh : h < 268435456) (hS : ∀ k, dg S k < 1048576) (hZ : Z < 2 ^ (40 * 4096)) (t : edT Z S z h = true) :
    (∀ k, dg Z k < 536870912) ∧ (∀ k < 4096, k / 128 = k % 64 / 2 → dg Z k = 0) ∧ ∀ k, ev k = true → EdL z h (dg Z k) (dg Z (k ^^^ 65)) (dg S k) := by
  obtain ⟨t0, t⟩ := and2_iff.mp t
  have t0 := beq_iff.mp t0
  have z0 (k : ℕ) : Nat.land (dg Z k) (dg Mt k) = 0 := by rw [← dg_land, t0, dg_eq, Nat.zero_div, Nat.zero_mod]
  have b (k : ℕ) (i : ℕ) (h : (dg Mt k).testBit i = true) : (dg Z k).testBit i = false := by
    have e : (dg Z k &&& dg Mt k).testBit i = false := by rw [show dg Z k &&& dg Mt k = 0 from z0 k, Nat.zero_testBit]
    rw [Nat.testBit_and, h, Bool.and_true] at e
    exact e
  have T : (2 : ℕ) ^ 29 = 536870912 := by norm_num
  have f : (1099511627775 : ℕ) = 2 ^ 40 - 1 := by norm_num
  have l1 (k : ℕ) : dg Z k < 536870912 := by
    rcases Nat.lt_or_ge k 4096 with hk | hk
    · rw [← T]
      refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
      rcases Nat.lt_or_ge i 40 with h40 | h40
      · refine b k i ?_
        rw [Mt_dg hk]
        cases Nat.beq (k / 128) (k % 64 / 2)
        · rw [cond_false]
          have c : ∀ i < 40, 29 ≤ i → Nat.testBit 1098974756864 i = true := by decide
          exact c i h40 hi
        · rw [cond_true, f, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h40
      · rw [dg_bit, decide_eq_false (Nat.not_lt.mpr h40), Bool.false_and]
    · rw [dg_zero hZ hk]; norm_num
  refine ⟨l1, fun k hk e => ?_, fun k hk => ?_⟩
  · have m := Mt_dg hk
    rw [Nat.beq_eq.mpr e, cond_true] at m
    have q := z0 k
    rw [m] at q
    have r : Nat.land (dg Z k) 1099511627775 = dg Z k % 2 ^ 40 := Nat.and_two_pow_sub_one_eq_mod _ 40
    rw [r, Nat.mod_eq_of_lt (dg_lt Z k)] at q
    exact q
  · have o (j : ℕ) : dg (opp Z) j < 536870912 := by rw [opp_dg]; cases ev j; exacts [by norm_num, Nat.mod_lt _ (by norm_num)]
    have r := edT2_ok hz hh hS o t hk
    rwa [opp_dg, hk, cond_true, Nat.mod_eq_of_lt (l1 _)] at r
end Lines.Forbid.G
end
