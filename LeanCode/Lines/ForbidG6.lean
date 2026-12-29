import Lines.ForbidG5

/-! # The cheaper rows: number of edges at a vertex, the lanes of a list of sides -/

noncomputable section
open Finset
namespace Lines.Forbid.G
local notation "dg" => dig 40 1099511627775

/-! ### Number of edges at a vertex -/
theorem dsum (b X : ℕ) : ∀ n, X % b ^ n = ∑ k ∈ range n, (X / b ^ k % b) * b ^ k
  | 0 => by rw [pow_zero, Nat.mod_one, sum_range_zero]
  | n + 1 => by rw [sum_range_succ, ← dsum b X n, mul_comm _ (b ^ n)]; exact Nat.mod_pow_succ
theorem dcong (c : ℕ) (d : ℕ → ℕ) (n : ℕ) : (∑ k ∈ range n, d k * (c + 1) ^ k) % c = (∑ k ∈ range n, d k) % c := by
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (range n) c d]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.mul_mod, Nat.pow_mod, Nat.add_mod_left, ← Nat.pow_mod, one_pow, ← Nat.mul_mod, mul_one]
/-- presence of an edge -/
def eE (Z k : ℕ) : ℕ := bif ev k then (if on (dg Z k) = 1 ∨ on (dg (opp Z) k) = 1 then 1 else 0) else 0
theorem eE_le (Z k : ℕ) : eE Z k ≤ 1 := by unfold eE; cases ev k; exacts [Nat.zero_le _, by rw [cond_true]; split_ifs <;> simp]
theorem edE_dg (Z k : ℕ) : dg (edE Z) k = eE Z k := by
  unfold edE eE
  rw [dg_lor, pre_dg, pre_dg]
  cases ev k with
  | false => simp only [cond_false]; decide
  | true =>
    simp only [cond_true]
    have := on_le (dg Z k); have := on_le (dg (opp Z) k)
    generalize on (dg Z k) = a at *
    generalize on (dg (opp Z) k) = b at *
    interval_cases a <;> interval_cases b <;> rfl
theorem pre_lt (E : ℕ) : pre E < 2 ^ (40 * 4096) := lt_of_le_of_lt (le_r _ _) J_lt
theorem edE_lt (Z : ℕ) : edE Z < 2 ^ (40 * 4096) := Nat.or_lt_two_pow (pre_lt _) (pre_lt _)
theorem dg_mod {X n k : ℕ} (h : k < n) : dg (X % 2 ^ (40 * n)) k = dg X k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [dg_bit, dg_bit, Nat.testBit_mod_two_pow]
  by_cases c : i < 40
  · rw [decide_eq_true (show 40 * k + i < 40 * n by omega), Bool.true_and]
  · rw [decide_eq_false c, Bool.false_and, Bool.false_and]
/-- the sum of the lanes -/
theorem mod_le (X n : ℕ) : X % 2 ^ (40 * n) % 1099511627775 ≤ ∑ k ∈ range n, dg X k := by
  have e : X % 2 ^ (40 * n) = ∑ k ∈ range n, dg X k * (1099511627775 + 1) ^ k := by
    have := dg_sum X n
    rw [← pow_mul] at this
    rw [this, show 1099511627775 + 1 = 2 ^ 40 by norm_num]
  rw [e, dcong]
  exact Nat.mod_le _ _
/-- the block number `i` of 128 lanes -/
def bE (Z i : ℕ) : ℕ := edE Z / (2 ^ 5120) ^ i % 2 ^ 5120
theorem bE_dg (Z i j : ℕ) : dg (bE Z i) j = if j < 64 then eE Z (128 * i + j) else 0 := by
  have h : dg (bE Z i) j = if j < 128 then dg (edE Z) (128 * i + j) else 0 := by
    apply Nat.eq_of_testBit_eq
    intro t
    unfold bE
    rw [dg_bit, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    split_ifs with c
    · rw [dg_bit]
      by_cases c' : t < 40
      · rw [decide_eq_true (show 40 * j + t < 5120 by omega), Bool.true_and, show 40 * j + t + 5120 * i = 40 * (128 * i + j) + t by ring]
      · rw [decide_eq_false c', Bool.false_and, Bool.false_and]
    · rw [decide_eq_false (show ¬40 * j + t < 5120 by omega), Bool.false_and, Bool.and_false, Nat.zero_testBit]
  rw [h]
  split_ifs with a b b
  · exact edE_dg _ _
  · rw [edE_dg]; unfold eE
    have : ev (128 * i + j) = false := by rw [Bool.eq_false_iff]; intro k; have := (ev_iff.mp k).2; omega
    rw [this]; rfl
  · omega
  · rfl
theorem bE_lt (Z i : ℕ) : bE Z i < 2 ^ 2560 := by
  refine Nat.lt_pow_two_of_testBit _ fun s hs => ?_
  have h : (dg (bE Z i) (s / 40)).testBit (s % 40) = false := by rw [bE_dg, if_neg (by omega), Nat.zero_testBit]
  rw [dg_bit, decide_eq_true (Nat.mod_lt _ (by norm_num)), Bool.true_and, Nat.div_add_mod] at h
  exact h
theorem p_big (m : ℕ) (h : 6 ≤ m) : 32 * 2 ^ m + 1 < 2 ^ (2 * m) := by
  have h6 : 2 ^ 6 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h
  rw [two_mul, pow_add]
  generalize 2 ^ m = q at *
  nlinarith
theorem edC_eq (Z : ℕ) : edC Z = ∑ i ∈ range 32, bE Z i := by
  have e : edE Z = edE Z % (2 ^ 5120) ^ 32 := by rw [← pow_mul]; exact (Nat.mod_eq_of_lt (edE_lt Z)).symm
  have p : 1 ≤ 2 ^ 5120 := Nat.one_le_two_pow
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' p
  have u : edC Z = edE Z % c := by
    have q {a b : ℕ} (h : a = b + 1) : Nat.sub a 1 = b := by subst h; rfl
    have : Nat.sub (Nat.pow 2 5120) 1 = c := q hc
    unfold edC; rw [this]; rfl
  have s : ∑ i ∈ range 32, bE Z i < c := by
    have a : ∑ i ∈ range 32, bE Z i ≤ ∑ _i ∈ range 32, 2 ^ 2560 := sum_le_sum fun i _ => (bE_lt Z i).le
    rw [sum_const, card_range, smul_eq_mul] at a
    have b := p_big 2560 (by norm_num)
    rw [show 2 * 2560 = 5120 by norm_num, hc] at b
    omega
  have f := dsum (2 ^ 5120) (edE Z) 32
  rw [← e] at f
  have f : edE Z = ∑ k ∈ range 32, bE Z k * (c + 1) ^ k := by rw [← hc]; exact f
  rw [u, f, dcong, Nat.mod_eq_of_lt s]
theorem sum_dg (f : ℕ → ℕ) (h : ∀ i j, dg (f i) j ≤ 1) : ∀ n ≤ 1000, ∀ j, dg (∑ i ∈ range n, f i) j = ∑ i ∈ range n, dg (f i) j ∧ ∑ i ∈ range n, dg (f i) j ≤ n
  | 0, _, j => by rw [sum_range_zero, sum_range_zero, dg_eq, Nat.zero_div, Nat.zero_mod]; exact ⟨rfl, le_rfl⟩
  | n + 1, hn, j => by
    have ih := sum_dg f h n (by omega)
    rw [sum_range_succ, sum_range_succ, dg_add, (ih j).1]
    · have := (ih j).2; have := h n j; exact ⟨rfl, by omega⟩
    · intro i
      have := (ih i).2; have := h n i
      rw [(ih i).1, show (2 : ℕ) ^ 40 = 1099511627776 by norm_num]; omega
theorem edC_dg (Z j : ℕ) : dg (edC Z) j = if j < 64 then ∑ i ∈ range 32, eE Z (128 * i + j) else 0 := by
  rw [edC_eq, (sum_dg (bE Z) (fun i j => by rw [bE_dg]; split_ifs; exacts [eE_le _ _, Nat.zero_le _]) 32 (by norm_num) j).1]
  split_ifs with h
  · exact sum_congr rfl fun i _ => by rw [bE_dg, if_pos h]
  · exact sum_eq_zero fun i _ => by rw [bE_dg, if_neg h]
theorem edN_le (Z v : ℕ) : edN Z v ≤ (∑ k ∈ range 4096 with k / 128 = v, eE Z k) + ∑ k ∈ range 4096 with k % 64 / 2 = v, eE Z k := by
  have a (X i m : ℕ) : Nat.mod (Nat.land (Nat.shiftRight X (40 * i)) (Nat.sub (Nat.pow 2 (40 * m)) 1)) 1099511627775 ≤ ∑ k ∈ range m, dg X (k + i) := by
    have e : Nat.land (Nat.shiftRight X (40 * i)) (Nat.sub (Nat.pow 2 (40 * m)) 1) = Nat.shiftRight X (40 * i) % 2 ^ (40 * m) := Nat.and_two_pow_sub_one_eq_mod _ _
    rw [e]
    refine (mod_le _ m).trans (le_of_eq (sum_congr rfl fun k _ => dg_shr _ _ _))
  unfold edN
  rw [show (2560 : ℕ) = 40 * 64 from rfl, show (Nat.pow 2 80) = Nat.pow 2 (40 * 2) from rfl]
  refine Nat.add_le_add ?_ ?_
  · have e : Nat.mul 5120 v = 40 * (128 * v) := by show 5120 * v = _; ring
    rw [e]
    refine (a (edE Z) (128 * v) 64).trans ?_
    rcases Nat.lt_or_ge v 32 with h | h
    · have e : ∑ k ∈ range 64, dg (edE Z) (k + 128 * v) = ∑ k ∈ (range 64).image (fun k => k + 128 * v), eE Z k := by
        rw [sum_image fun x _ y _ h => Nat.add_right_cancel h]; exact sum_congr rfl fun k _ => edE_dg _ _
      rw [e]
      refine sum_le_sum_of_subset fun k hk => ?_
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      rw [mem_range] at hj
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
    · rw [sum_eq_zero fun k _ => ?_]; · exact Nat.zero_le _
      rw [edE_dg]; unfold eE; rw [ev_big (by omega)]; rfl
  · have e : Nat.mul 80 v = 40 * (2 * v) := by show 80 * v = _; ring
    rw [e]
    refine (a (edC Z) (2 * v) 2).trans ?_
    rcases Nat.lt_or_ge v 32 with h | h
    · have e : ∑ k ∈ range 2, dg (edC Z) (k + 2 * v) = ∑ k ∈ (range 2 ×ˢ range 32).image (fun p : ℕ × ℕ => 128 * p.2 + (p.1 + 2 * v)), eE Z k := by
        rw [sum_image, sum_product' (range 2) (range 32) fun b i => eE Z (128 * i + (b + 2 * v))]
        · exact sum_congr rfl fun k hk => by rw [edC_dg, if_pos (by rw [mem_range] at hk; omega)]
        · intro x hx y hy h
          have hx := (mem_product.mp hx).1; have hy := (mem_product.mp hy).1
          rw [mem_range] at hx hy
          dsimp only at h
          exact Prod.ext (by omega) (by omega)
      rw [e]
      refine sum_le_sum_of_subset fun k hk => ?_
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      obtain ⟨h1, h2⟩ := mem_product.mp hj
      rw [mem_range] at h1 h2
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
    · rw [sum_eq_zero fun k _ => ?_]; · exact Nat.zero_le _
      rw [edC_dg, if_neg (by omega)]

/-! ### The lanes of a list of sides -/
theorem at_cnt : ∀ (l : List (ℕ × ℕ)) (k : ℕ), 268435456 * (l.map Prod.fst).count k ≤ at_ Prod.fst lnV l k
  | [], _ => le_rfl
  | a :: l, k => by
    have ih := at_cnt l k
    rw [at_cons, List.map_cons, List.count_cons]
    by_cases h : a.1 = k
    · rw [if_pos h, if_pos (beq_iff_eq.mpr h)]; have : lnV a = 268435456 + a.2 := rfl; omega
    · rw [if_neg h, if_neg fun j => h (beq_iff_eq.mp j)]; omega
theorem at_out : ∀ (l : List (ℕ × ℕ)) (k : ℕ), k ∉ l.map Prod.fst → at_ Prod.fst lnV l k = 0
  | [], _, _ => rfl
  | a :: l, k, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [at_cons, if_neg fun j => h.1 j.symm, at_out l k h.2]
theorem at_in : ∀ {l : List (ℕ × ℕ)}, (l.map Prod.fst).Nodup → ∀ e ∈ l, at_ Prod.fst lnV l e.1 = lnV e
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, nd, e, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    rw [at_cons]
    rcases List.mem_cons.mp h with rfl | h
    · rw [if_pos rfl, at_out l _ nd.1, add_zero]
    · rw [if_neg fun j => nd.1 (by rw [j]; exact List.mem_map_of_mem h), at_in nd.2 e h, zero_add]
theorem num_lt40 : ∀ (l : List (ℕ × ℕ)), (∀ e ∈ l, e.1 < 4096 ∧ e.2 < 268435456) → num 40 Prod.fst lnV l ≤ l.length * 536870912 * 2 ^ (40 * 4095)
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    have ih := num_lt40 l fun e he => h e (List.mem_cons_of_mem _ he)
    obtain ⟨h1, h2⟩ := h a List.mem_cons_self
    rw [num_cons, List.length_cons]
    have p : 2 ^ (40 * a.1) ≤ 2 ^ (40 * 4095) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have q : lnV a ≤ 536870912 := by unfold lnV; omega
    have := Nat.mul_le_mul q p
    generalize 2 ^ (40 * 4095) = P at *
    nlinarith
theorem sides_lt {l : List (ℕ × ℕ)} (h : ∀ e ∈ l, e.1 < 4096 ∧ e.2 < 268435456) (n : l.length ≤ 240) : num 40 Prod.fst lnV l < 2 ^ (40 * 4096) := by
  refine lt_of_le_of_lt (num_lt40 l h) ?_
  have e : 2 ^ (40 * 4096) = 2 ^ 40 * 2 ^ (40 * 4095) := by rw [← pow_add]
  have p : 0 < 2 ^ (40 * 4095) := Nat.two_pow_pos _
  rw [e]
  generalize 2 ^ (40 * 4095) = P at *
  have : l.length * 536870912 < 2 ^ 40 := by rw [show (2 : ℕ) ^ 40 = 1099511627776 by norm_num]; omega
  exact Nat.mul_lt_mul_of_pos_right this p
theorem at_len : ∀ (l : List (ℕ × ℕ)), (∀ e ∈ l, e.2 < 268435456) → ∀ k, at_ Prod.fst lnV l k ≤ l.length * 536870912
  | [], _, _ => Nat.zero_le _
  | a :: l, h, k => by
    have ih := at_len l (fun e he => h e (List.mem_cons_of_mem _ he)) k
    have := h a List.mem_cons_self
    rw [at_cons, List.length_cons]
    unfold lnV at *
    split_ifs <;> omega
theorem sides_dg {l : List (ℕ × ℕ)} (h : ∀ e ∈ l, e.2 < 268435456) (n : l.length ≤ 240) (k : ℕ) : dg (num 40 Prod.fst lnV l) k = at_ Prod.fst lnV l k := by
  rw [show (1099511627775 : ℕ) = 2 ^ 40 - 1 by norm_num]
  refine dig_num 40 _ _ _ (fun k => lt_of_le_of_lt (at_len l h k) ?_) k
  rw [show (2 : ℕ) ^ 40 = 1099511627776 by norm_num]; omega
/-- the lanes below `2^29`: every code once, and the lane of every side -/
theorem sides_ok {l : List (ℕ × ℕ)} (h : ∀ k, at_ Prod.fst lnV l k < 536870912) : (l.map Prod.fst).Nodup ∧ ∀ e ∈ l, at_ Prod.fst lnV l e.1 = 268435456 + e.2 := by
  have nd : (l.map Prod.fst).Nodup := List.nodup_iff_count_le_one.mpr fun k => by have := at_cnt l k; have := h k; omega
  exact ⟨nd, at_in nd⟩
end Lines.Forbid.G
end
#print axioms Lines.Forbid.G.edN_le
#print axioms Lines.Forbid.G.edT_ok
