import Lines.ForbidFK
import Lines.ForbidCase

/-! # Digits of long numbers -/

noncomputable section
open Finset
namespace Lines.Forbid

theorem mask63 (x : ℕ) : Nat.land x 63 = x % 64 := Nat.and_two_pow_sub_one_eq_mod x 6
theorem mask1 (x : ℕ) : Nat.land x 1 = x % 2 := Nat.and_two_pow_sub_one_eq_mod x 1
theorem mask15 (x : ℕ) : Nat.land x 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
theorem mask31 (x : ℕ) : Nat.land x 31 = x % 32 := Nat.and_two_pow_sub_one_eq_mod x 5
theorem mask255 (x : ℕ) : Nat.land x 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8
theorem mask4095 (x : ℕ) : Nat.land x 4095 = x % 4096 := Nat.and_two_pow_sub_one_eq_mod x 12
theorem mask14 (x : ℕ) : Nat.land x 16383 = x % 16384 := Nat.and_two_pow_sub_one_eq_mod x 14
theorem mask15b (x : ℕ) : Nat.land x 32767 = x % 32768 := Nat.and_two_pow_sub_one_eq_mod x 15
theorem mask16 (x : ℕ) : Nat.land x 65535 = x % 65536 := Nat.and_two_pow_sub_one_eq_mod x 16
theorem mask20 (x : ℕ) : Nat.land x 1048575 = x % 1048576 := Nat.and_two_pow_sub_one_eq_mod x 20
theorem mask40 (x : ℕ) : Nat.land x 1099511627775 = x % 1099511627776 := Nat.and_two_pow_sub_one_eq_mod x 40
theorem mask42 (x : ℕ) : Nat.land x 4398046511103 = x % 4398046511104 := Nat.and_two_pow_sub_one_eq_mod x 42
theorem mask64 (x : ℕ) : Nat.land x 18446744073709551615 = x % 18446744073709551616 := Nat.and_two_pow_sub_one_eq_mod x 64
theorem shr (x k : ℕ) : Nat.shiftRight x k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k
theorem shl (x k : ℕ) : Nat.shiftLeft x k = x * 2 ^ k := Nat.shiftLeft_eq x k
theorem put_eq (w x k : ℕ) : put w x k = x * 2 ^ (w * k) := shl _ _
theorem dig_eq (w T k : ℕ) : dig w (2 ^ w - 1) T k = T / 2 ^ (w * k) % 2 ^ w := by
  show Nat.land (Nat.shiftRight T (w * k)) (2 ^ w - 1) = _
  rw [shr]; exact Nat.and_two_pow_sub_one_eq_mod _ w

/-! ### The sum of a list by the places of its elements -/
variable {α : Type*}
/-- the elements at the place `k` -/
def at_ (f g : α → ℕ) (l : List α) (k : ℕ) : ℕ := (l.map fun a => if f a = k then g a else 0).sum
/-- the number with these digits -/
def num (w : ℕ) (f g : α → ℕ) (l : List α) : ℕ := (l.map fun a => g a * 2 ^ (w * f a)).sum
theorem at_nil (f g : α → ℕ) (k : ℕ) : at_ f g [] k = 0 := rfl
theorem at_cons (f g : α → ℕ) (a : α) (l : List α) (k : ℕ) : at_ f g (a :: l) k = (if f a = k then g a else 0) + at_ f g l k := by unfold at_; rw [List.map_cons, List.sum_cons]
theorem num_nil (w : ℕ) (f g : α → ℕ) : num w f g [] = 0 := rfl
theorem num_cons (w : ℕ) (f g : α → ℕ) (a : α) (l : List α) : num w f g (a :: l) = g a * 2 ^ (w * f a) + num w f g l := by unfold num; rw [List.map_cons, List.sum_cons]
theorem at_append (f g : α → ℕ) (l m : List α) (k : ℕ) : at_ f g (l ++ m) k = at_ f g l k + at_ f g m k := by unfold at_; rw [List.map_append, List.sum_append]
theorem num_append (w : ℕ) (f g : α → ℕ) (l m : List α) : num w f g (l ++ m) = num w f g l + num w f g m := by unfold num; rw [List.map_append, List.sum_append]
theorem at_le (f g : α → ℕ) (l : List α) (k : ℕ) : at_ f g l k ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => rw [at_cons, List.map_cons, List.sum_cons]; split_ifs <;> omega
theorem at_one (f : α → ℕ) (l : List α) (k : ℕ) : at_ f (fun _ => 1) l k = l.countP fun a => Nat.beq (f a) k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [at_cons, List.countP_cons, ih]
    by_cases h : f a = k
    · rw [if_pos h, if_pos (Nat.beq_eq.mpr h)]; omega
    · rw [if_neg h, if_neg (fun j => h (Nat.beq_eq.mp j))]; omega

theorem digits (B : ℕ) (hB : 0 < B) : ∀ (n : ℕ) (s : ℕ → ℕ), (∀ k, s k < B) → ∀ k < n, (∑ j ∈ range n, s j * B ^ j) / B ^ k % B = s k
  | 0, _, _, k, h => absurd h (Nat.not_lt_zero k)
  | n + 1, s, hs, k, h => by
    have e : ∑ j ∈ range (n + 1), s j * B ^ j = B * (∑ j ∈ range n, s (j + 1) * B ^ j) + s 0 := by
      rw [sum_range_succ', pow_zero, mul_one, mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [e]
    cases k with
    | zero => rw [pow_zero, Nat.div_one, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (hs 0)
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hB, Nat.div_eq_of_lt (hs 0), add_zero]
      exact digits B hB n (fun j => s (j + 1)) (fun j => hs _) k (by omega)

/-- **the digits of the sum** -/
theorem num_dig (w : ℕ) (f g : α → ℕ) (l : List α) (h : ∀ k, at_ f g l k < 2 ^ w) (k : ℕ) : num w f g l / 2 ^ (w * k) % 2 ^ w = at_ f g l k := by
  have key (n : ℕ) : ∀ l : List α, (∀ a ∈ l, f a < n) → num w f g l = ∑ j ∈ range n, at_ f g l j * (2 ^ w) ^ j := by
    intro l
    induction l with
    | nil => intro _; rw [num_nil]; symm; exact sum_eq_zero fun j _ => by rw [at_nil, zero_mul]
    | cons a l ih =>
      intro h
      rw [num_cons, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
      have e (j : ℕ) : at_ f g (a :: l) j * (2 ^ w) ^ j = (if f a = j then g a * (2 ^ w) ^ j else 0) + at_ f g l j * (2 ^ w) ^ j := by
        rw [at_cons, add_mul]; congr 1; split_ifs <;> simp
      rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_ite_eq, if_pos (mem_range.mpr (h a List.mem_cons_self)), pow_mul]
  have big : ∀ a ∈ l, f a < k + (l.map f).sum + 1 := fun a ha => by
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := f) ha)
    omega
  rw [key _ l big, pow_mul]
  exact digits _ (Nat.two_pow_pos w) _ _ h k (by omega)
theorem dig_num (w : ℕ) (f g : α → ℕ) (l : List α) (h : ∀ k, at_ f g l k < 2 ^ w) (k : ℕ) : dig w (2 ^ w - 1) (num w f g l) k = at_ f g l k := by
  rw [dig_eq]; exact num_dig w f g l h k

theorem and2_iff {a b : Bool} : Tammes.FaceK.and2 a b = true ↔ a = true ∧ b = true := an_iff
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := Iff.of_eq Nat.blt_eq
theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := Iff.of_eq Nat.ble_eq
theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq
theorem brec {β : Type*} (b : Bool) (x y : β) : (Bool.rec (motive := fun _ => β) x y b : β) = if b = true then y else x := by cases b <;> rfl
end Lines.Forbid
end
