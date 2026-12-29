import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Lanes of a long number

`lan b n f`: the number with the `n` lanes `f 0, f 1, …` of `b` bits. Sums, multiples, differences and `and` of such numbers are again of this form; `lan_get` reads a lane, `lan_sum`: modulo `2^b - 1`
the number is the sum of its lanes. -/

namespace Tammes.CertK.Row

def lan (b : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f 0 + 2 ^ b * lan b n fun i => f (i + 1)

variable {b : ℕ}
theorem lan_congr : ∀ {n : ℕ} {f g : ℕ → ℕ}, (∀ i < n, f i = g i) → lan b n f = lan b n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    unfold lan; rw [h 0 (by omega), lan_congr (n := n) fun i hi => h (i + 1) (by omega)]
theorem lan_add : ∀ (n : ℕ) (f g : ℕ → ℕ), lan b n f + lan b n g = lan b n fun i => f i + g i
  | 0, _, _ => rfl
  | n + 1, f, g => by unfold lan; rw [← lan_add n]; ring
theorem lan_mul (c : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), c * lan b n f = lan b n fun i => c * f i
  | 0, _ => rfl
  | n + 1, f => by unfold lan; rw [← lan_mul c n]; ring
theorem lan_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) : lan b n f - lan b n g = lan b n fun i => f i - g i := by
  have : lan b n f = (lan b n fun i => f i - g i) + lan b n g := by rw [lan_add]; exact lan_congr fun i hi => by have := h i hi; omega
  omega
theorem and_split (X : ℕ) {u : ℕ} (v : ℕ) (hu : u < 2 ^ b) : X &&& (u + 2 ^ b * v) = (X &&& u) + 2 ^ b * ((X >>> b) &&& v) := by
  have hx : X &&& u < 2 ^ b := Nat.and_lt_two_pow _ hu
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, add_comm u, add_comm (X &&& u), Nat.testBit_two_pow_mul_add _ hu, Nat.testBit_two_pow_mul_add _ hx]
  split_ifs with h
  · rw [Nat.testBit_and]
  · rw [Nat.testBit_and, Nat.testBit_shiftRight, show b + (i - b) = i by omega]
theorem lan_and : ∀ {n : ℕ} (X : ℕ) {g : ℕ → ℕ}, (∀ i < n, g i < 2 ^ b) → X &&& lan b n g = lan b n fun i => (X >>> (b * i)) &&& g i
  | 0, X, _, _ => Nat.and_zero X
  | n + 1, X, g, h => by
    show X &&& (g 0 + 2 ^ b * _) = (X >>> (b * 0) &&& g 0) + 2 ^ b * _
    rw [and_split X _ (h 0 (by omega)), lan_and (n := n) (X >>> b) fun i hi => h (i + 1) (by omega)]
    simp only [Nat.mul_zero, Nat.shiftRight_zero, ← Nat.shiftRight_add]
    congr 2; exact lan_congr fun i _ => by rw [show b + b * i = b * (i + 1) by ring]
theorem lan_get : ∀ {n : ℕ} {f : ℕ → ℕ}, (∀ i < n, f i < 2 ^ b) → ∀ {i : ℕ}, i < n → (lan b n f >>> (b * i)) % 2 ^ b = f i
  | 0, _, _, i, hi => by omega
  | n + 1, f, h, 0, _ => by
    show ((f 0 + 2 ^ b * _) >>> (b * 0)) % 2 ^ b = f 0
    rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0 (by omega))]
  | n + 1, f, h, i + 1, hi => by
    show ((f 0 + 2 ^ b * _) >>> (b * (i + 1))) % 2 ^ b = f (i + 1)
    rw [show b * (i + 1) = b + b * i by ring, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ b, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt (h 0 (by omega)), zero_add]
    exact lan_get (n := n) (f := fun i => f (i + 1)) (fun i hi => h (i + 1) (by omega)) (by omega)
theorem lan_bit {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2 ^ b) {i j : ℕ} (hi : i < n) (hj : j < b) : (lan b n f).testBit (b * i + j) = (f i).testBit j := by
  rw [← lan_get h hi, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; simp [hj]
theorem lan_mod : ∀ (n : ℕ) (f : ℕ → ℕ), lan b n f ≡ ∑ i ∈ Finset.range n, f i [MOD (2 ^ b - 1)]
  | 0, _ => rfl
  | n + 1, f => by
    have e : 2 ^ b ≡ 1 [MOD (2 ^ b - 1)] := by
      have := Nat.two_pow_pos b
      exact ((Nat.modEq_iff_dvd' (show 1 ≤ 2 ^ b from this)).mpr dvd_rfl).symm
    rw [Finset.sum_range_succ', add_comm (∑ i ∈ Finset.range n, f (i + 1))]
    show f 0 + 2 ^ b * _ ≡ _ [MOD _]
    refine Nat.ModEq.add_left _ ?_
    have := e.mul (lan_mod n fun i => f (i + 1))
    rwa [one_mul] at this
theorem lan_sum {n : ℕ} {f : ℕ → ℕ} (h : ∑ i ∈ Finset.range n, f i < 2 ^ b - 1) : lan b n f % (2 ^ b - 1) = ∑ i ∈ Finset.range n, f i := by
  rw [lan_mod n f, Nat.mod_eq_of_lt h]
theorem lan_two : ∀ (n m : ℕ) (f : ℕ → ℕ → ℕ), lan b n (fun i => ∑ k ∈ Finset.range m, f k i) = ∑ k ∈ Finset.range m, lan b n (f k)
  | n, 0, f => by
    simp only [Finset.range_zero, Finset.sum_empty]
    induction n with
    | zero => rfl
    | succ n ih => show 0 + 2 ^ b * lan b n (fun _ => 0) = 0; rw [ih]; simp
  | n, m + 1, f => by rw [Finset.sum_range_succ, ← lan_two n m, lan_add]; exact lan_congr fun i _ => Finset.sum_range_succ _ _

end Tammes.CertK.Row
