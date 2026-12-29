import Lines.ForbidTile
import Lines.ForbidSum
import Lines.Forbid
import Lines.Star
import Lines.GenEnd

/-! # The two sheets of a small map: numbers of the darts, corners, sums -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas Star Lines.Gen
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {p : Pat} {ψ : ℕ → Fin N}

/-! ### Labels -/
theorem anti_div (x : ℕ) : anti x / 2 = x / 2 := by
  show (x ^^^ 1) / 2 = _
  rw [Nat.xor_div_two]; simp
theorem anti_mod (x : ℕ) : anti x % 2 = 1 - x % 2 := by
  show (x ^^^ 1) % 2 = _
  rw [Nat.xor_mod_two_eq]; omega
theorem anti_eq (x : ℕ) : anti x = 2 * (x / 2) + (1 - x % 2) := by have := anti_div x; have := anti_mod x; omega
theorem anti_anti (x : ℕ) : anti (anti x) = x := by rw [anti_eq, anti_div, anti_mod]; omega
theorem anti_lt {x : ℕ} (h : x < 64) : anti x < 64 := by rw [anti_eq]; omega

theorem code_eq (x y : ℕ) : code x y = if x / 2 < y / 2 then 64 * x + y else 64 * anti y + anti x := by
  unfold code
  by_cases h : x / 2 < y / 2
  · rw [show Nat.blt (Nat.div x 2) (Nat.div y 2) = true from Nat.blt_eq.mpr h, if_pos h]; rfl
  · rw [show Nat.blt (Nat.div x 2) (Nat.div y 2) = false from by rw [Bool.eq_false_iff]; exact fun k => h (Nat.blt_eq.mp k), if_neg h]; rfl
theorem code_anti {x y : ℕ} (h : x / 2 ≠ y / 2) : code (anti y) (anti x) = code x y := by
  rw [code_eq, code_eq, anti_div, anti_div, anti_anti, anti_anti]
  split_ifs <;> first | rfl | omega
theorem code_inj {x y x' y' : ℕ} (hx : x < 64) (hy : y < 64) (hx' : x' < 64) (hy' : y' < 64) (h : code x y = code x' y') : (x = x' ∧ y = y') ∨ (x = anti y' ∧ y = anti x') := by
  have a := anti_lt hx; have b := anti_lt hy; have a' := anti_lt hx'; have b' := anti_lt hy'
  rw [code_eq, code_eq] at h
  split_ifs at h with h1 h2 h2
  · left; omega
  · right; omega
  · right
    have e1 : anti y = x' := by omega
    have e2 : anti x = y' := by omega
    rw [← e1, ← e2, anti_anti, anti_anti]; exact ⟨rfl, rfl⟩
  · left
    have e1 : anti y = anti y' := by omega
    have e2 : anti x = anti x' := by omega
    rw [← anti_anti x, ← anti_anti y, e1, e2, anti_anti, anti_anti]; exact ⟨rfl, rfl⟩
theorem code_lt {x y : ℕ} (hx : x < 64) (hy : y < 64) : code x y < 4096 := by
  have a := anti_lt hx; have b := anti_lt hy
  rw [code_eq]; split_ifs <;> omega

theorem xor65 {a b : ℕ} (hb : b < 64) : (64 * a + b) ^^^ 65 = 64 * anti a + anti b := by
  have e : 64 * a + b = 2 ^ 6 * a + b := by norm_num
  have e' : 64 * anti a + anti b = 2 ^ 6 * anti a + anti b := by norm_num
  have h65 : (65 : ℕ) = 2 ^ 6 * 1 + 1 := by norm_num
  have hb' := anti_lt hb
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, e, e', h65, Nat.testBit_two_pow_mul_add _ (show b < 2 ^ 6 from hb), Nat.testBit_two_pow_mul_add _ (show anti b < 2 ^ 6 from hb'), Nat.testBit_two_pow_mul_add _ (by norm_num)]
  split_ifs
  · exact (Nat.testBit_xor _ _ _).symm
  · exact (Nat.testBit_xor _ _ _).symm

theorem even_iff (c : ℕ) : even c = decide (c / 64 % 2 = 0) := by
  show Nat.beq (c &&& 2 ^ 6) 0 = _
  rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  have h2 := Nat.mod_lt (c / 2 ^ 6) two_pos
  rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
  generalize c / 2 ^ 6 % 2 = t at *
  interval_cases t <;> rfl
theorem even_xor {c : ℕ} : even (c ^^^ 65) = !even c := by
  have e : c = 64 * (c / 64) + c % 64 := by omega
  have l : c % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have := anti_lt l
  have m := anti_mod (c / 64)
  rw [even_iff, even_iff, show c ^^^ 65 = 64 * anti (c / 64) + anti (c % 64) by conv_lhs => rw [e]; rw [xor65 l]]
  rw [show (64 * anti (c / 64) + anti (c % 64)) / 64 = anti (c / 64) by omega, m, Bool.eq_iff_iff]
  simp; omega
theorem key_eq (c : ℕ) : key c = if even c = true then c else c ^^^ 65 := by unfold key; cases even c <;> rfl
theorem xor_xor65 (c : ℕ) : c ^^^ 65 ^^^ 65 = c := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
theorem key_even {c : ℕ} : even (key c) = true := by
  rw [key_eq]; split_ifs with h
  · exact h
  · rw [even_xor]; simpa using h
theorem key_of {c : ℕ} (h : even c = true) : key c = c := by rw [key_eq, if_pos h]
theorem key_xor (c : ℕ) : key (c ^^^ 65) = key c := by
  rw [key_eq, key_eq, even_xor, xor_xor65]; cases even c <;> simp
theorem of_key (c : ℕ) : c = key c ∨ c = key c ^^^ 65 := by
  rw [key_eq]; split_ifs
  · exact .inl rfl
  · right; rw [xor_xor65]

end Lines.Forbid
end
