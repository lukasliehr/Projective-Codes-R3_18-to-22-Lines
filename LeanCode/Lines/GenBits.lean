import Lines.GenK
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! # The four numbers of a state of the search: what one bit or one field says after an update -/

namespace Lines.Gen
variable {w a b c d e x y z p q i j k t m : ℕ}

theorem land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl

theorem beq_iff : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩
theorem beq_false : Nat.beq a b = false ↔ a ≠ b := by rw [← Bool.not_eq_true, beq_iff]

/-! ## Bits -/

theorem bit_one : (1 <<< p).testBit q = decide (q = p) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; exact decide_eq_decide.mpr eq_comm
theorem bit_three : (3 <<< p).testBit q = decide (q = p ∨ q = p + 1) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : q ≥ p
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [h, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
    match k with
    | 0 => simp
    | 1 => simp; decide
    | k + 2 => rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega)))]; symm; simp
  · simp only [h, decide_false, Bool.false_and]; symm; simp; omega

theorem bit_eq_zero : bit w p = 0 ↔ w.testBit p = false := by
  have : bit w p = (w.testBit p).toNat := by
    rw [bit, land_eq, shr_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
  rw [this]; cases w.testBit p <;> simp
theorem bit_val : bit w p = if w.testBit p then 1 else 0 := by
  have : bit w p = (w.testBit p).toNat := by
    rw [bit, land_eq, shr_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
  rw [this]; cases w.testBit p <;> simp
theorem flag_val : Nat.xor 1 (bit w p) = if w.testBit p then 0 else 1 := by rw [bit_val]; split_ifs <;> rfl

theorem sub_bit : (sub a b).testBit p = (a.testBit p && !b.testBit p) := by
  rw [sub, xor_eq, land_eq, Nat.testBit_xor, Nat.testBit_and]; cases a.testBit p <;> cases b.testBit p <;> rfl

/-- the antipode -/
theorem anti_eq : anti x = if x % 2 = 0 then x + 1 else x - 1 := by
  rw [anti, xor_eq]
  rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
  · rw [if_pos (by omega)]
    refine Nat.eq_of_testBit_eq fun i => ?_
    match i with
    | 0 => rw [Nat.testBit_xor]; simp [Nat.testBit_zero]
    | i + 1 => rw [Nat.testBit_xor]; simp [Nat.testBit_succ]; congr 1; omega
  · rw [if_neg (by omega)]
    refine Nat.eq_of_testBit_eq fun i => ?_
    match i with
    | 0 => rw [Nat.testBit_xor]; simp [Nat.testBit_zero]
    | i + 1 => rw [Nat.testBit_xor]; simp [Nat.testBit_succ]; congr 1; omega
theorem anti_anti : anti (anti x) = x := by simp only [anti_eq]; split_ifs <;> omega
theorem anti_lt (h : x < 64) : anti x < 64 := by rw [anti_eq]; split_ifs <;> omega
theorem anti_ne : anti x ≠ x := by rw [anti_eq]; split_ifs <;> omega
theorem anti_inj : anti x = anti y ↔ x = y := ⟨fun h => by rw [← anti_anti (x := x), h, anti_anti], fun h => by rw [h]⟩
theorem anti_eq_iff : anti x = y ↔ x = anti y := ⟨fun h => by rw [← h, anti_anti], fun h => by rw [h, anti_anti]⟩

/-- `x` and `y` are equal or antipodal -/
def pr (x y : ℕ) : Prop := y = x ∨ y = anti x
theorem land62 (h : x < 64) : x &&& 62 = 2 * (x / 2) := by
  interval_cases x <;> rfl
theorem pr_iff (hx : x < 64) : (y = x &&& 62 ∨ y = (x &&& 62) + 1) ↔ pr x y := by
  rw [land62 hx, pr, anti_eq]; split_ifs <;> omega

/-! ## Fields -/

/-- the field number `k` of `m` bits -/
def fld (m w k : ℕ) : ℕ := (w >>> (m * k)) &&& (2 ^ m - 1)

theorem fld_bit (h : i < m) : (fld m w k).testBit i = w.testBit (m * k + i) := by
  rw [fld, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]; simp [h]
theorem fld_lt : fld m w k < 2 ^ m := by
  rw [fld]; exact lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (by positivity) (by norm_num))
theorem fld_congr {v : ℕ} {l : ℕ} (h : ∀ i < m, v.testBit (m * k + i) = w.testBit (m * l + i)) : fld m v k = fld m w l := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < m
  · rw [fld_bit hi, fld_bit hi, h i hi]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le fld_lt (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le fld_lt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
theorem fld_or : fld m (a ||| b) k = fld m a k ||| fld m b k := by rw [fld, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]; rfl
theorem fld_zero : fld m 0 k = 0 := by simp [fld]
/-- one field -/
theorem fld_shl (h : a < 2 ^ m) : fld m (a <<< (m * i)) k = if k = i then a else 0 := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < m
  · rw [fld_bit hj, Nat.testBit_shiftLeft]
    split_ifs with e
    · subst e; simp
    · rw [Nat.zero_testBit]
      rcases Nat.lt_or_gt_of_ne e with g | g
      · have : m * k + m ≤ m * i := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m g
        simp; omega
      · have : m * i + m ≤ m * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m g
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
  · have big : ∀ {v : ℕ}, v < 2 ^ m → v.testBit j = false := fun hv => Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [big fld_lt]; split_ifs
    · rw [big h]
    · simp

theorem mod_low (a k : ℕ) : a &&& (2 ^ k - 1) = a % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod a k

/-! ## `K`: the known darts -/

/-- the face left of the dart `x → y` is known -/
def cv (K x y : ℕ) : Prop := K.testBit (64 * x + y) = true
def cv2 (K x y : ℕ) : Prop := K.testBit (4096 + (64 * y + x)) = true

theorem dp_bit (hx : x < 64) (hy : y < 64) (ha : a < 64) (hb : b < 64) :
    ((dp a b).testBit (64 * x + y) = true ↔ x = a ∧ y = b) ∧ ((dp a b).testBit (4096 + (64 * y + x)) = true ↔ x = a ∧ y = b) := by
  unfold dp
  simp only [lor_eq, shl_eq, nadd, nmul, Nat.testBit_or, bit_one, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-! ## `H`: the third vertices -/

/-- the third vertex left of the dart `x → y`, or 0 -/
def th (H x y : ℕ) : ℕ := fld 8 H (64 * y + x)

theorem th_or {H H' : ℕ} : th (H ||| H') x y = th H x y ||| th H' x y := fld_or
theorem th_hp (hx : x < 64) (ha : a < 64) (hc : c < 64) : th (hp a b c) x y = if x = a ∧ y = b then c else 0 := by
  unfold th hp
  rw [shl_eq, nadd, nmul, nmul, show 512 * b + 8 * a = 8 * (64 * b + a) by ring, fld_shl (by norm_num; omega)]
  congr 1; apply propext; omega

/-! ## `Z`: the rooms -/

theorem MZ_bit : ∀ p < 1280, MZ.testBit p = decide (p % 64 < 2 ∧ p / 64 ≤ 18) := by decide +kernel
set_option exponentiation.threshold 2000 in
theorem MZ_lt : MZ < 2 ^ 1280 := by decide +kernel

theorem dec_bit {Z : ℕ} (hx : x < 64) (hy : y < 64) (hj : j ≤ 18) :
    (dec Z x t).testBit (64 * j + y) = true ↔ Z.testBit (64 * j + y) = true ∨ (pr x y ∧ j + t ≤ 18 ∧ Z.testBit (64 * (j + t) + y) = true) := by
  unfold dec
  simp only [lor_eq, shl_eq, shr_eq, land_eq, nmul, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [show 64 * t + (64 * j + y) = 64 * (j + t) + y by ring]
  refine or_congr_right ?_
  have key : (64 * (j + t) + y ≥ x &&& 62 ∧ MZ.testBit (64 * (j + t) + y - (x &&& 62)) = true) ↔ (pr x y ∧ j + t ≤ 18) := by
    rw [← pr_iff hx, land62 hx]
    by_cases h : 64 * (j + t) + y - 2 * (x / 2) < 1280
    · rw [MZ_bit _ h, decide_eq_true_eq]; omega
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le MZ_lt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp; omega
  constructor
  · rintro ⟨h1, h2, h3⟩; obtain ⟨a, b⟩ := key.mp ⟨h2, h3⟩; exact ⟨a, b, h1⟩
  · rintro ⟨h1, h2, h3⟩; obtain ⟨a, b⟩ := key.mpr ⟨h1, h2⟩; exact ⟨h3, a, b⟩

/-- `Z` says for every `y`: the room `f y - g y` is less than `j` -/
def Rooms (Z : ℕ) (f g : ℕ → ℕ) : Prop := ∀ j ≤ 18, ∀ y < 64, Z.testBit (64 * j + y) = true ↔ f y < j + g y

open Classical in
theorem Rooms.dec {Z : ℕ} {f g f' g' : ℕ → ℕ} (h : Rooms Z f g) (hx : x < 64) (ht : t ≤ 9) (hf : ∀ y < 64, f y ≤ 9 ∧ f' y ≤ 9)
    (e : ∀ y < 64, f' y + g y + (if pr x y then t else 0) = f y + g' y) : Rooms (dec Z x t) f' g' := by
  intro j hj y hy
  rw [dec_bit hx hy hj, h j hj y hy]
  have e := e y hy
  have f9 := hf y hy
  by_cases p : pr x y
  · rw [if_pos p] at e
    by_cases l : j + t ≤ 18
    · rw [h _ l y hy]
      constructor
      · rintro (h | ⟨-, -, h⟩) <;> omega
      · intro h; exact Or.inr ⟨p, l, by omega⟩
    · constructor
      · intro _; omega
      · intro _; left; omega
  · rw [if_neg p] at e
    constructor
    · rintro (h | ⟨h, -⟩)
      · omega
      · exact absurd h p
    · intro h; left; omega

end Lines.Gen
