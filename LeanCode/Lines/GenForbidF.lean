import Lines.GenForbidFK
import Lines.GenForbid

/-! # Exit N of the search, fast form: soundness

`okF_embeds`: the test shows that the small map (or its mirror image) is a part of the triangulation. `exitNF_sound`: a state with an exit N is impossible if no small map of the table occurs. -/

noncomputable section
namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas Lines.Gen Finset
variable {N n : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {D : ℕ} {cost : Fin N → ℕ} {K H Z G s L S v m r W U w x y : ℕ} {φ : ℕ → Fin N}

namespace Fa
/-! ### The fields of 6 bits -/
def f6 (L i : ℕ) : ℕ := (L >>> (6 * i)) % 64
theorem f6_bit {i j : ℕ} : (f6 L i).testBit j = (decide (j < 6) && L.testBit (6 * i + j)) := by
  rw [f6, show (64 : ℕ) = 2 ^ 6 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
theorem f6_lt {i : ℕ} : f6 L i < 64 := Nat.mod_lt _ (by norm_num)
theorem f6_congr {L M i k : ℕ} (h : ∀ j < 6, L.testBit (6 * i + j) = M.testBit (6 * k + j)) : f6 L i = f6 M k := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [f6_bit, f6_bit]
  by_cases hj : j < 6
  · rw [h j hj]
  · simp [hj]

theorem G4_bit : ∀ p < 384, G4.testBit p = decide (p % 192 < 96) := by decide +kernel
theorem G3_bit : ∀ p < 384, G3.testBit p = decide (p % 96 < 48) := by decide +kernel
theorem G2_bit : ∀ p < 384, G2.testBit p = decide (p % 48 < 24) := by decide +kernel
theorem G1_bit : ∀ p < 384, G1.testBit p = decide (p % 24 < 12) := by decide +kernel
theorem G0_bit : ∀ p < 384, G0.testBit p = decide (p % 12 < 6) := by decide +kernel
theorem O12_bit : ∀ p < 384, O12.testBit p = decide (p % 12 = 0) := by decide +kernel
theorem F62_bit : ∀ p < 192, F62.testBit p = decide (p % 6 ≠ 0) := by decide +kernel
theorem F62_big : ∀ p, 192 ≤ p → F62.testBit p = false := fun p h => Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide +kernel : F62 < 2 ^ 192) (Nat.pow_le_pow_right (by norm_num) h))
theorem gap_bit {s M p : ℕ} : (gap s M x).testBit p = ((x.testBit p || (decide (s ≤ p) && x.testBit (p - s))) && M.testBit p) := by
  show ((x ||| x <<< s) &&& M).testBit p = _
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
/-- the bits of `x` are the bits of `L`, in groups of `s` bits with the distance `2 s` -/
def Spr (s L x : ℕ) : Prop := ∀ p < 384, x.testBit p = (decide (p % (2 * s) < s) && L.testBit (s * (p / (2 * s)) + p % (2 * s)))
theorem spr_step {s t M : ℕ} (ts : s = 2 * t) (t0 : 0 < t) (hM : ∀ p < 384, M.testBit p = decide (p % s < t)) (h : Spr s L x) : Spr t L (gap t M x) := by
  subst ts
  intro p hp
  rw [gap_bit, hM p hp, h p hp]
  obtain ⟨q, c, e, hc⟩ : ∃ q c, p = 2 * t * q + c ∧ c < 2 * t := ⟨p / (2 * t), p % (2 * t), (Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by omega)⟩
  have m1 : p % (2 * t) = c := by rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have d1 : p / (2 * t) = q := by rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, add_zero]
  rw [m1, d1]
  by_cases ct : c < t
  swap
  · simp [ct]
  obtain ⟨a, b, eq, hb⟩ : ∃ a b, q = 2 * a + b ∧ b < 2 := ⟨q / 2, q % 2, (Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by norm_num)⟩
  have m2 : p % (2 * (2 * t)) = 2 * t * b + c := by
    rw [e, eq, show 2 * t * (2 * a + b) + c = 2 * (2 * t) * a + (2 * t * b + c) by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by interval_cases b <;> omega)]
  have d2 : p / (2 * (2 * t)) = a := by
    rw [e, eq, show 2 * t * (2 * a + b) + c = 2 * (2 * t) * a + (2 * t * b + c) by ring, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by interval_cases b <;> omega), add_zero]
  rw [m2, d2]
  interval_cases b
  · have x0 : (decide (t ≤ p) && x.testBit (p - t)) = false := by
      by_cases tp : t ≤ p
      swap
      · simp [tp]
      rw [h (p - t) (by omega)]
      have a0 : 0 < a := by
        rcases Nat.eq_zero_or_pos a with rfl | a0
        · simp at eq; subst eq; simp at e; omega
        · exact a0
      have : (p - t) % (2 * (2 * t)) = 3 * t + c := by
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        have : p - t = 2 * (2 * t) * a' + (3 * t + c) := by
          have : p = 2 * (2 * t) * a' + (4 * t + c) := by rw [e, eq]; ring
          omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [this]; simp; intro _ q; omega
    rw [x0, eq]; simp [ct, show c < 2 * t by omega, show 2 * t * a + c = t * (2 * a) + c by ring]
  · have m3 : (p - t) % (2 * (2 * t)) = t + c := by
      have : p - t = 2 * (2 * t) * a + (t + c) := by
        have : p = 2 * (2 * t) * a + (2 * t + c) := by rw [e, eq]; ring
        omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have d3 : (p - t) / (2 * (2 * t)) = a := by
      have : p - t = 2 * (2 * t) * a + (t + c) := by
        have : p = 2 * (2 * t) * a + (2 * t + c) := by rw [e, eq]; ring
        omega
      rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have tp : t ≤ p := by rw [e, eq]; nlinarith
    rw [h (p - t) (by omega), m3, d3, eq]
    simp [ct, tp, show t + c < 2 * t by omega, show 2 * t * a + (t + c) = t * (2 * a + 1) + c by ring]
theorem spread_bit (hL : L < 2 ^ 192) : Spr 6 L (spread L) := by
  have h0 : Spr 192 L L := fun p hp => by
    by_cases q : p < 192
    · simp [Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hp, q]
    · simp only [Nat.reduceMul, Nat.mod_eq_of_lt hp, q, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hL (Nat.pow_le_pow_right (by norm_num) (by omega)))
  exact spr_step (by norm_num) (by norm_num) G0_bit (spr_step (by norm_num) (by norm_num) G1_bit (spr_step (by norm_num) (by norm_num) G2_bit (spr_step (by norm_num) (by norm_num) G3_bit (spr_step (by norm_num) (by norm_num) G4_bit h0))))

theorem img_bit {j : ℕ} (hj : j < 6) : (img L x).testBit j = (L.testBit (6 * (x / 2) + j) ^^ decide (j = 0 ∧ x % 2 = 1)) := by
  have : img L x = f6 L (x / 2) ^^^ (x % 2) := img_eq
  rw [this, Nat.testBit_xor, f6_bit]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> interval_cases j <;> simp [Nat.testBit]
/-- the number `both (spread L)` has the images of all labels -/
theorem both_img (hL : L < 2 ^ 192) (hx : x < 64) : f6 (both (spread L)) x = img L x := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < 6
  swap
  · rw [f6_bit, Nat.testBit_lt_two_pow (lt_of_lt_of_le img_lt (show 64 ≤ 2 ^ j from Nat.pow_le_pow_right (n := 2) (i := 6) (by norm_num) (by omega)))]; simp [hj]
  have e : both (spread L) = spread L ||| (spread L ^^^ O12) <<< 6 := rfl
  have sp := spread_bit hL
  rw [f6_bit, img_bit hj, e, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_xor, sp _ (by omega)]
  obtain ⟨i, c, rfl, hc⟩ : ∃ i c, x = 2 * i + c ∧ c < 2 := ⟨x / 2, x % 2, (Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by norm_num)⟩
  interval_cases c
  · rw [show (6 * (2 * i + 0) + j) % (2 * 6) = j by omega, show (6 * (2 * i + 0) + j) / (2 * 6) = i by omega, show (2 * i + 0) / 2 = i by omega, show (2 * i + 0) % 2 = 0 by omega]
    by_cases q : 6 ≤ 6 * (2 * i + 0) + j
    · rw [sp _ (by omega), O12_bit _ (by omega), show (6 * (2 * i + 0) + j - 6) % (2 * 6) = 6 + j by omega]
      simp [hj]
    · rw [decide_eq_false (show ¬ (6 * (2 * i + 0) + j ≥ 6) from q)]; simp [hj]
  · rw [show (6 * (2 * i + 1) + j) % (2 * 6) = 6 + j by omega, sp _ (by omega), O12_bit _ (by omega), show (6 * (2 * i + 1) + j - 6) % (2 * 6) = j by omega, show (6 * (2 * i + 1) + j - 6) / (2 * 6) = i by omega,
      show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]
    simp [hj, show 6 ≤ 6 * (2 * i + 1) + j by omega]
/-- the images times `2 ^ k` -/
theorem scl_f6 {k a : ℕ} : ((2 ^ k * L) >>> (6 * a)) &&& (63 * 2 ^ k) = 2 ^ k * f6 L a := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_mul, mul_comm 63, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, f6_bit, show (63 : ℕ) = 2 ^ 6 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases h : k ≤ j
  · rw [show 6 * a + j - k = 6 * a + (j - k) by omega]; simp [h, show k ≤ 6 * a + j by omega, Bool.and_comm]
  · simp [h]

theorem s4 {a : ℕ} : (Nat.mul 4 L >>> (6 * a)) &&& 252 = 4 * f6 L a := scl_f6 (k := 2)
theorem s8 {a : ℕ} : (Nat.mul 8 L >>> (6 * a)) &&& 504 = 8 * f6 L a := scl_f6 (k := 3)
theorem s512 {a : ℕ} : (Nat.mul 512 L >>> (6 * a)) &&& 32256 = 512 * f6 L a := scl_f6 (k := 9)

/-! ### The images -/
theorem cut_lt : cut v L < 2 ^ 192 := Nat.mod_lt _ (Nat.two_pow_pos 192)
theorem cut_bit {p : ℕ} (hp : p < 192) : (cut v L).testBit p = if p < 6 * v then L.testBit p else decide (p % 6 ≠ 0) := by
  have e : cut v L = (L % (1 <<< (6 * v)) ||| F62 <<< (6 * v)) % 2 ^ 192 := rfl
  rw [e, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h : p < 6 * v
  · simp [hp, h, show ¬ 6 * v ≤ p by omega]
  · rw [F62_bit _ (by omega), show (p - 6 * v) % 6 = p % 6 by omega]; simp [hp, h, show 6 * v ≤ p by omega]
theorem cut_out {i : ℕ} (h : v ≤ i) (hi : i < 32) : f6 (cut v L) i = 62 := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [f6_bit]
  by_cases hj : j < 6
  · rw [cut_bit (by omega), if_neg (by omega), show (6 * i + j) % 6 = j by omega]; interval_cases j <;> simp [Nat.testBit]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 62 < 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp [hj]
theorem and62 {i : ℕ} (hi : i < 32) : f6 (L &&& F62) i = 2 * (f6 L i / 2) := by
  have : f6 (L &&& F62) i = f6 L i &&& 62 := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [f6_bit, Nat.testBit_and, Nat.testBit_and, f6_bit]
    by_cases hj : j < 6
    · rw [F62_bit _ (by omega), show (6 * i + j) % 6 = j by omega]; interval_cases j <;> simp [Nat.testBit]
    · simp [hj]
  rw [this]
  have := f6_lt (L := L) (i := i)
  generalize f6 L i = x at *
  interval_cases x <;> rfl

theorem disF_ok : ∀ (r : ℕ) {M U : ℕ}, disF r M U = true → (∀ i < r, U.testBit (f6 M i) = false) ∧ ∀ i < r, ∀ j < r, f6 M i = f6 M j → i = j := by
  intro r
  induction r with
  | zero => intro M U _; exact ⟨fun i h => absurd h (by omega), fun i h => absurd h (by omega)⟩
  | succ r ih =>
    intro M U h
    have h' : Tammes.FaceK.and2 (Nat.beq (U &&& 1 <<< (M % 64)) 0) (disF r (M >>> 6) (U ||| 1 <<< (M % 64))) = true := h
    rw [and2_iff', beq_iff] at h'
    obtain ⟨a, b⟩ := h'
    obtain ⟨c, d⟩ := ih b
    have sh : ∀ i, f6 (M >>> 6) i = f6 M (i + 1) := fun i => by rw [f6, f6, ← Nat.shiftRight_add]; congr 2; ring
    have e0 : f6 M 0 = M % 64 := by simp [f6]
    have z : U.testBit (f6 M 0) = false := by
      have := congrArg (fun x => x.testBit (M % 64)) a
      simp only [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at this
      rw [e0]; exact this
    have c' : ∀ i < r, U.testBit (f6 M (i + 1)) = false ∧ f6 M (i + 1) ≠ f6 M 0 := fun i hi => by
      have := c i hi
      rw [sh, Nat.testBit_or, Bool.or_eq_false_iff] at this
      refine ⟨this.1, fun e => ?_⟩
      have q := this.2
      rw [e, e0, Nat.one_shiftLeft, Nat.testBit_two_pow_self] at q
      exact absurd q (by simp)
    refine ⟨fun i hi => ?_, fun i hi j hj e => ?_⟩
    · rcases i with _ | i
      · exact z
      · exact (c' i (by omega)).1
    · rcases i with _ | i <;> rcases j with _ | j
      · rfl
      · exact absurd e.symm (c' j (by omega)).2
      · exact absurd e (c' i (by omega)).2
      · have := d i (by omega) j (by omega) (by rw [sh, sh]; exact e)
        omega

theorem facF_ok {A B MA MB : ℕ} : ∀ (r : ℕ) {W : ℕ}, facF A B MA MB L H r W = true → ∀ f ∈ facesK r W, (f.1 < 64 ∧ f.2.1 < 64 ∧ f.2.2 < 64) ∧
    (H >>> (((A >>> (6 * f.1)) &&& MA) + ((B >>> (6 * f.2.1)) &&& MB))) % 256 = f6 L f.2.2 := by
  intro r
  induction r with
  | zero => intro W _ f hf; exact absurd hf (by simp [facesK])
  | succ r ih =>
    intro W h f hf
    have h' : Tammes.FaceK.and2 (Nat.beq ((H >>> (((A >>> (6 * (W % 64))) &&& MA) + ((B >>> (6 * ((W >>> 6) % 64))) &&& MB))) % 256) (f6 L ((W >>> 12) % 64))) (facF A B MA MB L H r (W >>> 18)) = true := h
    rw [and2_iff', beq_iff] at h'
    have hf' : f ∈ (W % 64, (W >>> 6) % 64, (W >>> 12) % 64) :: facesK r (W >>> 18) := hf
    rcases List.mem_cons.mp hf' with rfl | hf'
    · exact ⟨⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩, h'.1⟩
    · exact ih h'.2 f hf'
theorem degF_ok {Q : ℕ} : ∀ (r : ℕ) {W : ℕ}, degF Q G r W = true → ∀ q ∈ degsK r W, q.1 < 64 ∧ q.2 ≠ 0 ∧ (G >>> ((Q >>> (6 * q.1)) &&& 252)) &&& 15 = q.2 := by
  intro r
  induction r with
  | zero => intro W _ f hf; exact absurd hf (by simp [degsK])
  | succ r ih =>
    intro W h f hf
    have h' : Tammes.FaceK.and2 (Nat.blt 0 ((W >>> 6) % 16)) (Tammes.FaceK.and2 (Nat.beq ((G >>> ((Q >>> (6 * (W % 64))) &&& 252)) &&& 15) ((W >>> 6) % 16)) (degF Q G r (W >>> 10))) = true := h
    simp only [and2_iff', beq_iff, Nat.blt_eq] at h'
    have hf' : f ∈ (W % 64, (W >>> 6) % 16) :: degsK r (W >>> 10) := hf
    rcases List.mem_cons.mp hf' with rfl | hf'
    · exact ⟨Nat.mod_lt _ (by norm_num), by have := h'.1; show (W >>> 6) % 16 ≠ 0; omega, h'.2.1⟩
    · exact ih h'.2.2 f hf'
/-- not by `rfl`: the kernel would compare products with 2 ^ 64 step by step -/
theorem force_eq {α : Type} (e : ℕ) (f : ℕ → α) : Tammes.FaceK.force e f = f e := by cases e <;> rfl
theorem look {a b : ℕ} (ha : a < 64) (hb : b < 64) : (H >>> (8 * a + 512 * b)) % 256 = tf H a b := by
  rw [tf_eq ha hb, show 8 * a + 512 * b = 8 * (64 * b + a) by ring]
  unfold th fld
  exact (Nat.and_two_pow_sub_one_eq_mod _ 8).symm

theorem salt_eq {j : ℕ} (hj : j < 2 ^ 64) : salt w j >>> 64 = w >>> 24 := by
  have e : salt w j = (w >>> 24) * 2 ^ 64 + j := by
    show Nat.add (Nat.mul (w >>> 24) 18446744073709551616) j = _
    rw [Nat.add_eq, Nat.mul_eq]; norm_num
  rw [e, Nat.shiftRight_eq_div_pow, mul_comm, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hj, add_zero]
theorem okF_embeds {j : ℕ} (hj : j < 2 ^ 64) (hn : n ≤ 30) (reg : T.Regular) (R : Real T τ D cost n K H Z G s φ) (ok : okF j w m L H G = true) : ∃ ψ, Embeds T τ (patK w) ψ := by
  unfold okF at ok
  simp only [force_eq, and2_iff', sel_eq] at ok
  generalize hv : Nat.mod (Nat.shiftRight w 16) 256 = v at ok
  obtain ⟨C, hC⟩ : ∃ C, cut v L = C := ⟨_, rfl⟩
  rw [hC] at ok
  have b := ok.2.1
  have c := ok.2.2
  replace ok := ok.1
  have a : disF v (C &&& F62) 1 = true := ok
  have e1 : Nat.shiftRight (salt w j) 64 = w >>> 24 := salt_eq hj
  have e2 : Nat.shiftRight (salt w j) (Nat.add 64 (Nat.mul 18 (Nat.mod w 256))) = w >>> (24 + 18 * (w % 256)) := by
    show salt w j >>> (64 + 18 * (w % 256)) = _
    rw [Nat.shiftRight_add, salt_eq hj, ← Nat.shiftRight_add]
  rw [e1] at b
  rw [e2] at c
  have hC2 : C < 2 ^ 192 := hC ▸ cut_lt
  have im : ∀ x < 64, f6 (both (spread C)) x = img C x := fun x hx => both_img hC2 hx
  obtain ⟨a1, a2⟩ := disF_ok _ a
  have hi : ∀ x, img C x / 2 = f6 C (x / 2) / 2 := fun x => img_half
  -- all vertices of the small map have images different from the labels 0 and 1, so there are at most 32
  have v32 : v ≤ 32 := by
    by_contra q
    have := a1 32 (by omega)
    have z : f6 (C &&& F62) 32 = 0 := by
      refine Nat.eq_of_testBit_eq fun j => ?_
      rw [f6_bit, Nat.testBit_and, F62_big _ (by omega)]; simp
    rw [z] at this; exact absurd this (by decide)
  have ge : ∀ x < 64, 2 ≤ img C x := fun x hx => by
    have := hi x
    by_cases q : x / 2 < v
    · have t := a1 _ q
      rw [and62 (by omega)] at t
      have : f6 C (x / 2) / 2 ≠ 0 := fun e => by rw [e] at t; exact absurd t (by decide)
      omega
    · rw [← hC, cut_out (by omega) (by omega)] at this; rw [← hC]; omega
  have rng : ∀ x < 64, img C x < 2 * n + 2 → x < 2 * v := fun x hx h => by
    by_contra q
    have := hi x
    rw [← hC, cut_out (by omega) (by omega), hC] at this; omega
  have inj : ∀ a < 2 * v, ∀ b < 2 * v, img C a = img C b → a = b := fun x hx y hy e =>
    img_mod e (a2 _ (by omega) _ (by omega) (by rw [and62 (by omega), and62 (by omega), ← hi, ← hi, e]))
  have top := R.top
  have c' : ∀ q ∈ (patK w).degs, q.1 < 64 ∧ q.2 ≠ 0 ∧ dig G (img C q.1) = q.2 := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := degF_ok _ c q hq
    refine ⟨h1, h2, ?_⟩
    rw [s4, im _ h1] at h3
    exact h3
  by_cases z : m = 0
  · rw [if_pos (beq_iff.mpr z)] at b
    have b' := facF_ok _ b
    refine ⟨_, embeds_of (I := img C) (v := v) reg R (fun _ => img_lt) (fun _ => img_anti) inj (fun f hf => ?_) fun q hq => (c' q hq).2⟩
    obtain ⟨⟨h1, h2, h3⟩, t⟩ := b' f hf
    rw [s8, s512, im _ h1, im _ h2, im _ h3, look img_lt img_lt] at t
    have nz : img C f.2.2 ≠ 0 := by have := ge _ h3; omega
    have d := R.part.dom _ _ (t.trans_ne nz)
    rw [t] at d
    exact ⟨⟨rng _ h1 (top _ d.1), rng _ h2 (top _ d.2.1), rng _ h3 (top _ d.2.2)⟩, t, nz⟩
  · -- the mirror image is the small map read with the opposite labels: the antipodal map turns the orientation
    rw [if_neg (fun e => z (beq_iff.mp e))] at b
    have b' := facF_ok _ b
    refine ⟨_, embeds_of (I := fun x => anti (img C x)) (v := v) reg R (fun _ => anti_lt img_lt) (fun x => by rw [img_anti]) (fun x hx y hy e => inj x hx y hy (anti_inj.mp e)) (fun f hf => ?_) fun q hq => ?_⟩
    · obtain ⟨⟨h1, h2, h3⟩, t⟩ := b' f hf
      rw [s512, s8, im _ h1, im _ h2, im _ h3, add_comm, look img_lt img_lt] at t
      have nz : img C f.2.2 ≠ 0 := by have := ge _ h3; omega
      have d := R.part.dom _ _ (t.trans_ne nz)
      have sy := R.part.sym _ _ (t.trans_ne nz)
      rw [t] at sy d
      refine ⟨⟨rng _ h1 (top _ d.2.1), rng _ h2 (top _ d.1), rng _ h3 (top _ d.2.2)⟩, sy, fun e => ?_⟩
      have := (R.part.lt _ (R.part.anti _ d.2.2).1).1
      omega
    · exact ⟨(c' q hq).2.1, (R.dga _ img_lt).trans (c' q hq).2.2⟩

end Fa
/-- **Soundness of the exits N.** `tab`: no small map of the table occurs. -/
theorem exitNF_sound {PT len : ℕ} (hn : n ≤ 30) (reg : T.Regular) (tab : ∀ j < len, None T τ (patAt PT j)) {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {Goal : Prop}
    (hX : ∀ E t o K H Z G s φ, X E t o K H Z G s = true → Real T τ D cost n K H Z G s φ → Goal) {E t o : ℕ} (ok : exitNF PT len X E t o K H Z G s = true) (R : Real T τ D cost n K H Z G s φ) : Goal := by
  unfold exitNF at ok
  rw [sel_eq] at ok
  split_ifs at ok
  · simp only [Fa.force_eq, and2_iff'] at ok
    obtain ⟨ψ, h⟩ := Fa.okF_embeds (Nat.mod_lt _ (by norm_num)) hn reg R ok.2
    exact (tab _ (by simpa [Nat.blt_eq] using ok.1) ψ h).elim
  · exact hX _ _ _ _ _ _ _ _ _ ok R
end Lines.Forbid
end
#print axioms Lines.Forbid.exitNF_sound
