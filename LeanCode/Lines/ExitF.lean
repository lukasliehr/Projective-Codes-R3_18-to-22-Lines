import Lines.ExitLaneF
import Lines.FamRK

/-! # The exits as patterns: the same values as in `FamD.UnR`

`okN_ok`, `okLn_ok`: the new tests imply the old ones; `FamD.UnF_eq`: the unit with the new exits has the same value as `FamD.UnR`; `DvR.unF`: for the modules of the batches. -/

noncomputable section
namespace Lines.Gen.Fx
section
open Tammes.FaceK Lines.Forbid Lines.Forbid.Fa
set_option exponentiation.threshold 800
variable {P j L f D v s t b i k n u x y p z H G M U W X A B MA MB T I e g len : ℕ}
local notation "Sj" => St (nf P j) (nd P j)

theorem and2T {x y : Bool} : Tammes.FaceK.and2 x y = true ↔ x = true ∧ y = true := by cases x <;> cases y <;> simp [Tammes.FaceK.and2]
theorem frc {α : Type} (e : ℕ) (f : ℕ → α) : Tammes.FaceK.force e f = f e := by cases e <;> rfl
theorem shr2 (X a b : ℕ) : X >>> a >>> b = X >>> (a + b) := (Nat.shiftRight_add ..).symm

/-! ### the old tests from their meaning -/
theorem disF_of : ∀ (r : ℕ) {M U : ℕ}, (∀ i < r, U.testBit (f6 M i) = false) → (∀ i < r, ∀ k < r, f6 M i = f6 M k → i = k) → disF r M U = true := by
  intro r
  induction r with
  | zero => intro M U _ _; rfl
  | succ r ih =>
    intro M U a c
    show Tammes.FaceK.and2 (Nat.beq (U &&& 1 <<< (M % 64)) 0) (disF r (M >>> 6) (U ||| 1 <<< (M % 64))) = true
    have sh : ∀ i, f6 (M >>> 6) i = f6 M (i + 1) := fun i => by rw [f6, f6, ← Nat.shiftRight_add]; congr 2; ring
    have e0 : f6 M 0 = M % 64 := by simp [f6]
    rw [and2T, Lines.Gen.beq_iff]
    refine ⟨Nat.eq_of_testBit_eq fun i => ?_, ih (fun i hi => ?_) fun i hi k hk e => ?_⟩
    · rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases q : M % 64 = i
      · rw [← q, ← e0, a 0 (by omega)]; rfl
      · simp [q]
    · rw [sh, Nat.testBit_or, a (i + 1) (by omega), Nat.one_shiftLeft, Nat.testBit_two_pow, ← e0]
      have : f6 M 0 ≠ f6 M (i + 1) := fun e => absurd (c 0 (by omega) (i + 1) (by omega) e) (by omega)
      simp [this]
    · rw [sh, sh] at e; have := c _ (by omega) _ (by omega) e; omega
theorem facF_of : ∀ (r : ℕ) {W : ℕ}, (∀ k < r, (H >>> ((A >>> (6 * (W >>> (18 * k) % 64)) &&& MA) + (B >>> (6 * (W >>> (18 * k + 6) % 64)) &&& MB))) % 256 = f6 L (W >>> (18 * k + 12) % 64)) →
    facF A B MA MB L H r W = true := by
  intro r
  induction r with
  | zero => intro W _; rfl
  | succ r ih =>
    intro W h
    show Tammes.FaceK.and2 (Nat.beq ((H >>> (((A >>> (6 * (W % 64))) &&& MA) + ((B >>> (6 * ((W >>> 6) % 64))) &&& MB))) % 256) (f6 L ((W >>> 12) % 64))) (facF A B MA MB L H r (W >>> 18)) = true
    rw [and2T, Lines.Gen.beq_iff]
    refine ⟨by simpa using h 0 (by omega), ih fun k hk => ?_⟩
    have := h (k + 1) (by omega)
    rw [shr2, shr2, shr2, show 18 + 18 * k = 18 * (k + 1) by ring, show 18 + (18 * k + 6) = 18 * (k + 1) + 6 by ring, show 18 + (18 * k + 12) = 18 * (k + 1) + 12 by ring]
    exact this
theorem degF_of {Q : ℕ} : ∀ (r : ℕ) {W : ℕ}, (∀ k < r, W >>> (10 * k + 6) % 16 ≠ 0 ∧ (G >>> (Q >>> (6 * (W >>> (10 * k) % 64)) &&& 252)) &&& 15 = W >>> (10 * k + 6) % 16) → degF Q G r W = true := by
  intro r
  induction r with
  | zero => intro W _; rfl
  | succ r ih =>
    intro W h
    show Tammes.FaceK.and2 (Nat.blt 0 ((W >>> 6) % 16)) (Tammes.FaceK.and2 (Nat.beq ((G >>> ((Q >>> (6 * (W % 64))) &&& 252)) &&& 15) ((W >>> 6) % 16)) (degF Q G r (W >>> 10))) = true
    rw [and2T, and2T, Lines.Gen.beq_iff, Nat.blt_eq]
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add, Nat.shiftRight_zero] at h0
    refine ⟨Nat.pos_of_ne_zero h0.1, h0.2, ih fun k hk => ?_⟩
    have := h (k + 1) (by omega)
    rw [shr2, shr2, show 10 + (10 * k + 6) = 10 * (k + 1) + 6 by ring, show 10 + 10 * k = 10 * (k + 1) by ring]
    exact this

/-! ### one pattern instead of all look-ups -/
theorem chk {M1 M0 : ℕ} (a : ∀ i < n, z.testBit i = true → M1.testBit (p + i) = true) (b : ∀ i < n, z.testBit i = false → M0.testBit (p + i) = true)
    (dj : M1 &&& M0 = 0) (e : X &&& (M1 ||| M0) = M1) (hz : z < 2 ^ n) : (X >>> p) % 2 ^ n = z := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < n
  · have e' := congrArg (·.testBit (p + i)) e
    have d' := congrArg (·.testBit (p + i)) dj
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at e' d'
    cases q : z.testBit i
    · have := b i hi q
      rw [this] at e' d'
      rw [Bool.and_true] at d'
      rw [d'] at e'
      simpa [hi] using e'
    · have := a i hi q
      rw [this] at e'
      revert e'
      cases X.testBit (p + i) <;> simp [hi]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp [hi]
theorem part {N a w : ℕ} (h : a + w ≤ N) : (X % 2 ^ N) >>> a % 2 ^ w = X >>> a % 2 ^ w := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  by_cases hi : i < w
  · simp [hi, show a + i < N by omega]
  · simp [hi]
/-- a field that is read after a shift to the left -/
theorem shl {c w : ℕ} : ((g <<< c) >>> k) &&& (2 ^ c * (2 ^ w - 1)) = 2 ^ c * (g >>> k % 2 ^ w) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : c ≤ i
  · rw [show k + i - c = k + (i - c) by omega]; simp [h, show c ≤ k + i by omega, Bool.and_comm]
  · simp [h]
theorem shz {c w : ℕ} : ((g <<< c) >>> (k + c)) &&& (2 ^ w - 1) = g >>> k % 2 ^ w := by
  rw [Nat.and_two_pow_sub_one_eq_mod]; congr 1
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, show k + c + i - c = k + i by omega]; simp [show c ≤ k + c + i by omega]

/-- value and mask of a field -/
def vq (c w p z : ℕ) : ℕ := (z ||| (z ^^^ (2 ^ w - 1)) <<< c) <<< p
theorem vq1 {c w : ℕ} (h : z.testBit i = true) : (vq c w p z).testBit (p + i) = true := by
  rw [vq, Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, Nat.testBit_or, h]; simp
theorem vq0 {c w : ℕ} (hi : i < w) (h : z.testBit i = false) : (vq c w p z).testBit (c + (p + i)) = true := by
  rw [vq, Nat.testBit_shiftLeft, show c + (p + i) - p = c + i by omega, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, Nat.testBit_xor, h, Nat.testBit_two_pow_sub_one]
  simp [hi]; omega
theorem f1_eq : f1 (g <<< 3) k = vq 32768 8 (8 * (g >>> k % 4096)) (g >>> (k + 12) % 64) := by
  show ((((g <<< 3) >>> (k + 15) &&& 63) ||| ((((g <<< 3) >>> (k + 15) &&& 63) ^^^ 255) <<< 32768))) <<< ((g <<< 3) >>> k &&& 32760) = _
  rw [show (g <<< 3) >>> k &&& 32760 = 8 * (g >>> k % 4096) from shl (c := 3) (w := 12), show (g <<< 3) >>> (k + 15) &&& 63 = g >>> (k + 12) % 64 from shz (k := k + 12) (c := 3) (w := 6)]
  rfl
theorem d1_eq : d1 (g <<< 2) k = vq 256 4 (4 * (g >>> k % 64)) (g >>> (k + 6) % 16) := by
  show ((((g <<< 2) >>> (k + 8) &&& 15) ||| ((((g <<< 2) >>> (k + 8) &&& 15) ^^^ 15) <<< 256))) <<< ((g <<< 2) >>> k &&& 252) = _
  rw [show (g <<< 2) >>> k &&& 252 = 4 * (g >>> k % 64) from shl (c := 2) (w := 6), show (g <<< 2) >>> (k + 8) &&& 15 = g >>> (k + 6) % 16 from shz (k := k + 6) (c := 2) (w := 4)]
  rfl
theorem fc6_of {m : ℕ} (hm : m < 6) (h : (f1 (g <<< 3) (18 * m)).testBit i = true) : (fc6 g).testBit i = true := by
  show (f1 (g <<< 3) 0 ||| f1 (g <<< 3) 18 ||| (f1 (g <<< 3) 36 ||| f1 (g <<< 3) 54) ||| (f1 (g <<< 3) 72 ||| f1 (g <<< 3) 90)).testBit i = true
  simp only [Nat.testBit_or, Bool.or_eq_true]
  interval_cases m <;> simp only [Nat.mul_zero, Nat.reduceMul] at h <;> simp [h]
theorem d4_of {m : ℕ} (hm : m < 4) (h : (d1 (g <<< 2) (10 * m)).testBit i = true) : (d4 g).testBit i = true := by
  show (d1 (g <<< 2) 0 ||| d1 (g <<< 2) 10 ||| (d1 (g <<< 2) 20 ||| d1 (g <<< 2) 30)).testBit i = true
  simp only [Nat.testBit_or, Bool.or_eq_true]
  interval_cases m <;> simp only [Nat.mul_zero, Nat.reduceMul] at h <;> simp [h]
theorem fs_of (hk : k < n) (h : (fc6 (I >>> (108 * k) % 2 ^ 108)).testBit i = true) : (fs I n).testBit i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : fs I (n + 1) = fs I n ||| Tammes.FaceK.force (I >>> (108 * n) % 324518553658426726783156020576256) fc6 := rfl
    rw [e, frc, Nat.testBit_or, Bool.or_eq_true]
    by_cases q : k = n
    · subst q; exact Or.inr h
    · exact Or.inl (ih (by omega))
theorem ds_of (hk : k < n) (h : (d4 (I >>> (40 * k) % 2 ^ 40)).testBit i = true) : (ds I n).testBit i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : ds I (n + 1) = ds I n ||| Tammes.FaceK.force (I >>> (40 * n) % 1099511627776) d4 := rfl
    rw [e, frc, Nat.testBit_or, Bool.or_eq_true]
    by_cases q : k = n
    · subst q; exact Or.inr h
    · exact Or.inl (ih (by omega))
/-- the face number `k` is in the pattern -/
theorem fs_vq (hk : k < f) (h : (vq 32768 8 (8 * (I >>> (18 * k) % 4096)) (I >>> (18 * k + 12) % 64)).testBit i = true) : (fs I ((f + 5) / 6)).testBit i = true := by
  refine fs_of (k := k / 6) (by omega) (fc6_of (m := k % 6) (Nat.mod_lt _ (by norm_num)) ?_)
  rw [f1_eq, show (4096 : ℕ) = 2 ^ 12 from rfl, show (64 : ℕ) = 2 ^ 6 from rfl, part (by omega), part (by omega), shr2, shr2, show 108 * (k / 6) + 18 * (k % 6) = 18 * k by omega,
    show 108 * (k / 6) + (18 * (k % 6) + 12) = 18 * k + 12 by omega]
  exact h
theorem ds_vq (hk : k < f) (h : (vq 256 4 (4 * (I >>> (10 * k) % 64)) (I >>> (10 * k + 6) % 16)).testBit i = true) : (ds I ((f + 3) / 4)).testBit i = true := by
  refine ds_of (k := k / 4) (by omega) (d4_of (m := k % 4) (Nat.mod_lt _ (by norm_num)) ?_)
  rw [d1_eq, show (64 : ℕ) = 2 ^ 6 from rfl, show (16 : ℕ) = 2 ^ 4 from rfl, part (by omega), part (by omega), shr2, shr2, show 40 * (k / 4) + 10 * (k % 4) = 10 * k by omega,
    show 40 * (k / 4) + (10 * (k % 4) + 6) = 10 * k + 6 by omega]
  exact h
/-- the test of a state shows every field of the pattern -/
theorem look1 {c w : ℕ} (dj : T % (1 <<< c) &&& T >>> c = 0) (e : X &&& (T % (1 <<< c) ||| T >>> c) = T % (1 <<< c)) (hp : p + w ≤ c) (hz : z < 2 ^ w)
    (h : ∀ i, (vq c w p z).testBit i = true → T.testBit i = true) : (X >>> p) % 2 ^ w = z := by
  refine chk (fun i hi q => ?_) (fun i hi q => ?_) dj e hz
  · rw [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, h _ (vq1 q)]; simp; omega
  · rw [Nat.testBit_shiftRight]; exact h _ (vq0 hi q)

/-! ### all vertices different -/
theorem le_bit : (le L).testBit i = true ↔ L.testBit i = true ∧ i < 144 ∧ i % 6 ≠ 0 := by
  show (L &&& e62).testBit i = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, be62]
  constructor
  · rintro ⟨h, u, hu, b, hb, rfl, c⟩
    have : b ≠ 0 := by simpa using c
    exact ⟨h, by omega, by omega⟩
  · rintro ⟨h, a, c⟩; exact ⟨h, i / 6, by omega, i % 6, by omega, by omega, by simpa using c⟩
theorem g150_lt : g150 < 2 ^ 3750 := by decide +kernel
theorem g144_lt : g144 < 2 ^ 3750 := by decide +kernel
theorem g6_lt : g6 < 2 ^ 150 := by decide +kernel
theorem dl_bit (hi : i < 25) (hk : k < 150) : (le L * g150).testBit (150 * i + k) = (le L).testBit k := by
  rw [Bool.eq_iff_iff, mul_bit 3750 g150_lt]
  · constructor
    · rintro ⟨s, s1, s2, s3⟩
      obtain ⟨m, hm, rfl⟩ := b150.mp s1
      have := (le_bit.mp s3).2.1
      rw [show 150 * i + k - 150 * m = k by omega] at s3; exact s3
    · intro h; exact ⟨150 * i, b150.mpr ⟨i, hi, rfl⟩, by omega, by rw [Nat.add_sub_cancel_left]; exact h⟩
  · intro i s t hs ht si ti a c
    obtain ⟨k, hk, rfl⟩ := b150.mp hs
    obtain ⟨m, hm, rfl⟩ := b150.mp ht
    have := (le_bit.mp a).2.1; have := (le_bit.mp c).2.1
    omega
theorem dr0 : (le L * g144 &&& m150).testBit s = true → ∃ i < 25, ∃ b < 6, s = 150 * i + b := by
  rw [Nat.testBit_and, Bool.and_eq_true, bm150]; exact And.right
theorem dr1 (hi : i < 24) (hb : b < 6) : (le L * g144 &&& m150).testBit (150 * i + b) = (le L).testBit (6 * i + b) := by
  rw [Bool.eq_iff_iff, Nat.testBit_and, Bool.and_eq_true, mul_bit 3750 g144_lt]
  · constructor
    · rintro ⟨⟨s, s1, s2, s3⟩, -⟩
      obtain ⟨m, hm, rfl⟩ := b144.mp s1
      have := (le_bit.mp s3).2.1
      rw [show 150 * i + b - 144 * m = 6 * i + b by omega] at s3; exact s3
    · intro h
      exact ⟨⟨144 * i, b144.mpr ⟨i, by omega, rfl⟩, by omega, by rw [show 150 * i + b - 144 * i = 6 * i + b by omega]; exact h⟩, bm150.mpr ⟨i, by omega, b, hb, rfl⟩⟩
  · intro i s t hs ht si ti a c
    obtain ⟨k, hk, rfl⟩ := b144.mp hs
    obtain ⟨m, hm, rfl⟩ := b144.mp ht
    have := (le_bit.mp a).2.1; have := (le_bit.mp c).2.1
    omega
theorem dr_bit (hi : i < 24) (hk : k < 25) (hb : b < 6) : ((le L * g144 &&& m150) * g6).testBit (150 * i + 6 * k + b) = (le L).testBit (6 * i + b) := by
  rw [← dr1 hi hb, Bool.eq_iff_iff, mul_bit 150 g6_lt]
  · constructor
    · rintro ⟨s, s1, s2, s3⟩
      obtain ⟨m, hm, rfl⟩ := b6.mp s1
      obtain ⟨i', hi', b', hb', e⟩ := dr0 s3
      rw [show 150 * i + 6 * k + b - 6 * m = 150 * i + b by omega] at s3; exact s3
    · intro h; exact ⟨6 * k, b6.mpr ⟨k, hk, rfl⟩, by omega, by rw [show 150 * i + 6 * k + b - 6 * k = 150 * i + b by omega]; exact h⟩
  · intro i s t hs ht si ti a c
    obtain ⟨k, hk, rfl⟩ := b6.mp hs
    obtain ⟨m, hm, rfl⟩ := b6.mp ht
    obtain ⟨i1, h1, b1, h1', e1⟩ := dr0 a
    obtain ⟨i2, h2, b2, h2', e2⟩ := dr0 c
    omega
theorem off_in (v24 : v ≤ 24) (hi : i < v) (ik : i < k) (hk : k < v ∨ k = 24) : (offv v).testBit (150 * i + 6 * k) = true := by
  show (off &&& ((((1 <<< (6 * v)) - 1) ||| 63 <<< 144) * g150) % (1 <<< (150 * v))).testBit _ = true
  have rl (i : ℕ) (h : (((1 <<< (6 * v)) - 1) ||| 63 <<< 144).testBit i = true) : i < 150 := by
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Bool.and_eq_true, t63] at h
    simp only [decide_eq_true_eq] at h; omega
  rw [Nat.testBit_and, Bool.and_eq_true, boff, Nat.one_shiftLeft (150 * v), Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, mul_bit 3750 g150_lt]
  · refine ⟨⟨i, by omega, k, by omega, rfl, ik⟩, by omega, 150 * i, b150.mpr ⟨i, by omega, rfl⟩, by omega, ?_⟩
    rw [Nat.add_sub_cancel_left, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Bool.and_eq_true, t63]
    simp only [decide_eq_true_eq]
    rcases hk with h | rfl
    · left; omega
    · right; omega
  · intro i s t hs ht si ti a c
    obtain ⟨k, hk, rfl⟩ := b150.mp hs
    obtain ⟨m, hm, rfl⟩ := b150.mp ht
    have := rl _ a; have := rl _ c
    omega
theorem dis_ok (v24 : v ≤ 24) (h : dis v L = true) (hi : i < v) (ik : i < k) (hk : k < v ∨ k = 24) : ∃ b < 6, (le L).testBit (6 * k + b) ≠ (le L).testBit (6 * i + b) := by
  have e : nz1 (le L * g150 ^^^ (le L * g144 &&& m150) * g6) &&& offv v = offv v := Lines.Gen.beq_iff.mp h
  have o := off_in v24 hi ik hk
  have := congrArg (·.testBit (150 * i + 6 * k)) e
  simp only [Nat.testBit_and, o, Bool.and_true] at this
  obtain ⟨b, hb, q⟩ := nz_bit.mp this
  refine ⟨b, hb, fun e => ?_⟩
  rw [Nat.testBit_xor, dr_bit (by omega) (by omega) hb, Nat.add_assoc, dl_bit (by omega) (by omega), e, Bool.xor_self] at q
  exact absurd q (by simp)

/-! ### the small map -/
theorem okj_ok (h : okj P j = true) : j < 32768 ∧ nv P j ≤ 24 ∧ Sm P j ∧ (∀ s, Sj s → lab P j s / 2 < nv P j) ∧ ∀ i < nd P j, W0 P j >>> (18 * nf P j + 10 * i + 6) % 16 ≠ 0 := by
  unfold okj at h
  simp only [and2T, Lines.Gen.beq_iff, Nat.blt_eq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have v24 : nv P j ≤ 24 := Nat.le_of_ble_eq_true h2
  have hB : Sm P j := h3
  have hB' := hB
  unfold Sm at hB'
  refine ⟨h1, v24, hB, fun s hs => ?_, fun i hi z => ?_⟩
  · have e : hit P j % (1 <<< (768 * nv P j)) % M768 = lm P j := h4
    have q : (lm P j).testBit s = true := (lm_bit hB).mpr hs
    have hb (i : ℕ) : (hit P j % 2 ^ (768 * nv P j)).testBit i = true ↔ i < 768 * nv P j ∧ ∃ u < 24, ∃ s, Sj s ∧ i = 768 * u + s ∧ lab P j s / 2 = u := by
      rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, hit_bit hB]
    rw [← e, m768, Nat.one_shiftLeft, fold_bit (R := 768) (n := nv P j) (by norm_num) (Nat.mod_lt _ (Nat.two_pow_pos _))] at q
    · obtain ⟨-, u, hu, q⟩ := q
      obtain ⟨-, w, hw, t, ht, e, l⟩ := (hb _).mp q
      have := hs.top; have := ht.top
      have : t = s := by omega
      subst this; omega
    · intro r hr u hu t ht a c
      obtain ⟨-, w, hw, s1, h1, e1, l1⟩ := (hb _).mp a
      obtain ⟨-, w', hw', s2, h2, e2, l2⟩ := (hb _).mp c
      have := h1.top; have := h2.top
      have : s1 = s2 := by omega
      subst this; omega
    · intro u hu
      rw [← Bool.not_eq_true, hb]
      rintro ⟨-, w, hw, s1, h1, e1, l1⟩
      have := h1.top; omega
  · have g : (g10 % (1 <<< (10 * nd P j))).testBit (10 * i) = true := by
      rw [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, Bool.and_eq_true, b10]; exact ⟨by simp; omega, i, by omega, rfl⟩
    have e : nz0 (nz0 (dn P j) >>> 1 ||| dn P j) &&& g10 % (1 <<< (10 * nd P j)) = g10 % (1 <<< (10 * nd P j)) := h5
    have q := congrArg (·.testBit (10 * i)) e
    simp only [Nat.testBit_and, g, Bool.and_true] at q
    have d (b : ℕ) (hb : b < 4) : (dn P j).testBit (10 * i + b) = false := by
      show (pw P j >>> (18 * nf P j + 6)).testBit _ = false
      rw [Nat.testBit_shiftRight, ← Bool.not_eq_true, pw_bit, not_and]
      intro _ w
      have := congrArg (·.testBit b) z
      simp only [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.zero_testBit, hb, decide_true, Bool.true_and] at this
      rw [show 18 * nf P j + 6 + (10 * i + b) = 18 * nf P j + 10 * i + 6 + b by omega, this] at w
      exact absurd w (by simp)
    have n0 (x : ℕ) : nz0 x = x ||| x >>> 1 := rfl
    simp only [n0, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at q
    have d0 := d 0 (by norm_num); have d1 := d 1 (by norm_num); have d2 := d 2 (by norm_num); have d3 := d 3 (by norm_num)
    rw [Nat.add_zero] at d0
    simp only [show 1 + 10 * i = 10 * i + 1 by omega, show 1 + (10 * i + 1) = 10 * i + 2 by omega, show 1 + (10 * i + 2) = 10 * i + 3 by omega, d0, d1, d2, d3] at q
    simp at q

/-- the images are those of the old exit -/
theorem ims_img (hB : Sm P j) (v24 : nv P j ≤ 24) (hs : Sj s) (h : lab P j s / 2 < nv P j) :
    ims P j (e % 2 ^ (6 * nv P j)) >>> s % 64 = Lines.Forbid.img (Fa.cut (nv P j) e) (lab P j s) := by
  have hL : e % 2 ^ (6 * nv P j) < 2 ^ 144 := lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine Nat.eq_of_testBit_eq fun b => ?_
  rw [show (64 : ℕ) = 2 ^ 6 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hb : b < 6
  · rw [ims_bit hB hL hs hb (by omega), img_bit hb, cut_bit (by omega), if_pos (by omega), Nat.testBit_mod_two_pow]
    simp [hb, show 6 * (lab P j s / 2) + b < 6 * nv P j by omega]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le img_lt (show 64 ≤ 2 ^ b from Nat.pow_le_pow_right (n := 2) (i := 6) (by norm_num) (by omega)))]; simp [hb]
theorem img64 {C : ℕ} : Lines.Forbid.img C x < 64 := img_lt

theorem core {o E : ℕ} (ho : o < 2 ^ 64) (okJ : okj P j = true) (okD : dis (nv P j) (E % 2 ^ (6 * nv P j)) = true)
    (djh : p1 P j (E % 2 ^ (6 * nv P j)) &&& p0 P j (E % 2 ^ (6 * nv P j)) = 0) (djg : q1 P j (E % 2 ^ (6 * nv P j)) &&& q0 P j (E % 2 ^ (6 * nv P j)) = 0)
    (oh : H &&& pm P j (E % 2 ^ (6 * nv P j)) = p1 P j (E % 2 ^ (6 * nv P j))) (og : G &&& qm P j (E % 2 ^ (6 * nv P j)) = q1 P j (E % 2 ^ (6 * nv P j))) :
    Fa.okF o (codeK P j) 0 E H G = true := by
  obtain ⟨-, v24, hB, cov, dnz⟩ := okj_ok okJ
  have hL : E % 2 ^ (6 * nv P j) < 2 ^ 144 := lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨C, hC⟩ : ∃ C, Fa.cut (nv P j) E = C := ⟨_, rfl⟩
  have im : ∀ s, Sj s → ims P j (E % 2 ^ (6 * nv P j)) >>> s % 64 = Lines.Forbid.img C (lab P j s) := fun s hs => hC ▸ ims_img hB v24 hs (cov s hs)
  have hC2 : C < 2 ^ 192 := hC ▸ cut_lt
  have bo : ∀ x < 64, f6 (both (spread C)) x = Lines.Forbid.img C x := fun x hx => both_img hC2 hx
  unfold Fa.okF
  simp only [frc, and2T, sel_eq]
  rw [show Nat.mod (Nat.shiftRight (codeK P j) 16) 256 = nv P j from rfl, hC, if_pos (by rfl)]
  rw [show Nat.shiftRight (salt (codeK P j) o) 64 = W0 P j from salt_eq ho,
    show Nat.shiftRight (salt (codeK P j) o) (Nat.add 64 (Nat.mul 18 (Nat.mod (codeK P j) 256))) = W0 P j >>> (18 * nf P j) by
      show salt (codeK P j) o >>> (64 + 18 * nf P j) = _
      rw [Nat.shiftRight_add, salt_eq ho]; rfl]
  refine ⟨?_, ?_, ?_⟩
  · -- the vertices
    have fl (i : ℕ) (hi : i < nv P j) (b : ℕ) (hb : b < 6) : (f6 (C &&& F62) i).testBit b = (le (E % 2 ^ (6 * nv P j))).testBit (6 * i + b) := by
      rw [f6_bit, Nat.testBit_and, F62_bit _ (by omega), ← hC, cut_bit (by omega), if_pos (by omega), Bool.eq_iff_iff, le_bit, Nat.testBit_mod_two_pow]
      simp [hb, show 6 * i + b < 6 * nv P j by omega, show 6 * i + b < 144 by omega]
    refine disF_of _ (fun i hi => ?_) fun i hi k hk q => ?_
    · by_contra q
      have z : f6 (C &&& F62) i = 0 := by
        by_contra n0
        change ¬ Nat.testBit 1 (f6 (C &&& F62) i) = false at q
        rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow n0)] at q; exact q rfl
      obtain ⟨b, hb, h⟩ := dis_ok v24 okD hi (show i < 24 by omega) (Or.inr rfl)
      refine h ?_
      rw [← fl i hi b hb, z, Nat.zero_testBit, ← Bool.not_eq_true, le_bit]; omega
    · by_contra ne
      have main : ∀ i k, i < nv P j → k < nv P j → i < k → f6 (C &&& F62) i = f6 (C &&& F62) k → False := fun i k hi hk ik q => by
        obtain ⟨b, hb, h⟩ := dis_ok v24 okD hi ik (Or.inl hk)
        exact h (by rw [← fl i hi b hb, ← fl k hk b hb, q])
      rcases lt_trichotomy i k with h | h | h
      · exact main i k hi hk h q
      · exact ne h
      · exact main k i hk hi h q.symm
  · -- the faces
    refine facF_of _ fun k hk => ?_
    have hk : k < nf P j := hk
    have s1 : Sj (18 * k) := Or.inl ⟨3 * k, by omega, by omega⟩
    have s2 : Sj (18 * k + 6) := Or.inl ⟨3 * k + 1, by omega, by omega⟩
    have s3 : Sj (18 * k + 12) := Or.inl ⟨3 * k + 2, by omega, by omega⟩
    rw [show (W0 P j) >>> (18 * k) % 64 = lab P j (18 * k) from rfl, show (W0 P j) >>> (18 * k + 6) % 64 = lab P j (18 * k + 6) from rfl, show (W0 P j) >>> (18 * k + 12) % 64 = lab P j (18 * k + 12) from rfl,
      s8, s512, bo _ lab_lt, bo _ lab_lt, bo _ lab_lt, ← im _ s1, ← im _ s2, ← im _ s3]
    have hB' := hB
    unfold Sm at hB'
    generalize hI : ims P j (E % 2 ^ (6 * nv P j)) = I
    have q : 8 * (I >>> (18 * k) % 64) + 512 * (I >>> (18 * k + 6) % 64) = 8 * ((I % 2 ^ (18 * nf P j)) >>> (18 * k) % 4096) := by
      rw [show (4096 : ℕ) = 2 ^ 12 from rfl, part (by omega), Nat.shiftRight_add I (18 * k) 6]
      generalize I >>> (18 * k) = X
      rw [Nat.shiftRight_eq_div_pow]; omega
    have q3 : I >>> (18 * k + 12) % 64 = (I % 2 ^ (18 * nf P j)) >>> (18 * k + 12) % 64 := by
      rw [show (64 : ℕ) = 2 ^ 6 from rfl, part (by omega)]
    rw [q, q3, show (256 : ℕ) = 2 ^ 8 from rfl]
    have et : tf P j (E % 2 ^ (6 * nv P j)) = fs (I % 2 ^ (18 * nf P j)) ((nf P j + 5) / 6) := by
      show fs (ims P j (E % 2 ^ (6 * nv P j)) % (1 <<< (18 * nf P j))) ((nf P j + 5) / 6) = _
      rw [hI, Nat.one_shiftLeft]
    refine look1 (T := tf P j (E % 2 ^ (6 * nv P j))) (c := 32768) (w := 8) djh oh ?_ (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)) fun i h => ?_
    · have := Nat.mod_lt ((I % 2 ^ (18 * nf P j)) >>> (18 * k)) (show 0 < 4096 by norm_num); omega
    · rw [et]; exact fs_vq hk h
  · -- the degrees
    refine degF_of _ fun k hk => ?_
    have hk : k < nd P j := hk
    have s1 : Sj (18 * nf P j + 10 * k) := Or.inr ⟨k, hk, rfl⟩
    rw [shr2, shr2, show 18 * nf P j + (10 * k + 6) = 18 * nf P j + 10 * k + 6 by ring]
    refine ⟨dnz k hk, ?_⟩
    rw [show (W0 P j) >>> (18 * nf P j + 10 * k) % 64 = lab P j (18 * nf P j + 10 * k) from rfl, s4, bo _ lab_lt, ← im _ s1]
    have hB' := hB
    unfold Sm at hB'
    have q : (W0 P j) >>> (18 * nf P j + 10 * k + 6) % 16 = ims P j (E % 2 ^ (6 * nv P j)) >>> (18 * nf P j + 10 * k + 6) % 16 := by
      refine Nat.eq_of_testBit_eq fun b => ?_
      rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
      by_cases hb : b < 4
      · rw [ims_deg hB hL hk hb]
      · simp [hb]
    rw [q, show (15 : ℕ) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show (16 : ℕ) = 2 ^ 4 from rfl]
    refine look1 (T := td P j (E % 2 ^ (6 * nv P j))) (c := 256) (w := 4) djg og ?_ (Nat.mod_lt _ (by norm_num)) fun i h => ?_
    · have := Nat.mod_lt (ims P j (E % 2 ^ (6 * nv P j)) >>> (18 * nf P j + 10 * k)) (show 0 < 64 by norm_num); omega
    · show (ds (ims P j (E % 2 ^ (6 * nv P j)) >>> (18 * nf P j)) ((nd P j + 3) / 4)).testBit i = true
      refine ds_vq hk ?_
      rw [shr2, shr2, show 18 * nf P j + (10 * k + 6) = 18 * nf P j + 10 * k + 6 by ring]
      exact h
/-- **the new test shows the old one** -/
theorem okN_ok {o : ℕ} (ho : o < 2 ^ 64) (ok : okN P len e H G = true) : Nat.blt (e % 32768) len = true ∧ Fa.okF o (codeK P (e % 32768)) (e >>> 15 % 2) (e >>> 16) H G = true := by
  unfold okN at ok
  simp only [frc, and2T, Lines.Gen.beq_iff] at ok
  obtain ⟨jl, ok1, oh, og⟩ := ok
  unfold okL at ok1
  simp only [and2T, Lines.Gen.beq_iff] at ok1
  obtain ⟨okJ, okD, djh, djg⟩ := ok1
  have j15 : e % 65536 < 32768 := (okj_ok okJ).1
  have ej : e % 32768 = Nat.mod e 65536 := by show e % 32768 = e % 65536; omega
  have e0 : e >>> 15 % 2 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have eL : Nat.mod (Nat.shiftRight e 16) (vm P (Nat.mod e 65536)) = (e >>> 16) % 2 ^ (6 * nv P (Nat.mod e 65536)) := by
    show (e >>> 16) % (1 <<< (6 * nv P (Nat.mod e 65536))) = _; rw [Nat.one_shiftLeft]
  rw [eL] at okD oh og djh djg
  rw [ej, e0]
  exact ⟨jl, core ho okJ okD djh djg oh og⟩
end

/-! ### exit L -/
section
open Tammes.FaceK
local notation "TB" => Lines.Gen.W.lenTab
set_option exponentiation.threshold 600
variable {T A K H G S bud cap W U R a b r d : ℕ}


theorem lenP_mono {k k' : ℕ → ℕ → Bool} (h : ∀ W U, k W U = true → k' W U = true) : ∀ (r : ℕ) {W U : ℕ}, lenP T k r W U = true → lenP T k' r W U = true := by
  intro r
  induction r with
  | zero => intro W U; exact h W U
  | succ r ih =>
    intro W U ok
    have e (k : ℕ → ℕ → Bool) : lenP T k (r + 1) W U = lenP T k r (W >>> 6) (lenE T (W % 4096) (U ||| 1 <<< (W % 4096))) := by
      show force _ _ = _; simp only [frc]; rfl
    rw [e] at ok ⊢; exact ih ok
theorem lenS_mono {q : ℕ → ℕ → ℕ} {k k' : ℕ → Bool} (h : ∀ U, k U = true → k' U = true) : ∀ (r : ℕ) {b U : ℕ}, lenS T A q k r b U = true → lenS T A q k' r b U = true := by
  intro r
  induction r with
  | zero => intro b U ok; exact and2T.mpr ⟨(and2T.mp ok).1, h U (and2T.mp ok).2⟩
  | succ r ih =>
    intro b U ok
    have e (k : ℕ → Bool) : lenS T A q k (r + 1) b U = lenS T A q k r ((A >>> (8 * b)) % 256) (lenE T (q ((A >>> (8 * b)) % 256) b) U) := by
      show force _ _ = _; simp only [frc]; rfl
    rw [e] at ok ⊢; exact ih ok
theorem e512 : Nat.pow 2 512 = 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096 := by decide +kernel
theorem lenD_mono {k k' : ℕ → ℕ → ℕ → Bool} (h : ∀ W U R, k W U R = true → k' W U R = true) (ok : lenD T S H G k W U R = true) : lenD T S H G k' W U R = true := by
  unfold lenD at ok ⊢
  simp only [frc, sel_eq] at ok ⊢
  split_ifs at ok ⊢
  · exact lenS_mono (fun U o => h _ _ _ o) _ ok
  · exact lenS_mono (fun U o => h _ _ _ o) _ ok
  · exact lenP_mono (fun V U o => and2T.mpr ⟨(and2T.mp o).1, h _ _ _ (and2T.mp o).2⟩) _ ok

/-- the walk around a star: its edges and its end -/
theorem lenS_su {q : ℕ → ℕ → ℕ} {k : ℕ → Bool} : ∀ (r : ℕ) {b U : ℕ}, lenS TB A q k r b U = and2 (sb A r b) (k (U ||| su A a q r b)) := by
  intro r
  induction r with
  | zero => intro b U; show and2 (Nat.blt 0 b) (k U) = and2 (Nat.blt 0 b) (k (U ||| 0)); rw [Nat.or_zero]
  | succ r ih =>
    intro b U
    have e1 : lenS TB A q k (r + 1) b U = lenS TB A q k r ((A >>> (8 * b)) % 256) (lenE TB (q ((A >>> (8 * b)) % 256) b) U) := by
      show force _ _ = _; simp only [frc]; rfl
    have e2 : sb A (r + 1) b = sb A r ((A >>> (8 * b)) % 256) := by show force _ _ = _; rw [frc]; rfl
    have e3 : su A a q (r + 1) b = eb (q ((A >>> (8 * b)) % 256) b) ||| su A a q r ((A >>> (8 * b)) % 256) := by show force _ _ = _; rw [frc]; rfl
    rw [e1, e2, e3, ih, ← Nat.or_assoc]; rfl

theorem lenP_succ {k : ℕ → ℕ → Bool} (r W U : ℕ) : lenP T k (r + 1) W U = lenP T k r (W >>> 6) (lenE T (W % 4096) (U ||| 1 <<< (W % 4096))) := by
  show force _ _ = _; simp only [frc]; rfl
theorem lenE_pu (q U : ℕ) : lenE TB q (U ||| 1 <<< q) = U ||| pu1 q := by
  show U ||| 1 <<< q ||| eb q = U ||| (1 <<< q ||| eb q); rw [Nat.or_assoc]
/-- a path with four edges -/
theorem lenP4 {k : ℕ → ℕ → Bool} : lenP TB k 4 W U = k (W >>> 24) (U ||| (pu1 (W % 4096) ||| pu1 (W >>> 6 % 4096) ||| (pu1 (W >>> 12 % 4096) ||| pu1 (W >>> 18 % 4096)))) := by
  rw [lenP_succ, lenP_succ, lenP_succ, lenP_succ]
  simp only [lenE_pu, ← Nat.shiftRight_add]
  show k _ _ = k _ _
  congr 1
  simp only [Nat.or_assoc]
theorem set_ok {k k' : ℕ → ℕ → ℕ → Bool} (h : ∀ W U R, k W U R = true → k' W U R = true) (ok : lset S K H G k W U R = true) : lenD TB S H G k' W U R = true := by
  unfold lset at ok
  rw [sel_eq, sel_eq] at ok
  split_ifs at ok with z f
  · simp only [frc] at ok
    obtain ⟨o1, o2⟩ := and2T.mp ok
    have o2 := h _ _ _ o2
    unfold lenD
    simp only [frc, sel_eq]
    rw [if_pos z]
    have ea : Nat.mod (Nat.mod (Nat.shiftRight W 6) 4096) 64 = Nat.mod (Nat.shiftRight W 6) 64 := by
      show W >>> 6 % 4096 % 64 = W >>> 6 % 64; omega
    have eb' : Nat.shiftRight (Nat.mod (Nat.shiftRight W 6) 4096) 6 = Nat.mod (Nat.shiftRight (Nat.shiftRight W 6) 6) 64 := by
      show (W >>> 6 % 4096) >>> 6 = (W >>> 6) >>> 6 % 64
      simp only [Nat.shiftRight_eq_div_pow]; omega
    have ec : Nat.shiftRight (Nat.shiftRight W 6) 12 = Nat.shiftRight W 18 := by show (W >>> 6) >>> 12 = W >>> 18; rw [← Nat.shiftRight_add]
    rw [e512]
    unfold st at o2
    rw [ea, eb'] at o1 o2
    rw [ec]
    rw [sel_eq] at o2
    split_ifs at o2 ⊢
    · rw [lenS_su (a := Nat.mod (Nat.shiftRight W 6) 64)]
      exact and2T.mpr ⟨o1, o2⟩
    · rw [lenS_su (a := Nat.mod (Nat.shiftRight W 6) 64)]
      exact and2T.mpr ⟨o1, o2⟩
  · simp only [frc] at ok
    obtain ⟨o1, o2⟩ := and2T.mp ok
    have o2 := h _ _ _ o2
    unfold lenD
    simp only [frc, sel_eq]
    rw [if_neg z, show Nat.mod W 8 = 4 from beq_iff.mp f, show Nat.shiftRight W 6 = W >>> 6 from rfl, lenP4]
    have p1 : pe (Nat.mod W 68719476736) = Nat.beq (Nat.xor (Nat.mod (W >>> 6 >>> 24) 64) 1) (Nat.mod (W >>> 6) 64) := by
      show Nat.beq ((W % 68719476736) >>> 30 ^^^ 1) ((W % 68719476736) >>> 6 % 64) = Nat.beq ((W >>> 6 >>> 24 % 64) ^^^ 1) (W >>> 6 % 64)
      rw [show (W % 68719476736) >>> 30 = W >>> 6 >>> 24 % 64 by simp only [Nat.shiftRight_eq_div_pow]; omega,
        show (W % 68719476736) >>> 6 % 64 = W >>> 6 % 64 by simp only [Nat.shiftRight_eq_div_pow]; omega]
    have p2 : pu (Nat.mod W 68719476736) = pu1 (W >>> 6 % 4096) ||| pu1 (W >>> 6 >>> 6 % 4096) ||| (pu1 (W >>> 6 >>> 12 % 4096) ||| pu1 (W >>> 6 >>> 18 % 4096)) := by
      show pu1 ((W % 68719476736) >>> 6 % 4096) ||| pu1 ((W % 68719476736) >>> 12 % 4096) ||| (pu1 ((W % 68719476736) >>> 18 % 4096) ||| pu1 ((W % 68719476736) >>> 24 % 4096)) = _
      rw [show (W % 68719476736) >>> 6 % 4096 = W >>> 6 % 4096 by simp only [Nat.shiftRight_eq_div_pow]; omega,
        show (W % 68719476736) >>> 12 % 4096 = W >>> 6 >>> 6 % 4096 by simp only [Nat.shiftRight_eq_div_pow]; omega,
        show (W % 68719476736) >>> 18 % 4096 = W >>> 6 >>> 12 % 4096 by simp only [Nat.shiftRight_eq_div_pow]; omega,
        show (W % 68719476736) >>> 24 % 4096 = W >>> 6 >>> 18 % 4096 by simp only [Nat.shiftRight_eq_div_pow]; omega]
    rw [p1] at o1
    rw [p2] at o2
    refine and2T.mpr ⟨o1, ?_⟩
    rw [show Nat.shiftRight (W >>> 6 >>> 24) 6 = W >>> 36 by show W >>> 6 >>> 24 >>> 6 = W >>> 36; simp only [← Nat.shiftRight_add]]
    exact o2
  · exact lenD_mono h ok

theorem okLn_ok (ok : okLn S bud cap W K H G = true) : okLen TB S bud cap W K H G = true := by
  unfold okLn at ok
  unfold okLen
  suffices ∀ (n W U R : ℕ), Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ U R => and2 (Nat.beq (Nat.land (Nat.mod U (Nat.shiftLeft 1 4096)) (Nat.lor K (Nat.shiftRight K 4096))) (Nat.mod U (Nat.shiftLeft 1 4096)))
      (Nat.blt (Nat.add bud R) (Nat.mul cap (Nat.mod (Nat.shiftRight U 4096) 511)))) (fun _ ih W U R => lset S K H G ih W U R) n W U R = true →
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ U R => and2 (Nat.beq (Nat.land (Nat.mod U (Nat.pow 2 4096)) (Nat.lor K (Nat.shiftRight K 4096))) (Nat.mod U (Nat.pow 2 4096)))
      (Nat.blt (Nat.add bud R) (Nat.mul cap (Nat.mod (Nat.shiftRight U 4096) 511)))) (fun _ ih W U R => lenD TB S H G ih W U R) n W U R = true from this _ _ _ _ ok
  intro n
  induction n with
  | zero =>
    intro W U R o
    have e : Nat.shiftLeft 1 4096 = Nat.pow 2 4096 := Nat.one_shiftLeft 4096
    rw [← e]; exact o
  | succ n ih => intro W U R o; exact set_ok ih o
end
end Lines.Gen.Fx

namespace Lines.Gen
open Tammes.FaceK
namespace Fx
variable {P k S bud cap E n full M len i K H Z G s : ℕ} {cs : List Cut}
theorem okF_eq {F : FamD} : okF P k F.debt F.bud F.cap E (okT F.n F.full M len E cs (F.ex P k E)) i K H Z G s = okT F.n F.full M len E cs (F.ex P k E) i K H Z G s := by
  unfold okF
  rw [sel_eq, sel_eq, sel_eq, sel_eq]
  split_ifs with a b c d
  · -- exit N
    have a : i % 16 = 6 := beq_iff.mp a
    obtain ⟨x, y⟩ := okN_ok (o := Nat.mod (Nat.add (i >>> 4) 1) 18446744073709551616) (Nat.mod_lt _ (by norm_num)) b
    symm
    unfold okT
    rw [sel_eq, sel_eq, if_pos (show Nat.beq (Nat.mod i 2) 0 = true from beq_iff.mpr (show i % 2 = 0 by omega)), if_neg (fun h => by have := beq_iff.mp h; change (i >>> 1) % 8 = 0 at this; rw [Nat.shiftRight_eq_div_pow] at this; omega)]
    have t : Nat.mod (Nat.shiftRight i 1) 8 = 3 := by show (i >>> 1) % 8 = 3; rw [Nat.shiftRight_eq_div_pow]; omega
    rw [t]
    show Lines.Forbid.exitNF P k (Lines.Gen.W.exitL F.debt F.bud F.cap) E 3 (i >>> 4) K H Z G s = true
    unfold Lines.Forbid.exitNF
    rw [sel_eq, if_pos (by rfl)]
    simp only [frc]
    exact and2T.mpr ⟨x, y⟩
  · rfl
  · -- exit L
    have c : i % 16 = 4 := beq_iff.mp c
    have x := okLn_ok d
    symm
    unfold okT
    rw [sel_eq, sel_eq, if_pos (show Nat.beq (Nat.mod i 2) 0 = true from beq_iff.mpr (show i % 2 = 0 by omega)), if_neg (fun h => by have := beq_iff.mp h; change (i >>> 1) % 8 = 0 at this; rw [Nat.shiftRight_eq_div_pow] at this; omega)]
    have t : Nat.mod (Nat.shiftRight i 1) 8 = 2 := by show (i >>> 1) % 8 = 2; rw [Nat.shiftRight_eq_div_pow]; omega
    rw [t]
    show and2 (Nat.beq 2 2) (okLen W.lenTab F.debt F.bud F.cap (E >>> (8 * (i >>> 4))) K H G) = true
    exact and2T.mpr ⟨rfl, x⟩
  · rfl
  · rfl
end Fx
theorem FamD.UnF_eq {F : FamD} {r P k M len E : ℕ} {cs : List Cut} {t : List ℕ} {A : Ag} : F.UnF r P k M len E cs t A = F.UnR r P k M len E cs t A := by
  unfold FamD.UnF FamD.UnR
  congr 1
  funext dict
  congr 1
  funext i K H Z G s
  exact Fx.okF_eq
/-- a unit without complete maps, with the faster exits -/
theorem DvR.unF {F : FamD} {No Ok : ℕ → Prop} {r P k M E : ℕ} {cs : List Cut} {t : List ℕ} {A : Ag} (u : F.UnF r P k M 0 E cs t A = true) (tb : TbR F No Ok r P k) (cu : CsR F No Ok r cs) :
    DvR F No Ok r (.st A) := .un (FamD.UnF_eq ▸ u) tb cu
end Lines.Gen
#print axioms Lines.Gen.FamD.UnF_eq
