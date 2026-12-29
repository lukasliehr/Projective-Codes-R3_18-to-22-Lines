import Lines.ExitKF
import Lines.GenForbidF
import Lines.GenLen

/-! # The images of all labels of a small map by one product

`mul_bit`: the product with a sparse number whose shifted copies do not meet; `fold_bit`: rows that do not meet are put together by a remainder; `ims_bit`, `ims_deg`: every label of the small map has become
the label of its vertex, with the same parity, and the degrees have stayed. -/

noncomputable section
namespace Lines.Gen.Fx
open Tammes.FaceK

/-- the product with a sparse number: the shifted copies do not meet -/
theorem mul_bit {A : ℕ} : ∀ (n : ℕ) {S : ℕ}, S < 2 ^ n →
    (∀ i s t, S.testBit s = true → S.testBit t = true → s ≤ i → t ≤ i → A.testBit (i - s) = true → A.testBit (i - t) = true → s = t) →
    ∀ i, (A * S).testBit i = true ↔ ∃ s, S.testBit s = true ∧ s ≤ i ∧ A.testBit (i - s) = true := by
  intro n
  induction n with
  | zero => intro S h _ i; have : S = 0 := by simpa using h
            subst this; simp
  | succ n ih =>
    intro S h d i
    have h2 : S / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact h)
    by_cases t : S.testBit n = true
    · have q : S / 2 ^ n = 1 := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at t; generalize S / 2 ^ n = q at t h2 ⊢; omega
      have e : S = S % 2 ^ n + 2 ^ n := by have := Nat.div_add_mod S (2 ^ n); rw [q] at this; omega
      have b (s : ℕ) : (S % 2 ^ n).testBit s = true ↔ s < n ∧ S.testBit s = true := by rw [Nat.testBit_mod_two_pow]; simp
      have ih' := ih (S := S % 2 ^ n) (Nat.mod_lt _ (Nat.two_pow_pos n)) (fun i s t hs ht => d i s t ((b s).mp hs).2 ((b t).mp ht).2)
      have dj : A * (S % 2 ^ n) &&& A <<< n = 0 := by
        refine Nat.eq_of_testBit_eq fun i => ?_
        rw [Nat.zero_testBit, Nat.testBit_and, ← Bool.not_eq_true, Bool.and_eq_true, ih', Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨⟨s, s1, s2, s3⟩, t1, t2⟩
        have := d i s n ((b s).mp s1).2 t s2 t1 s3 t2
        have := ((b s).mp s1).1
        omega
      have e2 : A * S = A * (S % 2 ^ n) ||| A <<< n := by
        rw [or_add_of _ _ dj, Nat.shiftLeft_eq, ← Nat.mul_add, ← e]
      rw [e2, Nat.testBit_or, Bool.or_eq_true, ih', Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨s, s1, s2⟩ | ⟨t1, t2⟩)
        · exact ⟨s, ((b s).mp s1).2, s2⟩
        · exact ⟨n, t, t1, t2⟩
      · rintro ⟨s, s1, s2, s3⟩
        by_cases sn : s < n
        · exact Or.inl ⟨s, (b s).mpr ⟨sn, s1⟩, s2, s3⟩
        · have : s = n := by
            by_contra ne
            have : S < 2 ^ s := lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega))
            rw [Nat.testBit_lt_two_pow this] at s1; exact absurd s1 (by simp)
          subst this; exact Or.inr ⟨s2, s3⟩
    · have q : S / 2 ^ n = 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at t; generalize S / 2 ^ n = q at t h2 ⊢; omega
      exact ih ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos n)).mp q) d i

/-- rows of `R` bits that do not meet are put together by the remainder with `2 ^ R - 1` -/
theorem fold_bit {R : ℕ} (hR : 0 < R) : ∀ (n : ℕ) {X : ℕ}, X < 2 ^ (R * n) →
    (∀ r < R, ∀ u < n, ∀ t < n, X.testBit (R * u + r) = true → X.testBit (R * t + r) = true → u = t) → (∀ u < n, X.testBit (R * u + (R - 1)) = false) →
    ∀ r, (X % (2 ^ R - 1)).testBit r = true ↔ r < R ∧ ∃ u < n, X.testBit (R * u + r) = true := by
  intro n
  induction n with
  | zero => intro X h _ _ r; have : X = 0 := by simpa using h
            subst this; simp
  | succ n ih =>
    intro X h d t r
    have pR : 2 ^ R = 2 * 2 ^ (R - 1) := by rw [← pow_succ']; congr 1; omega
    have p0 := Nat.two_pow_pos (R - 1)
    have hb (u i : ℕ) : (X >>> R).testBit (R * u + i) = X.testBit (R * (u + 1) + i) := by rw [Nat.testBit_shiftRight]; congr 1; ring
    have hi : X >>> R < 2 ^ (R * n) := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; convert h using 2; ring)
    have ih' := ih hi (fun r hr u hu t ht a b => by have := d r hr (u + 1) (by omega) (t + 1) (by omega) (by rw [← hb]; exact a) (by rw [← hb]; exact b); omega)
      (fun u hu => by rw [hb]; exact t (u + 1) (by omega))
    have lb (i : ℕ) : (X % 2 ^ R).testBit i = true ↔ i < R ∧ X.testBit i = true := by rw [Nat.testBit_mod_two_pow]; simp
    have dj : X % 2 ^ R &&& X >>> R % (2 ^ R - 1) = 0 := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.zero_testBit, Nat.testBit_and, ← Bool.not_eq_true, Bool.and_eq_true, ih', lb]
      rintro ⟨⟨iR, a⟩, -, u, hu, b⟩
      rw [hb] at b
      have := d i iR 0 (by omega) (u + 1) (by omega) (by simpa using a) b
      omega
    have e1 : X % (2 ^ R - 1) = (X % 2 ^ R + X >>> R % (2 ^ R - 1)) % (2 ^ R - 1) := by
      have : X = X % 2 ^ R + X >>> R + (2 ^ R - 1) * (X >>> R) := by
        have := Nat.mod_add_div X (2 ^ R)
        rw [Nat.shiftRight_eq_div_pow]
        have q : 2 ^ R * (X / 2 ^ R) = X / 2 ^ R + (2 ^ R - 1) * (X / 2 ^ R) := by
          rw [Nat.sub_mul, Nat.one_mul]
          have : X / 2 ^ R ≤ 2 ^ R * (X / 2 ^ R) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos R)
          omega
        omega
      conv_lhs => rw [this]
      rw [Nat.add_mul_mod_self_left, Nat.add_mod_mod]
    have lt : X % 2 ^ R ||| X >>> R % (2 ^ R - 1) < 2 ^ (R - 1) := by
      refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
      rw [Nat.testBit_or, ← Bool.not_eq_true, Bool.or_eq_true, lb, ih']
      rintro (⟨a, b⟩ | ⟨a, u, hu, b⟩)
      · have : i = R - 1 := by omega
        subst this
        have := t 0 (by omega)
        rw [Nat.mul_zero, Nat.zero_add, b] at this; exact absurd this (by simp)
      · have : i = R - 1 := by omega
        subst this
        rw [hb, t (u + 1) (by omega)] at b; exact absurd b (by simp)
    rw [e1, ← or_add_of _ _ dj, Nat.mod_eq_of_lt (by omega), Nat.testBit_or, Bool.or_eq_true, lb, ih']
    constructor
    · rintro (⟨a, b⟩ | ⟨a, u, hu, b⟩)
      · exact ⟨a, 0, by omega, by simpa using b⟩
      · exact ⟨a, u + 1, by omega, by rw [← hb]; exact b⟩
    · rintro ⟨a, u, hu, b⟩
      rcases u with _ | u
      · exact Or.inl ⟨a, by simpa using b⟩
      · exact Or.inr ⟨a, u, by omega, by rw [hb]; exact b⟩

/-- a number given by the list of its bits -/
def ors (l : List ℕ) : ℕ := l.foldr (fun s x => 1 <<< s ||| x) 0
theorem ors_bit {l : List ℕ} {i : ℕ} : (ors l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [ors]
  | cons s l ih =>
    rw [show ors (s :: l) = 1 <<< s ||| ors l from rfl, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [eq_comm]

theorem geo_bit {c d n s : ℕ} (e : c = ors ((List.range n).map (d * ·))) : c.testBit s = true ↔ ∃ k < n, s = d * k := by
  rw [e, ors_bit]; simp [eq_comm]
theorem fld_bit {c d n s : ℕ} {p : ℕ → ℕ → Bool} (e : c = ors ((List.range n).flatMap fun u => ((List.range 6).filter (p u)).map (d * u + ·))) :
    c.testBit s = true ↔ ∃ u < n, ∃ b < 6, s = d * u + b ∧ p u b = true := by
  rw [e, ors_bit]
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨u, hu, b, ⟨hb, h⟩, rfl⟩; exact ⟨u, hu, b, hb, rfl, h⟩
  · rintro ⟨u, hu, b, hb, rfl, h⟩; exact ⟨u, hu, b, ⟨hb, h⟩, rfl⟩

theorem b762 {s : ℕ} : g762.testBit s = true ↔ ∃ k < 24, s = 762 * k := geo_bit (by decide +kernel)
theorem b768 {s : ℕ} : g768.testBit s = true ↔ ∃ k < 24, s = 768 * k := geo_bit (by decide +kernel)
theorem bgl {s : ℕ} : gl.testBit s = true ↔ ∃ k < 128, s = 6 * k := geo_bit (by decide +kernel)
theorem b10 {s : ℕ} : g10.testBit s = true ↔ ∃ k < 77, s = 10 * k := geo_bit (by decide +kernel)
theorem b150 {s : ℕ} : g150.testBit s = true ↔ ∃ k < 25, s = 150 * k := geo_bit (by decide +kernel)
theorem b144 {s : ℕ} : g144.testBit s = true ↔ ∃ k < 25, s = 144 * k := geo_bit (by decide +kernel)
theorem b6 {s : ℕ} : g6.testBit s = true ↔ ∃ k < 25, s = 6 * k := geo_bit (by decide +kernel)
theorem bm1 {s : ℕ} : m1.testBit s = true ↔ ∃ u < 24, ∃ b < 6, s = 768 * u + b := by
  rw [fld_bit (d := 768) (n := 24) (p := fun _ _ => true) (by decide +kernel)]; simp
theorem bm150 {s : ℕ} : m150.testBit s = true ↔ ∃ u < 25, ∃ b < 6, s = 150 * u + b := by
  rw [fld_bit (d := 150) (n := 25) (p := fun _ _ => true) (by decide +kernel)]; simp
theorem bcv {s : ℕ} : cv.testBit s = true ↔ ∃ u < 24, ∃ b < 6, s = 768 * u + b ∧ (2 * u).testBit b = true := fld_bit (by decide +kernel)
theorem be62 {s : ℕ} : e62.testBit s = true ↔ ∃ u < 24, ∃ b < 6, s = 6 * u + b ∧ decide (b ≠ 0) = true := fld_bit (p := fun _ b => decide (b ≠ 0)) (by decide +kernel)
theorem boff {s : ℕ} : off.testBit s = true ↔ ∃ i < 25, ∃ j < 25, s = 150 * i + 6 * j ∧ i < j := by
  rw [show off = ors ((List.range 25).flatMap fun i => ((List.range 25).filter (fun j => decide (i < j))).map (150 * i + 6 * ·)) by decide +kernel, ors_bit]
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, b, ⟨hb, h⟩, rfl⟩; exact ⟨u, hu, b, hb, rfl, h⟩
  · rintro ⟨u, hu, b, hb, rfl, h⟩; exact ⟨u, hu, b, ⟨hb, h⟩, rfl⟩
theorem nz_bit {D i : ℕ} : (nz1 D).testBit i = true ↔ ∃ b < 6, D.testBit (i + b) = true := by
  have e : nz1 D = (D ||| D >>> 1) ||| (D ||| D >>> 1) >>> 2 ||| (D ||| D >>> 1) >>> 4 := rfl
  rw [e]
  simp only [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
  constructor
  · rintro (((h | h) | (h | h)) | (h | h))
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, by rw [add_comm]; exact h⟩
    · exact ⟨2, by omega, by rw [add_comm]; exact h⟩
    · exact ⟨3, by omega, by rw [show i + 3 = 1 + (2 + i) by omega]; exact h⟩
    · exact ⟨4, by omega, by rw [add_comm]; exact h⟩
    · exact ⟨5, by omega, by rw [show i + 5 = 1 + (4 + i) by omega]; exact h⟩
  · rintro ⟨b, hb, h⟩
    interval_cases b
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr (by rw [add_comm]; exact h)))
    · exact Or.inl (Or.inr (Or.inl (by rw [add_comm]; exact h)))
    · exact Or.inl (Or.inr (Or.inr (by rw [show 1 + (2 + i) = i + 3 by omega]; exact h)))
    · exact Or.inr (Or.inl (by rw [add_comm]; exact h))
    · exact Or.inr (Or.inr (by rw [show 1 + (4 + i) = i + 5 by omega]; exact h))

/-! ### the images -/
section
open Tammes.FaceK
set_option exponentiation.threshold 800
variable {P j L f D v s t b i u x y : ℕ}

/-- the places where a label of the small map begins -/
def St (f D s : ℕ) : Prop := (∃ k < 3 * f, s = 6 * k) ∨ ∃ i < D, s = 18 * f + 10 * i
theorem St.gap (a : St f D s) (c : St f D t) (h : s < t) : s + 6 ≤ t := by
  rcases a with ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases c with ⟨l, hl, rfl⟩ | ⟨m, hm, rfl⟩ <;> omega
theorem St.top (a : St f D s) : s + 6 ≤ 18 * f + 10 * D := by rcases a with ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega
theorem St.uniq (a : St f D s) (c : St f D t) (hx : x < 6) (hy : y < 6) (h : s + x = t + y) : s = t ∧ x = y := by
  rcases lt_trichotomy s t with q | q | q
  · have := a.gap c q; omega
  · omega
  · have := c.gap a q; omega

theorem lt_of_bits {X n : ℕ} (h : ∀ i, X.testBit i = true → i < n) : X < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    by_contra q
    have := h i (by simpa using q); omega
theorem t62 : (62 : ℕ).testBit s = true ↔ s < 6 ∧ s ≠ 0 := by
  by_cases h : s < 6
  · interval_cases s <;> simp [Nat.testBit]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 62 < 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp [h]
theorem t63 : (63 : ℕ).testBit s = true ↔ s < 6 := by
  rw [show (63 : ℕ) = 2 ^ 6 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp

/-- the faces and degrees of the small map -/
def W0 (P j : ℕ) : ℕ := cw P j >>> 24
def lab (P j s : ℕ) : ℕ := (W0 P j >>> s) % 64
theorem lab_lt : lab P j s < 64 := Nat.mod_lt _ (by norm_num)
theorem lab_bit (hb : b < 6) : (lab P j s).testBit b = (W0 P j).testBit (s + b) := by
  rw [lab, show (64 : ℕ) = 2 ^ 6 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; simp [hb]
/-- the number of bits is small enough -/
def Sm (P j : ℕ) : Prop := 18 * nf P j + 10 * nd P j < 768
local notation "Sj" => St (nf P j) (nd P j)

theorem lm_bit (hB : Sm P j) : (lm P j).testBit s = true ↔ Sj s := by
  show (gl % (1 <<< (18 * nf P j)) ||| (g10 % (1 <<< (10 * nd P j))) <<< (18 * nf P j)).testBit s = true ↔ _
  unfold Sm at hB
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  simp only [Bool.and_eq_true, decide_eq_true_eq, bgl, b10]
  constructor
  · rintro (⟨a, k, hk, rfl⟩ | ⟨a, c, k, hk, e⟩)
    · exact Or.inl ⟨k, by omega, rfl⟩
    · exact Or.inr ⟨k, by omega, by omega⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨by omega, k, by omega, rfl⟩
    · exact Or.inr ⟨by omega, by omega, i, by omega, by omega⟩
theorem pw_bit : (pw P j).testBit i = true ↔ i < 18 * nf P j + 10 * nd P j ∧ (W0 P j).testBit i = true := by
  show (cw P j >>> 24 % (1 <<< (18 * nf P j + 10 * nd P j))).testBit i = true ↔ _
  rw [Nat.one_shiftLeft, Nat.testBit_mod_two_pow]; simp [W0]
theorem xe_bit (hB : Sm P j) : (xe P j).testBit i = true ↔ (W0 P j).testBit i = true ∧ ∃ s, Sj s ∧ ∃ b < 6, b ≠ 0 ∧ i = s + b := by
  show (pw P j &&& lm P j * 62).testBit i = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, pw_bit, mul_bit 6 (by norm_num)]
  · constructor
    · rintro ⟨⟨a, w⟩, b, b1, b2, b3⟩
      rw [t62] at b1; rw [lm_bit hB] at b3
      exact ⟨w, i - b, b3, b, b1.1, b1.2, by omega⟩
    · rintro ⟨w, s, hs, b, b1, b2, rfl⟩
      have := hs.top
      exact ⟨⟨by omega, w⟩, b, t62.mpr ⟨b1, b2⟩, by omega, by rw [Nat.add_sub_cancel, lm_bit hB]; exact hs⟩
  · intro i s t hs ht si ti a c
    rw [t62] at hs ht; rw [lm_bit hB] at a c
    exact (a.uniq c hs.1 ht.1 (by omega)).2
theorem xe_lt (hB : Sm P j) (h : (xe P j).testBit i = true) : i < 768 := by
  obtain ⟨-, s, hs, b, hb, -, rfl⟩ := (xe_bit hB).mp h
  have := hs.top; unfold Sm at hB; omega
theorem g768_lt : g768 < 2 ^ 18432 := by decide +kernel
theorem xt_bit (hB : Sm P j) (hu : u < 24) (hi : i < 768) : (xe P j * g768).testBit (768 * u + i) = (xe P j).testBit i := by
  rw [Bool.eq_iff_iff, mul_bit 18432 g768_lt]
  · constructor
    · rintro ⟨s, s1, s2, s3⟩
      obtain ⟨k, hk, rfl⟩ := b768.mp s1
      have := xe_lt hB s3
      rw [show 768 * u + i - 768 * k = i by omega] at s3; exact s3
    · intro h; exact ⟨768 * u, b768.mpr ⟨u, hu, rfl⟩, by omega, by rw [Nat.add_sub_cancel_left]; exact h⟩
  · intro i s t hs ht si ti a c
    obtain ⟨k, hk, rfl⟩ := b768.mp hs
    obtain ⟨l, hl, rfl⟩ := b768.mp ht
    have := xe_lt hB a; have := xe_lt hB c
    omega
theorem lm_lt (hB : Sm P j) : lm P j < 2 ^ 768 := lt_of_bits fun i hi => by
  have := ((lm_bit hB).mp hi).top; unfold Sm at hB; omega
theorem ci_bit (hB : Sm P j) (hu : u < 24) (hs : Sj s) (hb : b < 6) : (cv * lm P j).testBit (768 * u + s + b) = (2 * u).testBit b := by
  have tp := hs.top
  have hB' := hB
  unfold Sm at hB'
  rw [Bool.eq_iff_iff, mul_bit 768 (lm_lt hB)]
  · constructor
    · rintro ⟨t, t1, t2, t3⟩
      obtain ⟨w, hw, c, hc, e, h⟩ := bcv.mp t3
      rw [lm_bit hB] at t1
      have tq := t1.top
      have : w = u := by omega
      subst this
      have := (hs.uniq t1 hb hc (by omega)).2
      rw [this]; exact h
    · intro h
      exact ⟨s, (lm_bit hB).mpr hs, by omega, bcv.mpr ⟨u, hu, b, hb, by omega, h⟩⟩
  · intro i s t hs ht si ti a c
    rw [lm_bit hB] at hs ht
    obtain ⟨w, hw, c1, hc, e, -⟩ := bcv.mp a
    obtain ⟨w', hw', c2, hc', e', -⟩ := bcv.mp c
    have := hs.top; have := ht.top
    exact (hs.uniq ht hc hc' (by omega)).1
theorem dd_bit (hB : Sm P j) (hu : u < 24) (hs : Sj s) (hb : b < 6) :
    (dd P j).testBit (768 * u + s + b) = ((decide (b ≠ 0) && (W0 P j).testBit (s + b)) ^^ (2 * u).testBit b) := by
  show (xe P j * g768 ^^^ cv * lm P j).testBit _ = _
  have tp := hs.top
  have hB' := hB
  unfold Sm at hB'
  rw [Nat.testBit_xor, ci_bit hB hu hs hb, Nat.add_assoc, xt_bit hB hu (by omega)]
  congr 1
  rw [Bool.eq_iff_iff, xe_bit hB, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w, t, ht, c, hc, c0, e⟩
    exact ⟨(hs.uniq ht hb hc e).2 ▸ c0, w⟩
  · rintro ⟨c0, w⟩; exact ⟨w, s, hs, b, hb, c0, rfl⟩
theorem lv_bit (hB : Sm P j) : (lv P j).testBit i = true ↔ ∃ u < 24, ∃ s, Sj s ∧ i = 768 * u + s := by
  show (lm P j * g768).testBit i = true ↔ _
  have l (i : ℕ) (h : (lm P j).testBit i = true) : i < 768 := by have := ((lm_bit hB).mp h).top; unfold Sm at hB; omega
  rw [mul_bit 18432 g768_lt]
  · constructor
    · rintro ⟨s, s1, s2, s3⟩
      obtain ⟨k, hk, rfl⟩ := b768.mp s1
      exact ⟨k, hk, i - 768 * k, (lm_bit hB).mp s3, by omega⟩
    · rintro ⟨u, hu, s, hs, rfl⟩
      exact ⟨768 * u, b768.mpr ⟨u, hu, rfl⟩, by omega, by rw [Nat.add_sub_cancel_left]; exact (lm_bit hB).mpr hs⟩
  · intro i s t hs ht si ti a c
    obtain ⟨k, hk, rfl⟩ := b768.mp hs
    obtain ⟨m, hm, rfl⟩ := b768.mp ht
    have := l _ a; have := l _ c
    omega
theorem half : ∀ x < 64, ∀ u < 24, (∀ b < 6, ((decide (b ≠ 0) && x.testBit b) ^^ (2 * u).testBit b) = false) ↔ x / 2 = u := by decide +kernel
theorem hit_bit (hB : Sm P j) : (hit P j).testBit i = true ↔ ∃ u < 24, ∃ s, Sj s ∧ i = 768 * u + s ∧ lab P j s / 2 = u := by
  show ((nz1 (dd P j) &&& lv P j) ^^^ lv P j).testBit i = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and]
  have e : ∀ a l : Bool, ((a && l) ^^ l) = true ↔ l = true ∧ ¬ a = true := by decide
  rw [e, lv_bit hB, nz_bit]
  have key {u s : ℕ} (hu : u < 24) (hs : Sj s) : (¬ ∃ b < 6, (dd P j).testBit (768 * u + s + b) = true) ↔ lab P j s / 2 = u := by
    rw [← half _ lab_lt u hu]
    push Not
    refine forall₂_congr fun b hb => ?_
    rw [dd_bit hB hu hs hb, lab_bit hb, ← Bool.not_eq_true]
  constructor
  · rintro ⟨⟨u, hu, s, hs, rfl⟩, h⟩; exact ⟨u, hu, s, hs, rfl, (key hu hs).mp h⟩
  · rintro ⟨u, hu, s, hs, rfl, h⟩; exact ⟨⟨u, hu, s, hs, rfl⟩, (key hu hs).mpr h⟩
theorem qq_bit (hB : Sm P j) : (qq P j).testBit i = true ↔ ∃ s, Sj s ∧ ∃ b < 6, lab P j s / 2 < 24 ∧ i = 768 * (lab P j s / 2) + s + b := by
  show (hit P j * 63).testBit i = true ↔ _
  rw [mul_bit 6 (by norm_num)]
  · constructor
    · rintro ⟨b, b1, b2, b3⟩
      obtain ⟨u, hu, s, hs, e, h⟩ := (hit_bit hB).mp b3
      exact ⟨s, hs, b, t63.mp b1, by omega, by omega⟩
    · rintro ⟨s, hs, b, hb, h, rfl⟩
      exact ⟨b, t63.mpr hb, by omega, by rw [Nat.add_sub_cancel]; exact (hit_bit hB).mpr ⟨_, h, s, hs, rfl, rfl⟩⟩
  · intro i s t hs ht si ti a c
    rw [t63] at hs ht
    obtain ⟨u, hu, s1, h1, e1, -⟩ := (hit_bit hB).mp a
    obtain ⟨w, hw, s2, h2, e2, -⟩ := (hit_bit hB).mp c
    have := h1.top; have := h2.top; unfold Sm at hB
    exact (h1.uniq h2 hs ht (by omega)).2
theorem g762_lt : g762 < 2 ^ 18432 := by decide +kernel
theorem a1_bit (hL : L < 2 ^ 144) : (L * g762 &&& m1).testBit i = true ↔ ∃ u < 24, ∃ b < 6, i = 768 * u + b ∧ L.testBit (6 * u + b) = true := by
  have l (i : ℕ) (h : L.testBit i = true) : i < 144 := by
    by_contra q
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hL (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h; exact absurd h (by simp)
  rw [Nat.testBit_and, Bool.and_eq_true, bm1, mul_bit 18432 g762_lt]
  · constructor
    · rintro ⟨⟨s, s1, s2, s3⟩, u, hu, b, hb, rfl⟩
      obtain ⟨k, hk, rfl⟩ := b762.mp s1
      have := l _ s3
      exact ⟨u, hu, b, hb, rfl, by rw [show 768 * u + b - 762 * k = 6 * u + b by omega] at s3; exact s3⟩
    · rintro ⟨u, hu, b, hb, rfl, h⟩
      exact ⟨⟨762 * u, b762.mpr ⟨u, hu, rfl⟩, by omega, by rw [show 768 * u + b - 762 * u = 6 * u + b by omega]; exact h⟩, u, hu, b, hb, rfl⟩
  · intro i s t hs ht si ti a c
    obtain ⟨k, hk, rfl⟩ := b762.mp hs
    obtain ⟨m, hm, rfl⟩ := b762.mp ht
    have := l _ a; have := l _ c
    omega
/-- the images at the places of the labels, in the row of the vertex -/
theorem x_bit (hB : Sm P j) (hL : L < 2 ^ 144) : ((L * g762 &&& m1) * lm P j &&& qq P j).testBit i = true ↔
    ∃ s, Sj s ∧ ∃ b < 6, lab P j s / 2 < 24 ∧ i = 768 * (lab P j s / 2) + s + b ∧ L.testBit (6 * (lab P j s / 2) + b) = true := by
  rw [Nat.testBit_and, Bool.and_eq_true, qq_bit hB, mul_bit 768 (lm_lt hB)]
  · constructor
    · rintro ⟨⟨t, t1, t2, t3⟩, s, hs, b, hb, h, rfl⟩
      obtain ⟨u, hu, c, hc, e, w⟩ := (a1_bit hL).mp t3
      rw [lm_bit hB] at t1
      have := hs.top; have := t1.top
      have hB' := hB
      unfold Sm at hB'
      obtain ⟨-, bc⟩ := hs.uniq t1 hb hc (by omega)
      have : u = lab P j s / 2 := by omega
      exact ⟨s, hs, b, hb, h, rfl, by rw [bc, ← this]; exact w⟩
    · rintro ⟨s, hs, b, hb, h, rfl, w⟩
      exact ⟨⟨s, (lm_bit hB).mpr hs, by omega, (a1_bit hL).mpr ⟨_, h, b, hb, by omega, w⟩⟩, s, hs, b, hb, h, rfl⟩
  · intro i s t hs ht si ti a c
    rw [lm_bit hB] at hs ht
    obtain ⟨u, hu, c1, h1, e1, -⟩ := (a1_bit hL).mp a
    obtain ⟨w, hw, c2, h2, e2, -⟩ := (a1_bit hL).mp c
    have := hs.top; have := ht.top; unfold Sm at hB
    exact (hs.uniq ht h1 h2 (by omega)).1
theorem m768 : M768 = 2 ^ 768 - 1 := by show Nat.sub (1 <<< 768) 1 = _; rw [Nat.one_shiftLeft]; rfl
theorem y_bit (hB : Sm P j) (hL : L < 2 ^ 144) : (((L * g762 &&& m1) * lm P j &&& qq P j) % M768).testBit i = true ↔
    ∃ s, Sj s ∧ ∃ b < 6, lab P j s / 2 < 24 ∧ i = s + b ∧ L.testBit (6 * (lab P j s / 2) + b) = true := by
  have hB' := hB
  unfold Sm at hB'
  rw [m768, fold_bit (R := 768) (n := 24) (by norm_num)]
  · constructor
    · rintro ⟨hi, u, hu, h⟩
      obtain ⟨s, hs, b, hb, l, e, w⟩ := (x_bit hB hL).mp h
      have := hs.top
      exact ⟨s, hs, b, hb, l, by omega, w⟩
    · rintro ⟨s, hs, b, hb, l, rfl, w⟩
      have := hs.top
      exact ⟨by omega, _, l, (x_bit hB hL).mpr ⟨s, hs, b, hb, l, by omega, w⟩⟩
  · refine lt_of_bits fun i h => ?_
    obtain ⟨s, hs, b, hb, l, e, w⟩ := (x_bit hB hL).mp h
    have := hs.top; omega
  · intro r hr u hu t ht a c
    obtain ⟨s, hs, b, hb, l, e, -⟩ := (x_bit hB hL).mp a
    obtain ⟨s', hs', b', hb', l', e', -⟩ := (x_bit hB hL).mp c
    have := hs.top; have := hs'.top
    obtain ⟨rfl, -⟩ := hs.uniq hs' hb hb' (by omega)
    omega
  · intro u hu
    rw [← Bool.not_eq_true, x_bit hB hL]
    rintro ⟨s, hs, b, hb, l, e, -⟩
    have := hs.top; omega
/-- **the images**: the label `x` at the place `s` has become the label of its vertex in `L`, with the same parity as `x` -/
theorem ims_bit (hB : Sm P j) (hL : L < 2 ^ 144) (hs : Sj s) (hb : b < 6) (h : lab P j s / 2 < 24) :
    (ims P j L).testBit (s + b) = (L.testBit (6 * (lab P j s / 2) + b) ^^ decide (b = 0 ∧ lab P j s % 2 = 1)) := by
  show ((((L * g762 &&& m1) * lm P j &&& qq P j) % M768) ^^^ (pw P j ^^^ xe P j)).testBit _ = _
  rw [Nat.testBit_xor, Nat.testBit_xor]
  have tp := hs.top
  congr 1
  · rw [Bool.eq_iff_iff, y_bit hB hL]
    constructor
    · rintro ⟨t, ht, c, hc, l, e, w⟩
      obtain ⟨rfl, rfl⟩ := hs.uniq ht hb hc e
      exact w
    · intro w; exact ⟨s, hs, b, hb, h, rfl, w⟩
  · have e1 : (pw P j).testBit (s + b) = (W0 P j).testBit (s + b) := by rw [Bool.eq_iff_iff, pw_bit]; exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
    have e2 : (xe P j).testBit (s + b) = ((W0 P j).testBit (s + b) && decide (b ≠ 0)) := by
      rw [Bool.eq_iff_iff, xe_bit hB, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨w, t, ht, c, hc, c0, e⟩; exact ⟨w, (hs.uniq ht hb hc e).2 ▸ c0⟩
      · rintro ⟨w, c0⟩; exact ⟨w, s, hs, b, hb, c0, rfl⟩
    rw [e1, e2]
    by_cases b0 : b = 0
    · subst b0
      have : (W0 P j).testBit (s + 0) = decide (lab P j s % 2 = 1) := by rw [← lab_bit (by norm_num), Nat.testBit_zero]
      rw [this]; simp
    · simp [b0]
/-- the degrees stay -/
theorem ims_deg (hB : Sm P j) (hL : L < 2 ^ 144) (hi : i < nd P j) (hb : b < 4) : (ims P j L).testBit (18 * nf P j + 10 * i + 6 + b) = (W0 P j).testBit (18 * nf P j + 10 * i + 6 + b) := by
  show ((((L * g762 &&& m1) * lm P j &&& qq P j) % M768) ^^^ (pw P j ^^^ xe P j)).testBit _ = _
  have no (s c : ℕ) (hs : Sj s) (hc : c < 6) : 18 * nf P j + 10 * i + 6 + b ≠ s + c := by
    intro e
    have hi' : Sj (18 * nf P j + 10 * i) := Or.inr ⟨i, hi, rfl⟩
    rcases lt_trichotomy (18 * nf P j + 10 * i) s with q | q | q
    · rcases hs with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩ <;> omega
    · omega
    · have := hs.gap hi' q; omega
  rw [Nat.testBit_xor, Nat.testBit_xor]
  have y0 : ((((L * g762 &&& m1) * lm P j &&& qq P j) % M768)).testBit (18 * nf P j + 10 * i + 6 + b) = false := by
    rw [← Bool.not_eq_true, y_bit hB hL]; rintro ⟨s, hs, c, hc, -, e, -⟩; exact no s c hs hc e
  have x0 : (xe P j).testBit (18 * nf P j + 10 * i + 6 + b) = false := by
    rw [← Bool.not_eq_true, xe_bit hB]; rintro ⟨-, s, hs, c, hc, -, e⟩; exact no s c hs hc e
  have e1 : (pw P j).testBit (18 * nf P j + 10 * i + 6 + b) = (W0 P j).testBit (18 * nf P j + 10 * i + 6 + b) := by
    rw [Bool.eq_iff_iff, pw_bit]; exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
  rw [y0, x0, e1]; simp
end
end Lines.Gen.Fx
end
