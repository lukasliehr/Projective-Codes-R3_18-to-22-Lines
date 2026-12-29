import Lines.Hole18

/-! # The kernel function `hole` loses no candidate

`hole_ok`: the function `hole` of Lines/Hole18K.lean ends in `f` or goes on with a set that still has the third vertex. `Conn.mono`, `Conn.new`, `Conn.lab`, `connB_ok`: the hypothesis `Conn` on the states. -/

set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {D n K H Z G s : ℕ} {cost : Fin N → ℕ} {φ : ℕ → Fin N} {x y u : ℕ}

namespace Ho
theorem and2i {a b : Bool} : Tammes.FaceK.and2 a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [Tammes.FaceK.and2]

/-! ## The functions at one vertex -/

theorem fst_zero : fst H y 0 u = u := rfl
theorem fst_succ (m : ℕ) (hu : u < 64) (hy : y < 64) : fst H y (m + 1) u = if tf H y u = 0 then u else fst H y m (tf H y u) := by
  have e : (H >>> (512 * u + 8 * y)) &&& 255 = tf H y u := by
    rw [tf_eq hy hu, th, fld, show 8 * (64 * u + y) = 512 * u + 8 * y by ring]; rfl
  have : fst H y (m + 1) u = (Bool.rec (motive := fun _ => ℕ) (fst H y m ((H >>> (512 * u + 8 * y)) &&& 255)) u (Nat.beq ((H >>> (512 * u + 8 * y)) &&& 255) 0)) := rfl
  rw [this, sel_eq, e]
  by_cases h : tf H y u = 0
  · rw [if_pos (beq_iff.mpr h), if_pos h]
  · rw [if_neg (fun k => h (beq_iff.mp k)), if_neg h]

section
variable (R : Real T τ D cost n K H Z G s φ)
include R

theorem fst_bk (hy : y < 64) : ∀ m u, u < 64 → Bk H y u (fst H y m u)
  | 0, u, _ => Bk.nil u
  | m + 1, u, hu => by
    rw [fst_succ m hu hy]
    split_ifs with h
    · exact Bk.nil u
    · exact Bk.cons h (fst_bk hy m _ (R.part.dom _ _ h).2.2.1)

theorem row_bit (hx : x < 64) (hy : y < 64) : (row (opn K) y).testBit x = true ↔ tf H x y ≠ 0 ∧ tf H y x = 0 := by
  have m : Nat.testBit 18446744073709551615 x = true := by
    rw [show (18446744073709551615 : ℕ) = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simpa using hx
  have e1 := R.cv2_iff hx hy
  have e2 := R.cv_iff hy hx
  unfold row opn
  rw [land_eq, shr_eq, nmul, Nat.testBit_and, m, Bool.and_true, Nat.testBit_shiftRight, sub_bit, shr_eq, Nat.testBit_shiftRight, ← Nat.add_assoc, Bool.and_eq_true, e1,
    Bool.not_eq_true', ← Bool.not_eq_true, e2, not_not]

theorem stp_ok (hu : u < 64) (hy : y < 64) (hx : x < 64) (i1 : tf H y u ≠ 0) (i0 : tf H u y = 0) (h : stp (opn K) H u y x = true) : St H u y x := by
  unfold stp at h
  simp only [sel_eq, shl_eq, lor_eq] at h
  have key : (row (opn K) y).testBit x = true ∧ ∀ z, (row (opn K) y).testBit z = true → z = x ∨ Bk H y u z := by
    split_ifs at h with h1
    · rw [beq_iff.mp h1]
      refine ⟨by rw [bit_one]; simp, fun z hz => ?_⟩
      rw [bit_one, decide_eq_true_eq] at hz; exact Or.inl hz
    · rw [beq_iff.mp h]
      refine ⟨by rw [Nat.testBit_or, bit_one]; simp, fun z hz => ?_⟩
      rw [Nat.testBit_or, Bool.or_eq_true, bit_one, bit_one, decide_eq_true_eq, decide_eq_true_eq] at hz
      exact hz.imp id fun e => by rw [e]; exact fst_bk R hy 12 u hu
  have a := (row_bit R hx hy).mp key.1
  exact ⟨i1, i0, a.1, a.2, fun z h1 h2 => key.2 z ((row_bit R (R.part.dom _ _ h1).1.1 hy).mpr ⟨h1, h2⟩)⟩

/-! ## The walk -/

/-- the first `j + 2` labels of the walk; `U` is the set of them -/
structure Ch (H : ℕ) (A : ℕ → ℕ) (j U : ℕ) : Prop where
  inj : ∀ q ≤ j + 1, ∀ q' ≤ j + 1, A q = A q' → q = q'
  step : ∀ q, q + 2 ≤ j + 1 → St H (A q) (A (q + 1)) (A (q + 2))
  i1 : tf H (A (j + 1)) (A j) ≠ 0
  i0 : tf H (A j) (A (j + 1)) = 0
  bits : ∀ z, U.testBit z = true ↔ ∃ q ≤ j + 1, A q = z

theorem Ch.next {A : ℕ → ℕ} {j U : ℕ} (c : Ch H A j U) (st : St H (A j) (A (j + 1)) x) (no : U.testBit x = false) :
    Ch H (Function.update A (j + 2) x) (j + 1) (U ||| 1 <<< x) := by
  have e : ∀ i ≤ j + 1, Function.update A (j + 2) x i = A i := fun i hi => Function.update_of_ne (by omega) _ _
  have e2 : Function.update A (j + 2) x (j + 2) = x := Function.update_self _ _ _
  have nx : ∀ q ≤ j + 1, A q ≠ x := fun q hq h => by
    have := (c.bits x).mpr ⟨q, hq, h⟩
    rw [no] at this; exact absurd this (by simp)
  refine ⟨fun q hq q' hq' h => ?_, fun q hq => ?_, ?_, ?_, fun z => ?_⟩
  · rcases Nat.lt_or_ge q (j + 2) with k | k <;> rcases Nat.lt_or_ge q' (j + 2) with k' | k'
    · rw [e q (by omega), e q' (by omega)] at h; exact c.inj q (by omega) q' (by omega) h
    · rw [e q (by omega), show q' = j + 2 by omega, e2] at h; exact absurd h (nx q (by omega))
    · rw [e q' (by omega), show q = j + 2 by omega, e2] at h; exact absurd h.symm (nx q' (by omega))
    · omega
  · rcases Nat.lt_or_ge (q + 2) (j + 2) with k | k
    · rw [e q (by omega), e (q + 1) (by omega), e (q + 2) (by omega)]; exact c.step q (by omega)
    · obtain rfl : q = j := by omega
      rw [e q (by omega), e (q + 1) (by omega), e2]; exact st
  · rw [e2, e (j + 1) (le_refl _)]; exact st.o1
  · rw [e2, e (j + 1) (le_refl _)]; exact st.o0
  · rw [Nat.testBit_or, Bool.or_eq_true, bit_one, decide_eq_true_eq, c.bits]
    constructor
    · rintro (⟨q, hq, h⟩ | h)
      · exact ⟨q, by omega, by rw [e q hq]; exact h⟩
      · exact ⟨j + 2, le_refl _, by rw [e2, h]⟩
    · rintro ⟨q, hq, h⟩
      rcases Nat.lt_or_ge q (j + 2) with k | k
      · exact Or.inl ⟨q, by omega, by rw [← h, e q (by omega)]⟩
      · rw [show q = j + 2 by omega, e2] at h; exact Or.inr h.symm

theorem Ch.close {A : ℕ → ℕ} {j U : ℕ} (c : Ch H A j U) (s1 : St H (A j) (A (j + 1)) (A 0)) (s2 : St H (A (j + 1)) (A 0) (A 1)) : Rou H A (j + 1) := by
  have j1 : 1 ≤ j := by
    by_contra h
    obtain rfl : j = 0 := by omega
    exact c.i1 s1.o0
  refine ⟨by omega, c.inj, fun q hq => ?_⟩
  rcases Nat.lt_or_ge (q + 1) (j + 1) with k | k
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact c.step q (by omega)
  rcases Nat.lt_or_ge q (j + 1) with k' | k'
  · obtain rfl : q = j := by omega
    rw [Nat.mod_eq_of_lt (by omega), show q + 1 + 1 = q + 1 + 1 from rfl, Nat.mod_self]; exact s1
  · obtain rfl : q = j + 1 := by omega
    rw [Nat.mod_self, show j + 1 + 1 + 1 = (j + 1 + 1) + 1 from rfl, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; exact s2

omit R in
theorem wlk_succ {O a b : ℕ} {f : Ag} {k : ℕ → ℕ → Ag} {m U q : ℕ} : wlk O H a b f k (m + 1) u y U q =
    if q &&& 63 = 0 then (if stp O H u y a = true ∧ stp O H y a b = true then k U (q >>> 6) else f)
    else if U &&& 1 <<< (q &&& 63) = 0 ∧ stp O H u y (q &&& 63) = true then wlk O H a b f k m y (q &&& 63) (U ||| 1 <<< (q &&& 63)) (q >>> 6) else f := by
  have e : wlk O H a b f k (m + 1) u y U q =
    Bool.rec (motive := fun _ => Ag)
      (Bool.rec (motive := fun _ => Ag) f (wlk O H a b f k m y (q &&& 63) (U ||| 1 <<< (q &&& 63)) (q >>> 6))
        (Tammes.FaceK.and2 (Nat.beq (U &&& 1 <<< (q &&& 63)) 0) (stp O H u y (q &&& 63))))
      (Bool.rec (motive := fun _ => Ag) f (k U (q >>> 6)) (Tammes.FaceK.and2 (stp O H u y a) (stp O H y a b))) (Nat.beq (q &&& 63) 0) := rfl
  rw [e]
  simp only [sel_eq, and2i, beq_iff]

theorem wlk_ok {a b : ℕ} {f : Ag} {k : ℕ → ℕ → Ag} : ∀ (m j U q : ℕ) (A : ℕ → ℕ), Ch H A j U → A 0 = a → A 1 = b →
    wlk (opn K) H a b f k m (A j) (A (j + 1)) U q = f ∨ ∃ A' m' U' q', Rou H A' m' ∧ A' 0 = a ∧ A' 1 = b ∧ (∀ z, U'.testBit z = true ↔ ∃ q ≤ m', A' q = z) ∧
      wlk (opn K) H a b f k m (A j) (A (j + 1)) U q = k U' q'
  | 0, j, U, q, A, c, e0, e1 => Or.inl rfl
  | m + 1, j, U, q, A, c, e0, e1 => by
    have ly : A (j + 1) < 64 := (R.part.dom _ _ c.i1).1.1
    have lu : A j < 64 := (R.part.dom _ _ c.i1).2.1.1
    rw [wlk_succ]
    split_ifs with h1 h2 h2
    · obtain ⟨h2, h3⟩ := h2
      have la : a < 64 := by
        rcases Nat.eq_zero_or_pos j with r | r
        · rw [← e0, ← r]; exact lu
        · rw [← e0]; exact (R.part.dom _ _ (c.step 0 (by omega)).i1).2.1.1
      have lb : b < 64 := by
        rcases Nat.eq_zero_or_pos j with r | r
        · rw [← e1, show 1 = j + 1 by omega]; exact ly
        · rw [← e1]; exact (R.part.dom _ _ (c.step 0 (by omega)).i1).1.1
      have s1 := stp_ok R lu ly la c.i1 c.i0 h2
      have s2 := stp_ok R ly la lb s1.o1 s1.o0 h3
      exact Or.inr ⟨A, j + 1, U, _, c.close R (by rw [e0]; exact s1) (by rw [e0, e1]; exact s2), e0, e1, c.bits, rfl⟩
    · exact Or.inl rfl
    · obtain ⟨h2, h3⟩ := h2
      have lx : q &&& 63 < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
      generalize q &&& 63 = x at *
      have st := stp_ok R lu ly lx c.i1 c.i0 h3
      have no : U.testBit x = false := by
        have := congrArg (fun w => w.testBit x) h2
        simpa [Nat.testBit_and, bit_one] using this
      have c' := c.next R st no
      have r := wlk_ok (a := a) (b := b) (f := f) (k := k) m (j + 1) (U ||| 1 <<< x) (q >>> 6) (Function.update A (j + 2) x) c' (by rw [Function.update_of_ne (by omega)]; exact e0) (by rw [Function.update_of_ne (by omega)]; exact e1)
      rw [Function.update_of_ne (show j + 1 ≠ j + 2 by omega), show Function.update A (j + 2) x (j + 1 + 1) = x from Function.update_self _ _ _] at r
      exact r
    · exact Or.inl rfl

/-! ## The labels that stay -/
omit R

theorem MIX_bit2 : ∀ i < 64, ∀ j < 64, MIX.testBit (64 * i + j) = decide ((i + j) % 2 = 1) := by decide +kernel
theorem MIX_bit (p : ℕ) (hp : p < 4096) : MIX.testBit p = decide ((p / 64 + p) % 2 = 1) := by
  have := MIX_bit2 (p / 64) (by omega) (p % 64) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at this
  rw [this]; exact decide_eq_decide.mpr (by omega)
set_option exponentiation.threshold 5000 in
theorem MIX_lt : MIX < 2 ^ 4096 := by decide +kernel
theorem ODD_bit : ∀ p < 64, ODD.testBit p = decide (p % 2 = 1) := by decide +kernel
theorem EVEN_bit : ∀ p < 64, EVEN.testBit p = decide (p % 2 = 0) := by decide +kernel

theorem ex_bit {w : ℕ} (h : w ≠ 0) : ∃ p, w.testBit p = true := by
  by_contra k
  exact h (Nat.eq_of_testBit_eq fun p => by rw [Nat.zero_testBit, ← Bool.not_eq_true]; exact fun e => k ⟨p, e⟩)

include R
theorem mix (h : K &&& MIX ≠ 0) : ∃ x y, tf H x y ≠ 0 ∧ x % 2 ≠ y % 2 := by
  obtain ⟨p, hp⟩ := ex_bit h
  rw [Nat.testBit_and, Bool.and_eq_true] at hp
  have l : p < 4096 := by
    by_contra k
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le MIX_lt (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hp
    exact absurd hp.2 (by simp)
  have o := hp.2
  rw [MIX_bit p l, decide_eq_true_eq] at o
  refine ⟨p / 64, p % 64, (R.cv_iff (by omega) (Nat.mod_lt _ (by norm_num))).mp (by rw [Nat.div_add_mod]; exact hp.1), by omega⟩

theorem hmk_bit {a U c : ℕ} (hc : c < 64) (h : U.testBit c = true ∨ (¬ (c % 2 = a % 2 ∨ ∃ x y, tf H x y ≠ 0 ∧ x % 2 ≠ y % 2))) : (hmk K a U).testBit c = true := by
  unfold hmk
  simp only [sel_eq, lor_eq, land_eq, beq_iff]
  rw [Nat.testBit_or, Bool.or_eq_true]
  refine h.imp id fun h => ?_
  rw [if_pos (by by_contra k; exact h (Or.inr (mix R k)))]
  have h1 : c % 2 ≠ a % 2 := fun e => h (Or.inl e)
  rw [Nat.and_one_is_mod]
  split_ifs with k
  · rw [ODD_bit c hc, decide_eq_true_eq]; omega
  · rw [EVEN_bit c hc, decide_eq_true_eq]; omega

/-- **The function `hole` ends in `f`, or it goes on with a set that contains the third vertex if `S` does.** -/
theorem hole_ok (S : T.Sphere) (C : Conn H G) {a b : ℕ} (h1 : tf H b a ≠ 0) (h0 : tf H a b = 0) (q X : ℕ) (f : Ag) (k : ℕ → ℕ → Ag) :
    hole K H a b q X f k = f ∨ ∃ q' X', hole K H a b q X f k = k q' X' ∧ ∀ c, Lb G c → T.turn (φ a) (φ b) = φ c → X.testBit c = true → X'.testBit c = true := by
  have lb := (R.part.dom _ _ h1).1
  have la := (R.part.dom _ _ h1).2.1
  have ab : a ≠ b := fun e => h1 (by rw [e] at h0 ⊢; exact h0)
  unfold hole
  simp only [sel_eq, land_eq, shr_eq, shl_eq, lor_eq, beq_iff]
  split_ifs with e
  · exact Or.inr ⟨_, X, rfl, fun c _ _ h => h⟩
  let A : ℕ → ℕ := fun i => if i = 0 then a else b
  have c0 : Ch H A 0 (1 <<< a ||| 1 <<< b) := by
    refine ⟨fun q hq q' hq' h => ?_, fun q hq => absurd hq (by omega), h1, h0, fun z => ?_⟩
    · have c1 : q = 0 ∨ q = 1 := by omega
      have c2 : q' = 0 ∨ q' = 1 := by omega
      rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl
      · rfl
      · exact absurd h ab
      · exact absurd h.symm ab
      · rfl
    · rw [Nat.testBit_or, Bool.or_eq_true, bit_one, bit_one, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · rintro (h | h)
        · exact ⟨0, by omega, h.symm⟩
        · exact ⟨1, by omega, h.symm⟩
      · rintro ⟨q, hq, h⟩
        have c1 : q = 0 ∨ q = 1 := by omega
        rcases c1 with rfl | rfl
        · exact Or.inl h.symm
        · exact Or.inr h.symm
  rcases wlk_ok R (a := a) (b := b) (f := f) (k := fun U q => k q (X &&& hmk K a U)) 32 0 (1 <<< a ||| 1 <<< b) q A c0 rfl rfl with r | ⟨A', m', U', q', W, e0, e1, bits, r⟩
  · exact Or.inl r
  · refine Or.inr ⟨q', X &&& hmk K a U', r, fun c lc tn hX => ?_⟩
    rw [Nat.testBit_and, hX, Bool.true_and]
    refine hmk_bit R lc.1 ?_
    by_cases p : c % 2 = a % 2 ∨ ∃ x y, tf H x y ≠ 0 ∧ x % 2 ≠ y % 2
    · exact Or.inl ((bits c).mpr (Rou.on S R W C lc (by rw [e0, e1]; exact tn) (by rw [e0]; exact p)))
    · exact Or.inr p
end
end Ho

/-! ## The states are connected -/

theorem tf_or {M : ℕ} (h : tf H x y ≠ 0) : tf (H ||| M) x y ≠ 0 := by
  unfold tf at h ⊢
  split_ifs at h ⊢ with k
  · rw [th_or]
    intro e
    exact h (Nat.eq_of_testBit_eq fun i => by
      have := congrArg (fun w => w.testBit i) e
      simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this
      rw [Nat.zero_testBit]; exact this.1)
  · exact h

/-- more known faces, the same labels -/
theorem Conn.mono {H' G' : ℕ} (C : Conn H G) (h : ∀ x y, tf H x y ≠ 0 → tf H' x y ≠ 0) (g : ∀ x, Lb G' x → Lb G x) : Conn H' G' :=
  ⟨fun f hf x hx => C.const f (fun x y k => hf x y (h x y k)) x (g x hx), fun x hx => (C.face x (g x hx)).imp fun z k => h z x k⟩

/-- one more label `c` with the parity of `a`, at a new face `a b c` -/
theorem Conn.new {H' G' a b c : ℕ} (C : Conn H G) (h : ∀ x y, tf H x y ≠ 0 → tf H' x y ≠ 0) (g : ∀ x, Lb G' x → Lb G x ∨ x = c ∨ x = anti c) (la : Lb G a) (la' : Lb G (anti a)) (par : c % 2 = a % 2)
    (h1 : tf H' c a ≠ 0) (h2 : tf H' b c ≠ 0) (h3 : tf H' (anti a) (anti c) ≠ 0) : Conn H' G' := by
  have pa : ∀ {x y : ℕ}, x % 2 = y % 2 → anti x % 2 = anti y % 2 := fun {x y} e => by rw [anti_eq, anti_eq]; split_ifs <;> omega
  refine ⟨fun f hf x hx => ?_, fun x hx => ?_⟩
  · have old := C.const f fun x y k => hf x y (h x y k)
    rcases g x hx with k | rfl | rfl
    · exact old x k
    · rw [hf _ _ h1, old a la, par]
    · rw [← hf _ _ h3, old _ la', pa par]
  · rcases g x hx with k | rfl | rfl
    · exact (C.face x k).imp fun z k => h z x k
    · exact ⟨_, h2⟩
    · exact ⟨_, h3⟩

namespace Ho
theorem cbl_ok : ∀ (m x : ℕ), cbl K G m x = true → ∀ i < m, (lab G).testBit (x + 2 * i) = true → around K (x + 2 * i) &&& EVEN &&& (1 <<< (x + 2 * i) - 1) ≠ 0
  | 0, _, _, i, hi, _ => absurd hi (by omega)
  | m + 1, x, h, i, hi, hl => by
    have e : cbl K G (m + 1) x = Tammes.FaceK.and2 (Bool.rec (motive := fun _ => Bool) (Nat.blt 0 (around K x &&& EVEN &&& (1 <<< x - 1))) true (Nat.beq (bit (lab G) x) 0)) (cbl K G m (x + 2)) := rfl
    rw [e, and2i, sel_eq] at h
    rcases Nat.eq_zero_or_pos i with rfl | k
    · have h := h.1
      rw [Nat.mul_zero, Nat.add_zero] at hl ⊢
      rw [if_neg fun k => by rw [bit_eq_zero.mp (beq_iff.mp k)] at hl; exact absurd hl (by simp)] at h
      exact Nat.pos_iff_ne_zero.mp (Nat.blt_eq ▸ h)
    · have := cbl_ok m (x + 2) h.2 (i - 1) (by omega)
      rw [show x + 2 + 2 * (i - 1) = x + 2 * i by omega] at this
      exact this hl

/-- **The test `connB`.** -/
theorem connB_ok (R : Real T τ D cost n K H Z G s φ) (h : connB K G = true) : Conn H G := by
  unfold connB at h
  rw [and2i, beq_iff, land_eq] at h
  have l4 : ∀ x, x = 2 ∨ x = 3 ∨ x = 4 → Lb G x := fun x hx => by
    rw [← lab_bit]
    have := congrArg (fun w => w.testBit x) h.1
    rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl] at this
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at this
    rcases hx with rfl | rfl | rfl <;> simpa [show Nat.testBit 28 2 = true by decide, show Nat.testBit 28 3 = true by decide, show Nat.testBit 28 4 = true by decide] using this
  -- every even label from 4 on has a smaller even neighbour
  have nb : ∀ x, Lb G x → x % 2 = 0 → 4 ≤ x → ∃ z, z < x ∧ z % 2 = 0 ∧ kn H x z := fun x lx e x4 => by
    have k := cbl_ok 30 4 h.2 (x / 2 - 2) (by have := lx.1; omega)
    rw [show 4 + 2 * (x / 2 - 2) = x by omega] at k
    obtain ⟨z, hz⟩ := ex_bit (k (lab_bit.mpr lx))
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hz
    have z6 : z < 64 := lt_trans hz.2 lx.1
    refine ⟨z, hz.2, ?_, (R.around_bit lx.1 z6).mp hz.1.1⟩
    have := hz.1.2
    rwa [EVEN_bit z z6, decide_eq_true_eq] at this
  have ev : ∀ f : ℕ → Prop, (∀ x y, tf H x y ≠ 0 → (f x ↔ f y)) → ∀ m x, x ≤ m → Lb G x → x % 2 = 0 → (f x ↔ f 2) := by
    intro f hf m
    induction m with
    | zero => intro x hx lx _; have := (R.part.lt x lx).1; omega
    | succ m ih =>
      intro x hx lx e
      rcases Nat.lt_or_ge x 4 with k | k
      · have := (R.part.lt x lx).1
        rw [show x = 2 by omega]
      · obtain ⟨z, z1, z2, z3⟩ := nb x lx e k
        have := ih z (by omega) (R.kn_lab z3).2 z2
        rw [← this]
        exact z3.elim (fun w => hf _ _ w) fun w => (hf _ _ w).symm
  have into : ∀ {x z}, kn H x z → ∃ w, tf H w x ≠ 0 := fun {x z} k => by
    rcases k with k | k
    · obtain ⟨-, r2, -, ly, -⟩ := face3 R k
      exact ⟨_, by rw [r2]; exact R.part.ne0 ly⟩
    · exact ⟨z, k⟩
  have k2 : kn H 4 2 := by
    obtain ⟨z, z1, z2, z3⟩ := nb 4 (l4 4 (by omega)) rfl (le_refl _)
    have := (R.part.lt z (R.kn_lab z3).2).1
    rwa [show z = 2 by omega] at z3
  have an : ∀ x, anti x % 2 = 1 - x % 2 := fun x => by rw [anti_eq]; split_ifs <;> omega
  refine ⟨fun f hf x lx => ?_, fun x lx => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one x with e | e
    · rw [e]; exact ev f hf x x (le_refl _) lx e
    · have la := (R.part.anti x lx).1
      have := ev (fun x => f (anti x)) (fun x y k => (hf _ _ (by rw [R.part.sym _ _ k]; exact R.part.ne0 (R.part.anti _ (R.part.dom _ _ k).2.2).1 : tf H (anti y) (anti x) ≠ 0)).symm) (anti x) (anti x) (le_refl _) la (by rw [an, e])
      rw [anti_anti] at this
      rw [e]; exact this
  · rcases Nat.lt_or_ge x 4 with k | k
    · have := (R.part.lt x lx).1
      have c : x = 2 ∨ x = 3 := by omega
      rcases c with rfl | rfl
      · exact into (kn_comm.mp k2)
      · exact into (kn_comm.mp (R.kn_anti.mpr k2))
    · rcases Nat.mod_two_eq_zero_or_one x with e | e
      · obtain ⟨z, -, -, z3⟩ := nb x lx e k; exact into z3
      · have la := (R.part.anti x lx).1
        obtain ⟨z, -, -, z3⟩ := nb (anti x) la (by rw [an, e]) (by rw [anti_eq]; split_ifs <;> omega)
        have := R.kn_anti.mpr z3
        rw [anti_anti] at this
        exact into this
end Ho
end Lines.Gen
end
#print axioms Lines.Gen.Ho.hole_ok
#print axioms Lines.Gen.Ho.connB_ok
