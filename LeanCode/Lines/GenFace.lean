import Lines.GenSet

/-! # The third vertex at an open dart: the candidates of the kernel contain the true one -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)}
variable {D n K H Z G s : ℕ} {cost : Fin N → ℕ} {φ : ℕ → Fin N} {a b c x y z d t1 t2 t3 p q m : ℕ} {w v : Fin N} {C : Cls}

theorem sel_eq {α : Sort*} (b : Bool) (e t : α) : (Bool.rec (motive := fun _ => α) e t b : α) = if b = true then t else e := by cases b <;> rfl

/-- one of the open states is a part of the triangulation -/
def RA (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Ag → Prop
  | .nil => False
  | .cons K H Z G s r => P K H Z G s ∨ RA P r

/-! ## Bits of the sets -/

theorem lab_bit : (lab G).testBit x = true ↔ Lb G x := by
  unfold lab Lb
  rw [land_eq, shr_eq, Nat.testBit_and, Nat.testBit_shiftRight, show (18446744073709551615 : ℕ) = 2 ^ 64 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
  simp [and_comm]

namespace Real
variable (R : Real T τ D cost n K H Z G s φ)
include R

theorem cv_iff (hx : x < 64) (hy : y < 64) : K.testBit (64 * x + y) = true ↔ tf H x y ≠ 0 := (R.kv x hx y hy).1
theorem cv2_iff (hx : x < 64) (hy : y < 64) : K.testBit (4096 + 64 * y + x) = true ↔ tf H x y ≠ 0 := by rw [Nat.add_assoc]; exact (R.kv x hx y hy).2
theorem around_bit (hx : x < 64) (hy : y < 64) : (around K x).testBit y = true ↔ kn H x y := by
  unfold around
  simp only [lor_eq, shr_eq, nmul, nadd, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
  rw [R.cv_iff hx hy, R.cv2_iff hy hx]; exact Iff.rfl
theorem nearA_bit (hx : x < 64) (hy : y < 64) : (nearA K (lab G) x).testBit y = true ↔ tf H x y ≠ 0 ∧ tf H y x = 0 := by
  unfold nearA
  rw [sub_bit]
  simp only [land_eq, shr_eq, nmul, nadd, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, lab_bit, Bool.not_eq_true', ← Bool.not_eq_true]
  rw [R.cv_iff hx hy, R.cv2_iff hy hx, not_not]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨(R.part.dom _ _ h.1).2.1, h.1⟩, h.2⟩⟩
theorem nearB_bit (hx : x < 64) (hy : y < 64) : (nearB K (lab G) x).testBit y = true ↔ tf H y x ≠ 0 ∧ tf H x y = 0 := by
  unfold nearB
  rw [sub_bit]
  simp only [land_eq, shr_eq, nmul, nadd, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, lab_bit, Bool.not_eq_true', ← Bool.not_eq_true]
  rw [R.cv_iff hx hy, R.cv2_iff hy hx, not_not]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨(R.part.dom _ _ h.1).1, h.1⟩, h.2⟩⟩

/-- `y` can become a neighbour of `x` -/
theorem far_bit (E : Quo T τ) (hD : ∀ v, (T.nbr v).card ≤ D) (hx : Lb G x) (hy : Lb G y) (e : T.edge (φ x) (φ y)) (k : ¬ kn H x y) : (far K Z (lab G) x).testBit y = true := by
  have x6 := hx.1
  have y6 := hy.1
  unfold far
  rw [sel_eq, if_pos (beq_iff.mpr (bit_eq_zero.mpr ?_)), sub_bit, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
  · refine ⟨lab_bit.mpr hy, ?_⟩
    rw [lor_eq, lor_eq, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, R.around_bit x6 y6, R.around_bit (anti_lt x6) y6]
    rintro (h | h | h)
    · exact k h
    · have := R.kn_edge E.reg h
      rw [(R.part.anti x hx).2] at this
      exact E.both e ((E.map.edge_swap E.inv).mpr this)
    · have h := (two_bit (p := 0) x6 rfl).mp (by rw [Nat.zero_add]; exact h)
      obtain ⟨z, h, e'⟩ := h
      rw [Nat.zero_add] at e'; subst e'
      rcases h with rfl | rfl
      · exact E.reg.ne e rfl
      · rw [(R.part.anti x hx).2] at e; exact E.loop _ e
  · exact R.room E.reg hD hx e fun z hz h => k (by have := R.part.inj _ _ (R.kn_lab hz).2 hy h; exact this ▸ hz)

/-- if every known neighbour of `x` leads to a known neighbour, the star of `x` is closed -/
theorem closed_full (r : T.Regular) (k : kn H x y) (cl : ∀ z, kn H x z → ∃ z', kn H x z' ∧ φ z' = T.turn (φ z) (φ x)) : ∀ v, T.edge (φ x) v → ∃ z, kn H x z ∧ φ z = v := fun v e =>
  r.cycle (φ x) (fun v => ∃ z, kn H x z ∧ φ z = v) (by rintro _ - ⟨z, hz, rfl⟩; exact cl z hz) (φ y) (r.rev (R.kn_edge r k)) ⟨y, k, rfl⟩ v (r.rev e)
/-- the same in the other direction -/
theorem closed_full' (r : T.Regular) (k : kn H x y) (cl : ∀ z, kn H x z → ∃ z', kn H x z' ∧ φ z' = T.turn (φ x) (φ z)) : ∀ v, T.edge (φ x) v → ∃ z, kn H x z ∧ φ z = v := fun v e => by
  by_contra no
  refine r.cycle (φ x) (fun v => ¬ ∃ z, kn H x z ∧ φ z = v) ?_ v (r.rev e) no (φ y) (r.rev (R.kn_edge r k)) ⟨y, k, rfl⟩
  rintro u hu nu ⟨z, hz, h⟩
  obtain ⟨z', h1, h2⟩ := cl z hz
  refine nu ⟨z', h1, ?_⟩
  rw [h2, h]; exact (r.corner hu).b.next
theorem full_card (r : T.Regular) (h : ∀ v, T.edge (φ x) v → ∃ z, kn H x z ∧ φ z = v) : (T.nbr (φ x)).card ≤ gn H x := by
  rw [← R.img_card]
  refine card_le_card fun v hv => ?_
  obtain ⟨z, h1, h2⟩ := h v (mem_nbr.mp hv)
  exact mem_image.mpr ⟨z, mem_ks.mpr ⟨(R.kn_lab h1).2.1, h1⟩, h2⟩

end Real

theorem one_bit {X : ℕ} (h : X &&& (X - 1) = 0) (hc : X.testBit c = true) (hd : X.testBit d = true) : c = d := by
  have key : ∀ {c d : ℕ}, c < d → X.testBit c = true → X.testBit d = true → False := fun {c d} l hc hd => by
    have e : (X - 1).testBit d = true := by
      have m0 : X % 2 ^ d ≠ 0 := fun h0 => by
        have : (X % 2 ^ d).testBit c = true := by rw [Nat.testBit_mod_two_pow]; simp [l, hc]
        rw [h0] at this; simp at this
      have q : (X - 1) / 2 ^ d = X / 2 ^ d := by
        have p := Nat.two_pow_pos d
        have h1 := Nat.div_add_mod X (2 ^ d)
        have h2 := Nat.mod_lt X p
        refine Nat.div_eq_of_lt_le ?_ ?_
        · rw [Nat.mul_comm]; omega
        · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
      rw [Nat.testBit_eq_decide_div_mod_eq] at hd ⊢; rw [q]; exact hd
    have := congrArg (fun w => w.testBit d) h
    simp [Nat.testBit_and, hd, e] at this
  rcases Nat.lt_trichotomy c d with l | l | l
  exacts [(key l hc hd).elim, l, (key l hd hc).elim]

/-- the step `last` keeps `c` if the star of `a` cannot be closed by `c` -/
theorem last_bit {X : ℕ} (h : X.testBit c = true) (no : dig G a ≠ 0 → Z.testBit (64 + a) = false → (∀ z, X.testBit z = true → z = c) → False) : (last Z G a X).testBit c = true := by
  unfold last
  simp only [sel_eq, beq_iff]
  split_ifs with h1 h2 h3
  · exact h
  · exact (no h1 (bit_eq_zero.mp h2) fun z hz => one_bit h3 hz h).elim
  · exact h
  · exact h

namespace Real
variable (R : Real T τ D cost n K H Z G s φ)
include R

/-- **The candidates contain the true third vertex.** -/
theorem cand_bit (E : Quo T τ) (hD : ∀ v, (T.nbr v).card ≤ D) (h1 : tf H b a ≠ 0) (h0 : tf H a b = 0) (hc : Lb G c) (hw : T.turn (φ a) (φ b) = φ c) :
    (cand Z (last Z G a (nearA K (lab G) a)) (last Z G b (nearB K (lab G) b)) (far K Z (lab G) a) (far K Z (lab G) b)).testBit c = true := by
  have hb := (R.part.dom _ _ h1).1
  have ha := (R.part.dom _ _ h1).2.1
  have r := E.reg
  have e := r.rev (R.part.edge _ _ h1).1
  have q := r.corner e
  rw [hw] at q
  obtain ⟨z1, z2⟩ := R.part.free r ha hb hc h0 e hw
  have a6 := ha.1
  have b6 := hb.1
  have c6 := hc.1
  have inj : ∀ {x y z}, kn H x z → Lb G y → φ z = φ y → kn H x y := fun h hy e => by have := R.part.inj _ _ (R.kn_lab h).2 hy e; exact this ▸ h
  have kab : kn H a b := Or.inr h1
  have A : kn H a c → (last Z G a (nearA K (lab G) a)).testBit c = true := fun k => by
    have k' : tf H a c ≠ 0 := k.resolve_right (not_not.mpr z2)
    refine last_bit ((R.nearA_bit a6 c6).mpr ⟨k', z2⟩) fun g zz one => ?_
    have rm := mt (R.rooms 1 (by omega) a a6).mpr (by rw [Nat.mul_one, zz]; simp)
    have full := R.full_card r (R.closed_full r kab fun z hz => ?_)
    · rw [R.dig_deg ha g] at full; unfold fd at rm; rw [if_neg g] at rm; omega
    · by_cases k2 : tf H z a = 0
      · have := one z ((R.nearA_bit a6 (R.kn_lab hz).2.1).mpr ⟨hz.resolve_right (not_not.mpr k2), k2⟩)
        subst this
        exact ⟨b, kab, q.c.next.symm⟩
      · exact ⟨tf H z a, Or.inl (by rw [R.part.rot _ _ k2]; exact R.part.ne0 (R.part.dom _ _ k2).1), (R.part.edge _ _ k2).2.symm⟩
  have B : kn H b c → (last Z G b (nearB K (lab G) b)).testBit c = true := fun k => by
    have k' : tf H c b ≠ 0 := k.resolve_left (not_not.mpr z1)
    refine last_bit ((R.nearB_bit b6 c6).mpr ⟨k', z1⟩) fun g zz one => ?_
    have rm := mt (R.rooms 1 (by omega) b b6).mpr (by rw [Nat.mul_one, zz]; simp)
    have full := R.full_card r (R.closed_full' r (kn_comm.mp kab) fun z hz => ?_)
    · rw [R.dig_deg hb g] at full; unfold fd at rm; rw [if_neg g] at rm; omega
    · by_cases k2 : tf H b z = 0
      · have := one z ((R.nearB_bit b6 (R.kn_lab hz).2.1).mpr ⟨hz.resolve_left (not_not.mpr k2), k2⟩)
        subst this
        exact ⟨a, kn_comm.mp kab, q.b.next.symm⟩
      · refine ⟨tf H b z, Or.inr ?_, (R.part.edge _ _ k2).2.symm⟩
        have h := R.part.rot _ _ k2
        have h2 : tf H z (tf H b z) ≠ 0 := by rw [h]; exact R.part.ne0 hb
        have h3 := R.part.rot _ _ h2
        rw [h] at h3; rw [h3]; exact R.part.ne0 (R.part.dom _ _ k2).2.1
  have FA : ¬ kn H a c → (far K Z (lab G) a).testBit c = true := R.far_bit E hD ha hc (r.rev q.c.edge)
  have FB : ¬ kn H b c → (far K Z (lab G) b).testBit c = true := R.far_bit E hD hb hc q.b.edge
  have Z1 : (¬ kn H a c ∨ ¬ kn H b c) → Z.testBit (64 + c) = false := fun h => by
    rcases h with h | h
    · exact R.room r hD hc q.c.edge fun z hz e => h (kn_comm.mp (inj hz ha e))
    · exact R.room r hD hc (r.rev q.b.edge) fun z hz e => h (kn_comm.mp (inj hz hb e))
  have Z2 : ¬ kn H a c → ¬ kn H b c → Z.testBit (128 + c) = false := fun h h' =>
    R.room2 r hD hc q.c.edge (r.rev q.b.edge) (r.ne e) fun z hz => ⟨fun e => h (kn_comm.mp (inj hz ha e)), fun e => h' (kn_comm.mp (inj hz hb e))⟩
  unfold cand
  simp only [lor_eq, land_eq, shr_eq, sub_bit, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  by_cases ka : kn H a c <;> by_cases kb : kn H b c
  · exact Or.inl ⟨A ka, B kb⟩
  · exact Or.inr (Or.inl ⟨Or.inl ⟨A ka, FB kb⟩, Z1 (Or.inr kb)⟩)
  · exact Or.inr (Or.inl ⟨Or.inr ⟨FA ka, B kb⟩, Z1 (Or.inl ka)⟩)
  · exact Or.inr (Or.inr ⟨⟨FA ka, FB kb⟩, Z2 ka kb⟩)

/-- rule P3 -/
theorem opp_zero {p3 : ℕ} (E : Quo T τ) (P3 : p3 ≠ 0 → ∀ x a b, T.edge x a → T.edge a b → ¬ T.edge b (τ x)) (ha : Lb G a) (hb : Lb G b) (hc : Lb G c)
    (e1 : T.edge (φ a) (φ c)) (e2 : T.edge (φ b) (φ c)) : around K c &&& opp p3 K (lab G) a b = 0 := by
  unfold opp
  rw [sel_eq]
  split_ifs with h
  · simp
  · have p := P3 fun k => h (beq_iff.mpr k)
    refine Nat.eq_of_testBit_eq fun y => ?_
    rw [Nat.zero_testBit, ← Bool.not_eq_true]
    simp only [lor_eq, land_eq, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true]
    rintro ⟨h1, h2, h3⟩
    have hy := lab_bit.mp h2
    rw [R.around_bit hc.1 hy.1] at h1
    rw [R.around_bit (anti_lt ha.1) hy.1, R.around_bit (anti_lt hb.1) hy.1] at h3
    have e3 := R.kn_edge E.reg h1
    rcases h3 with h3 | h3 <;> have e4 := R.kn_edge E.reg h3
    · rw [(R.part.anti a ha).2] at e4; exact p _ _ _ e1 e3 (E.reg.rev e4)
    · rw [(R.part.anti b hb).2] at e4; exact p _ _ _ e2 e3 (E.reg.rev e4)

end Real
end Lines.Gen
