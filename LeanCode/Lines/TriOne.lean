import Lines.TriRt
import Lines.TriStK

/-! # The numbers of one corner of a triangle

The program (`Lines/TriStK.lean`) at one corner: `rt_sound` (square root), `ang_sound` (angle, error at most 80 units of `2^-32`). No lanes here. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Real Set

theorem nd_true {a b : Bool} : Tammes.Loc.K.Ps.nd a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [Tammes.Loc.K.Ps.nd]

theorem shr32 (a : ℕ) : ((Nat.shiftRight a 32 : ℕ) : ℝ) * 4294967296 ≤ a ∧ (a : ℝ) < ((Nat.shiftRight a 32 : ℕ) : ℝ) * 4294967296 + 4294967296 := by
  have e : Nat.shiftRight a 32 = a / 4294967296 := Nat.shiftRight_eq_div_pow a 32
  rw [e]
  have h1 := Nat.div_mul_le_self a 4294967296
  have h2 : a < a / 4294967296 * 4294967296 + 4294967296 := by omega
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

/-! ## the series of the arctangent -/

/-- one step: `u ~ U B`, `a ~ α B`, `c ~ γ B` with `B = 2^32` -/
theorem hs_step {u a c : ℕ} {U α γ : ℝ} (hu : u ≤ 386547056) (u0 : (u : ℝ) ≤ U * 4294967296) (u1 : U * 4294967296 ≤ u + 1) (ha : a ≤ 4294967296) (ea : |(a : ℝ) - α * 4294967296| ≤ 4) (α0 : 0 ≤ α) (α1 : α ≤ 1)
    (ec : |(c : ℝ) - γ * 4294967296| ≤ 1) (hc : 386547057 ≤ c) : |((Nat.sub c (Nat.shiftRight (Nat.mul u a) 32) : ℕ) : ℝ) - (γ - U * α) * 4294967296| ≤ 4 ∧ Nat.sub c (Nat.shiftRight (Nat.mul u a) 32) ≤ c := by
  refine ⟨?_, Nat.sub_le _ _⟩
  obtain ⟨s0, s1⟩ := shr32 (Nat.mul u a)
  have le : Nat.shiftRight (Nat.mul u a) 32 ≤ c := by
    have e : Nat.shiftRight (Nat.mul u a) 32 = u * a / 4294967296 := Nat.shiftRight_eq_div_pow _ 32
    rw [e]
    have : u * a ≤ 386547056 * 4294967296 := Nat.mul_le_mul hu ha
    omega
  rw [Nat.sub_eq, Nat.cast_sub le]
  generalize (Nat.shiftRight (Nat.mul u a) 32) = q at *
  have m : ((Nat.mul u a : ℕ) : ℝ) = u * a := Nat.cast_mul u a
  rw [m] at s0 s1
  have hu' : (u : ℝ) ≤ 386547056 := by exact_mod_cast hu
  have un : (0:ℝ) ≤ u := Nat.cast_nonneg u
  obtain ⟨a1, a2⟩ := abs_le.mp ea
  obtain ⟨c1, c2⟩ := abs_le.mp ec
  -- `u a` against `U α B^2`
  have k1 : (u : ℝ) * a ≤ u * (α * 4294967296 + 4) := mul_le_mul_of_nonneg_left (by linarith) un
  have k2 : (u : ℝ) * (α * 4294967296 - 4) ≤ u * a := mul_le_mul_of_nonneg_left (by linarith) un
  have k3 : (u : ℝ) * α ≤ U * 4294967296 * α := mul_le_mul_of_nonneg_right u0 α0
  have k4 : U * 4294967296 * α ≤ (u + 1) * α := mul_le_mul_of_nonneg_right u1 α0
  rw [abs_le]
  constructor <;> nlinarith

/-- the polynomial of `aT` in the square -/
def pT (U : ℝ) : ℝ := 1 - U * (1 / 3 - U * (1 / 5 - U * (1 / 7 - U * (1 / 9 - U * (1 / 11)))))
theorem aT_eq (y : ℝ) : Tammes.FaceK.aT y = y * pT (y ^ 2) := by unfold Tammes.FaceK.aT pT; ring

theorem series {u : ℕ} {U : ℝ} (hu : u ≤ 386547056) (u0 : (u : ℝ) ≤ U * 4294967296) (u1 : U * 4294967296 ≤ u + 1) :
    |((Nat.sub 4294967296 (Nat.shiftRight (Nat.mul u (Nat.sub 1431655765 (Nat.shiftRight (Nat.mul u (Nat.sub 858993459 (Nat.shiftRight (Nat.mul u (Nat.sub 613566756 (Nat.shiftRight (Nat.mul u
      (Nat.sub 477218588 (Nat.shiftRight (Nat.mul u 390451572) 32))) 32))) 32))) 32))) 32) : ℕ) : ℝ) - pT U * 4294967296| ≤ 4 := by
  have U0 : 0 ≤ U := by have : (0:ℝ) ≤ u := Nat.cast_nonneg u; nlinarith
  have U1 : U ≤ 1 / 11 := by have : (u : ℝ) ≤ 386547056 := by exact_mod_cast hu
                             linarith
  have rng {γ α : ℝ} (hγ : 1 / 11 ≤ γ) (hγ' : γ ≤ 1) (h0 : 0 ≤ α) (h1 : α ≤ 1) : 0 ≤ γ - U * α ∧ γ - U * α ≤ 1 := by constructor <;> nlinarith [mul_nonneg U0 h0, mul_le_mul_of_nonneg_left h1 U0]
  have r1 := rng (γ := 1 / 9) (α := 1 / 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r2 := rng (γ := 1 / 7) (by norm_num) (by norm_num) r1.1 r1.2
  have r3 := rng (γ := 1 / 5) (by norm_num) (by norm_num) r2.1 r2.2
  have r4 := rng (γ := 1 / 3) (by norm_num) (by norm_num) r3.1 r3.2
  obtain ⟨h1, l1⟩ := hs_step (a := 390451572) (c := 477218588) (α := 1 / 11) (γ := 1 / 9) hu u0 u1 (by norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  obtain ⟨h2, l2⟩ := hs_step (c := 613566756) (γ := 1 / 7) hu u0 u1 (l1.trans (by norm_num)) h1 r1.1 r1.2 (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  obtain ⟨h3, l3⟩ := hs_step (c := 858993459) (γ := 1 / 5) hu u0 u1 (l2.trans (by norm_num)) h2 r2.1 r2.2 (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  obtain ⟨h4, l4⟩ := hs_step (c := 1431655765) (γ := 1 / 3) hu u0 u1 (l3.trans (by norm_num)) h3 r3.1 r3.2 (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  exact (hs_step (c := 4294967296) (γ := 1) hu u0 u1 (l4.trans (by norm_num)) h4 r4.1 r4.2 (by rw [abs_le]; constructor <;> norm_num) (by norm_num)).1

theorem arctan_bd' {y : ℝ} (h : |y| ≤ 301 / 1000) : |arctan y - Tammes.FaceK.aT y| ≤ 56 / 4294967296 := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 301 / 1000 → |arctan y - Tammes.FaceK.aT y| ≤ 56 / 4294967296 := fun y h0 h1 => by
    obtain ⟨a, b⟩ := Tammes.FaceK.arctan_pos_bd h0
    have : y ^ 13 ≤ (301 / 1000) ^ 13 := pow_le_pow_left₀ h0 h1 13
    have n : ((301 / 1000 : ℝ)) ^ 13 / 13 ≤ 56 / 4294967296 := by norm_num
    rw [abs_le]; constructor <;> linarith
  rcases le_total 0 y with q | q
  · exact key y q (by rwa [abs_of_nonneg q] at h)
  · have := key (-y) (by linarith) (by rwa [abs_of_nonpos q] at h)
    have e : Tammes.FaceK.aT (-y) = -Tammes.FaceK.aT y := by unfold Tammes.FaceK.aT; ring
    rw [arctan_neg, e, ← abs_neg] at this
    rwa [show -(-arctan y - -Tammes.FaceK.aT y) = arctan y - Tammes.FaceK.aT y by ring] at this

theorem arctan_lip {a b : ℝ} (h : a ≤ b) : arctan a ≤ arctan b ∧ arctan b ≤ arctan a + (b - a) := by
  refine ⟨arctan_strictMono.monotone h, ?_⟩
  have := image_sub_le_mul_sub_of_deriv_le differentiable_arctan (C := 1) (fun x => by
    rw [Real.deriv_arctan, div_le_one (by positivity)]; nlinarith [sq_nonneg x]) h
  linarith

/-! ## the angle -/

/-- the entry of the table belongs to the direction `(8 + i) ^ j` -/
structure RfOk (r : Rf) (j : ℕ) : Prop where
  j25 : j ≤ 25
  C : ((bif r.o then -(r.C : ℤ) else (r.C : ℤ) : ℤ) : ℝ) = (dir8 j).1
  S : ((r.S : ℕ) : ℝ) = (dir8 j).2
  n0 : r.n0 = 1152921504606846976 * r.S
  d0 : r.d0 = 1152921504606846976 * r.C
  al : |(r.al : ℝ) / 4294967296 - j * th8 * 4294967296| ≤ 1 / 2

def rfOk (j : ℕ) (r : Rf) : Bool :=
  decide (j ≤ 25) && decide ((bif r.o then -(r.C : ℤ) else (r.C : ℤ)) = (dir8 j).1) && decide ((r.S : ℤ) = (dir8 j).2) && decide (r.n0 = 1152921504606846976 * r.S) && decide (r.d0 = 1152921504606846976 * r.C) &&
    decide (j * 1243549945468 * 18446744073709551616 ≤ (r.al + 2147483648) * 10000000000000) && decide (r.al * 10000000000000 ≤ j * 1243549945466 * 18446744073709551616 + 2147483648 * 10000000000000)

theorem rfOk_sound {j : ℕ} {r : Rf} (h : rfOk j r = true) : RfOk r j := by
  simp only [rfOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  refine ⟨a, by rw [b], by exact_mod_cast c, d, e, ?_⟩
  have f' : (j : ℝ) * 1243549945468 * 18446744073709551616 ≤ (r.al + 2147483648) * 10000000000000 := by exact_mod_cast f
  have g' : (r.al : ℝ) * 10000000000000 ≤ j * 1243549945466 * 18446744073709551616 + 2147483648 * 10000000000000 := by exact_mod_cast g
  have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have t1 := mul_le_mul_of_nonneg_left th8_bd.1 j0
  have t2 := mul_le_mul_of_nonneg_left th8_bd.2 j0
  rw [abs_le]
  constructor <;> nlinarith

/-- the angle from the turned direction `(den, N - den)` -/
theorem ang2_sound {r : Rf} {j : ℕ} (hr : RfOk r j) {x y z : ℝ} (g : Good x y z) {s den N : ℕ} (s0 : 0 < s)
    (h1 : (s : ℝ) ^ 2 ≤ D x y z * 1152921504606846976 ^ 2 * (1 + 1 / 1073741824)) (h2 : D x y z * 1152921504606846976 ^ 2 ≤ (s : ℝ) ^ 2 * (1 + 1 / 1073741824))
    (cd : den ≠ 0 → (den : ℝ) = (x - y * z) * 1152921504606846976 * (dir8 j).1 + s * (dir8 j).2) (cn : N ≠ 0 → (N : ℝ) = s * (dir8 j).1 - (x - y * z) * 1152921504606846976 * (dir8 j).2 + den)
    {k : ℕ → Bool} (h : ang2 r.al (Nat.div (Nat.mul 4294967296 N) den) k = true) : ∃ a : ℕ, |(a : ℝ) - angle x y z * 4294967296| ≤ 80 ∧ k a = true := by
  unfold ang2 ang3 at h
  simp only [nd_true, Nat.ble_eq, ang4] at h
  set Y := Nat.div (Nat.mul 4294967296 N) den with hY
  set u := Nat.shiftRight (Nat.sub (Nat.add (Nat.mul Y Y) 18446744073709551616) (Nat.mul 8589934592 Y)) 32 with hu
  obtain ⟨hu9, h⟩ := h
  -- `u` is the square of `Y / B - 1`
  have cq : ((Nat.sub (Nat.add (Nat.mul Y Y) 18446744073709551616) (Nat.mul 8589934592 Y) : ℕ) : ℝ) = ((Y : ℝ) - 4294967296) ^ 2 := by
    have le : 8589934592 * Y ≤ Y * Y + 18446744073709551616 := by
      have : (0:ℤ) ≤ ((Y : ℤ) - 4294967296) ^ 2 := sq_nonneg _
      zify; nlinarith
    simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq]
    rw [Nat.cast_sub le]; push_cast; ring
  have ub := shr32 (Nat.sub (Nat.add (Nat.mul Y Y) 18446744073709551616) (Nat.mul 8589934592 Y))
  rw [← hu, cq] at ub
  have Y0 : Y ≠ 0 := fun e => by
    rw [e] at hu
    have : u = 4294967296 := by rw [hu]; rfl
    omega
  have den0 : 0 < den := Nat.pos_of_ne_zero fun e => Y0 (by rw [hY, e]; exact Nat.div_zero _)
  have N0 : 0 < N := Nat.pos_of_ne_zero fun e => Y0 (by rw [hY, e]; exact Nat.zero_div _)
  -- the real numbers
  set t := (x - y * z) * 1152921504606846976 with ht
  have cden : (den : ℝ) = t * (dir8 j).1 + s * (dir8 j).2 := cd den0.ne'
  have cN : (N : ℝ) = s * (dir8 j).1 - t * (dir8 j).2 + den := cn N0.ne'
  have dp : (0:ℝ) < den := by exact_mod_cast den0
  have near := angle_near g (by norm_num : (0:ℝ) < 1152921504606846976) ht.symm (by exact_mod_cast s0 : (0:ℝ) < s) (by norm_num) h1 h2 hr.j25 (by rw [← cden]; exact dp)
  rw [← cden] at near
  set v := (s * (dir8 j).1 - t * (dir8 j).2) / (den : ℝ) with hv
  have vN : (N : ℝ) = (v + 1) * den := by rw [cN, hv]; field_simp
  -- `η = Y / B - 1` is below `v`, at most one unit
  set η := (Y : ℝ) / 4294967296 - 1 with hη
  have Yη : (Y : ℝ) = (η + 1) * 4294967296 := by rw [hη]; ring
  have y1 : (Y : ℝ) * den ≤ 4294967296 * N := by
    have : Y * den ≤ 4294967296 * N := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have y2 : 4294967296 * (N : ℝ) < (Y + 1) * den := by
    have : 4294967296 * N < (Y + 1) * den := by rw [mul_comm (Y + 1)]; exact Nat.lt_mul_div_succ _ den0
    exact_mod_cast this
  rw [vN, Yη] at y1 y2
  have e1 : η ≤ v := by
    have : (η + 1) * 4294967296 ≤ (v + 1) * 4294967296 := le_of_mul_le_mul_right (by linarith) dp
    linarith
  have e2 : v ≤ η + 1 / 4294967296 := by
    have : (v + 1) * 4294967296 < (η + 1) * 4294967296 + 1 := lt_of_mul_lt_mul_right (by linarith) dp.le
    linarith
  -- the series
  have U0 : (u : ℝ) ≤ η ^ 2 * 4294967296 := by have := ub.1; rw [Yη] at this; nlinarith
  have U1 : η ^ 2 * 4294967296 ≤ u + 1 := by have := ub.2; rw [Yη] at this; nlinarith
  have ser := series hu9 U0 U1
  have η3 : |η| ≤ 301 / 1000 := by
    have : (u : ℝ) ≤ 386547056 := by exact_mod_cast hu9
    exact abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  have at1 := arctan_bd' η3
  rw [aT_eq] at at1
  obtain ⟨l1, l2⟩ := arctan_lip e1
  refine ⟨_, ?_, h⟩
  generalize (Nat.sub 4294967296 (Nat.shiftRight (Nat.mul u (Nat.sub 1431655765 (Nat.shiftRight (Nat.mul u (Nat.sub 858993459 (Nat.shiftRight (Nat.mul u (Nat.sub 613566756 (Nat.shiftRight (Nat.mul u
      (Nat.sub 477218588 (Nat.shiftRight (Nat.mul u 390451572) 32))) 32))) 32))) 32))) 32)) = p at *
  have p1 : |η * p - η * pT (η ^ 2) * 4294967296| ≤ 2 := by
    rw [show η * p - η * pT (η ^ 2) * 4294967296 = η * (p - pT (η ^ 2) * 4294967296) by ring, abs_mul]
    calc |η| * |(p : ℝ) - pT (η ^ 2) * 4294967296| ≤ 301 / 1000 * 4 := mul_le_mul η3 ser (abs_nonneg _) (by norm_num)
      _ ≤ 2 := by norm_num
  have A0 : 0 ≤ angle x y z := arccos_nonneg _
  have sh := shr32 (Nat.sub (Nat.add r.al (Nat.mul Y p)) (Nat.mul 4294967296 p))
  generalize Nat.shiftRight (Nat.sub (Nat.add r.al (Nat.mul Y p)) (Nat.mul 4294967296 p)) 32 = a at *
  obtain ⟨n1, n2⟩ := abs_le.mp near
  obtain ⟨m1, m2⟩ := abs_le.mp at1
  obtain ⟨o1, o2⟩ := abs_le.mp hr.al
  obtain ⟨p2, p3⟩ := abs_le.mp p1
  -- the exact value
  have big : |(r.al : ℝ) / 4294967296 + η * p - angle x y z * 4294967296| ≤ 79 := by
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨b1, b2⟩ := abs_le.mp big
  have val : ((r.al : ℝ) + Y * p - 4294967296 * p) = ((r.al : ℝ) / 4294967296 + η * p) * 4294967296 := by rw [Yη]; ring
  rcases le_total (4294967296 * p) (r.al + Y * p) with q | q
  · simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at sh
    rw [Nat.cast_sub q] at sh
    push_cast at sh
    rw [val] at sh
    rw [abs_le]; constructor <;> linarith [sh.1, sh.2]
  · simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at sh
    rw [Nat.sub_eq_zero_of_le q] at sh
    have q' : (r.al : ℝ) + Y * p ≤ 4294967296 * p := by exact_mod_cast q
    have an : (0:ℝ) ≤ a := Nat.cast_nonneg a
    push_cast at sh
    have a0 : (a : ℝ) = 0 := by linarith [sh.1]
    have b3 : (r.al : ℝ) / 4294967296 + η * p ≤ 0 := by linarith
    rw [abs_le]; constructor <;> linarith

/-! ## the square root -/

/-- **the angle of a corner**: `T = 2^60 (x - y z + 1)`, `s` the approximate root of `2^120 D` -/
theorem ang_sound {r : Rf} {j : ℕ} (hr : RfOk r j) {x y z : ℝ} (g : Good x y z) {s T : ℕ} (s0 : 0 < s) (hT : (T : ℝ) = (x - y * z) * 1152921504606846976 + 1152921504606846976)
    (h1 : (s : ℝ) ^ 2 ≤ D x y z * 1152921504606846976 ^ 2 * (1 + 1 / 1073741824)) (h2 : D x y z * 1152921504606846976 ^ 2 ≤ (s : ℝ) ^ 2 * (1 + 1 / 1073741824))
    {k : ℕ → Bool} (h : ang r s T k = true) : ∃ a : ℕ, |(a : ℝ) - angle x y z * 4294967296| ≤ 80 ∧ k a = true := by
  unfold ang at h
  have hC := hr.C
  cases o : r.o with
  | false =>
    rw [o] at h hC
    have hC : (r.C : ℝ) = (dir8 j).1 := by simpa using hC
    have h : angA r s T k = true := h
    unfold angA at h
    refine ang2_sound (den := Nat.sub (Nat.add (Nat.mul T r.C) (Nat.mul s r.S)) r.d0) (N := Nat.sub (Nat.add (Nat.add (Nat.mul s r.C) r.n0) (Nat.sub (Nat.add (Nat.mul T r.C) (Nat.mul s r.S)) r.d0)) (Nat.mul T r.S))
      hr g s0 h1 h2 (fun n => ?_) (fun n => ?_) h
    · simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at n ⊢
      have le : r.d0 ≤ T * r.C + s * r.S := by omega
      rw [Nat.cast_sub le, hr.d0]; push_cast
      rw [hT, hC, hr.S]; ring
    · generalize Nat.sub (Nat.add (Nat.mul T r.C) (Nat.mul s r.S)) r.d0 = den at n ⊢
      simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at n ⊢
      have le : T * r.S ≤ s * r.C + r.n0 + den := by omega
      rw [Nat.cast_sub le, hr.n0]; push_cast
      rw [hT, hC, hr.S]; ring
  | true =>
    rw [o] at h hC
    have hC : (r.C : ℝ) = -(dir8 j).1 := by have : -(r.C : ℝ) = (dir8 j).1 := by simpa using hC
                                            linarith
    have h : angO r s T k = true := h
    unfold angO at h
    refine ang2_sound (den := Nat.sub (Nat.add (Nat.mul s r.S) r.d0) (Nat.mul T r.C)) (N := Nat.sub (Nat.add r.n0 (Nat.sub (Nat.add (Nat.mul s r.S) r.d0) (Nat.mul T r.C))) (Nat.add (Nat.mul T r.S) (Nat.mul s r.C)))
      hr g s0 h1 h2 (fun n => ?_) (fun n => ?_) h
    · simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at n ⊢
      have le : T * r.C ≤ s * r.S + r.d0 := by omega
      rw [Nat.cast_sub le, hr.d0]; push_cast
      rw [hT, hC, hr.S]; ring
    · generalize Nat.sub (Nat.add (Nat.mul s r.S) r.d0) (Nat.mul T r.C) = den at n ⊢
      simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at n ⊢
      have le : T * r.S + s * r.C ≤ r.n0 + den := by omega
      rw [Nat.cast_sub le, hr.n0]; push_cast
      rw [hT, hC, hr.S]; ring

theorem rt_sound {d s : ℕ} {k : ℕ → Bool} (d0 : 0 < d) (h : rt d s k = true) : ∃ s' : ℕ, 0 < s' ∧ (s' : ℝ) ^ 2 ≤ d * (1 + 1 / 1073741824) ∧ (d : ℝ) ≤ (s' : ℝ) ^ 2 * (1 + 1 / 1073741824) ∧ k s' = true := by
  unfold rt rt1 rt2 at h
  simp only [nd_true, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨_, ?_, ?_, ?_, h3⟩
  all_goals generalize Nat.shiftRight (Nat.add _ (Nat.div d _)) 1 = r at *
  · refine Nat.pos_of_ne_zero fun e => ?_
    rw [e] at h2
    simp at h2
    omega
  · have e : Nat.shiftRight d 30 = d / 1073741824 := Nat.shiftRight_eq_div_pow d 30
    have : ((d / 1073741824 : ℕ) : ℝ) ≤ d / 1073741824 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := d) (n := 1073741824)
    have h1' : ((r * r : ℕ) : ℝ) ≤ ((d + d / 1073741824 : ℕ) : ℝ) := by rw [e] at h1; exact_mod_cast h1
    push_cast at h1'
    have : ((r : ℝ)) ^ 2 = r * r := sq _
    push_cast at *
    linarith
  · have e : Nat.shiftRight (Nat.mul r r) 30 = r * r / 1073741824 := Nat.shiftRight_eq_div_pow _ 30
    have : ((r * r / 1073741824 : ℕ) : ℝ) ≤ ((r * r : ℕ) : ℝ) / 1073741824 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := r * r) (n := 1073741824)
    have h2' : (d : ℝ) ≤ ((r * r + r * r / 1073741824 : ℕ) : ℝ) := by rw [e] at h2; exact_mod_cast h2
    have q : ((r : ℝ)) ^ 2 = r * r := sq _
    push_cast at *
    linarith

end Lines.TriS
#print axioms Lines.TriS.ang_sound
#print axioms Lines.TriS.rt_sound
