import Tammes.Lib
import Tammes.FaceTabK

/-! # Soundness of the fixed point intervals of `FaceTabK` -/
namespace Tammes.FaceK

theorem force_eq {α : Type} (e : ℕ) (f : ℕ → α) : force e f = f e := rfl
theorem forceI_eq {α : Type} (e : ℤ) (f : ℤ → α) : forceI e f = f e := by cases e <;> rfl
theorem forceV_eq {α : Type} (e : Iv) (f : Iv → α) : forceV e f = f e := by unfold forceV; rw [forceI_eq, force_eq]
theorem forceZ_eq {α : Type} (e : Z) (f : Z → α) : forceZ e f = f e := by unfold forceZ; rw [forceI_eq, forceI_eq, force_eq]
theorem and2_iff {a b : Bool} : and2 a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [and2]
theorem leI_iff {a b : ℤ} : leI a b = true ↔ a ≤ b := by
  unfold leI
  constructor
  · intro h
    by_contra c
    have : b - a < 0 := by omega
    obtain ⟨n, hn⟩ := Int.eq_negSucc_of_lt_zero this
    rw [show Int.sub b a = b - a from rfl, hn] at h
    simp at h
  · intro h
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
    rw [show Int.sub b a = b - a from rfl, hn]; rfl
theorem all_iff {n : ℕ} {f : ℕ → Bool} : all n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [all]
  | succ n ih =>
    have : all (n + 1) f = and2 (f n) (all n f) := rfl
    rw [this, and2_iff, ih]
    constructor
    · rintro ⟨h, k⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · exact k i h'
      · exact h
    · intro h; exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

/-- `x` lies in the interval -/
def Mem (x : ℝ) (I : Iv) : Prop := |x * 2 ^ 30 - (I.m : ℝ)| ≤ (I.r : ℝ)

theorem step {x : ℝ} {e : Iv} {f : Iv → Bool} (h : forceV e f = true) (m : Mem x e) : ∃ v, Mem x v ∧ f v = true :=
  ⟨e, m, by rwa [forceV_eq] at h⟩

theorem mem_iff {x : ℝ} {I : Iv} : Mem x I ↔ (I.m : ℝ) - I.r ≤ x * 2 ^ 30 ∧ x * 2 ^ 30 ≤ I.m + I.r := by
  unfold Mem; rw [abs_le]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

theorem Mem.congr {x y : ℝ} {I : Iv} (h : Mem x I) (e : x = y) : Mem y I := e ▸ h

theorem mem_add {x y : ℝ} {I J : Iv} (hx : Mem x I) (hy : Mem y J) : Mem (x + y) (add I J) := by
  rw [mem_iff] at *
  have e1 : ((add I J).m : ℝ) = I.m + J.m := by show ((I.m + J.m : ℤ) : ℝ) = _; push_cast; rfl
  have e2 : ((add I J).r : ℝ) = I.r + J.r := by show ((I.r + J.r : ℕ) : ℝ) = _; push_cast; rfl
  rw [e1, e2]; constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
theorem mem_sub {x y : ℝ} {I J : Iv} (hx : Mem x I) (hy : Mem y J) : Mem (x - y) (sub I J) := by
  rw [mem_iff] at *
  have e1 : ((sub I J).m : ℝ) = I.m - J.m := by show ((I.m - J.m : ℤ) : ℝ) = _; push_cast; rfl
  have e2 : ((sub I J).r : ℝ) = I.r + J.r := by show ((I.r + J.r : ℕ) : ℝ) = _; push_cast; rfl
  rw [e1, e2]; constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
theorem mem_scl (c : ℤ) {x : ℝ} {I : Iv} (hx : Mem x I) : Mem (c * x) (scl c I) := by
  unfold Mem at *
  have e1 : ((scl c I).m : ℝ) = c * I.m := by show ((c * I.m : ℤ) : ℝ) = _; push_cast; rfl
  have e2 : ((scl c I).r : ℝ) = |(c : ℝ)| * I.r := by
    show ((c.natAbs * I.r : ℕ) : ℝ) = _; push_cast; rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e1, e2, show (c : ℝ) * x * 2 ^ 30 - c * I.m = c * (x * 2 ^ 30 - I.m) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
theorem mem_cst (c : ℤ) : Mem (c : ℝ) (cst c) := by
  unfold Mem
  have e1 : ((cst c).m : ℝ) = c * 2 ^ 30 := by show ((c * 1073741824 : ℤ) : ℝ) = _; push_cast; norm_num
  rw [e1]; simp [cst]
theorem mem_one : Mem 1 (cst 1) := by simpa using mem_cst 1

theorem sh_bd (x : ℤ) : ((Int.shiftRight x 30 : ℤ) : ℝ) ≤ x / 2 ^ 30 ∧ (x : ℝ) / 2 ^ 30 < (Int.shiftRight x 30 : ℤ) + 1 := by
  have e : Int.shiftRight x 30 = x / 1073741824 := by
    have := Int.shiftRight_eq_div_pow x 30; norm_num at this; exact this
  rw [e]
  have a : 1073741824 * (x / 1073741824) ≤ x := by omega
  have b : x < 1073741824 * (x / 1073741824) + 1073741824 := by omega
  have a' : (1073741824 : ℝ) * ((x / 1073741824 : ℤ) : ℝ) ≤ x := by exact_mod_cast a
  have b' : (x : ℝ) < 1073741824 * ((x / 1073741824 : ℤ) : ℝ) + 1073741824 := by exact_mod_cast b
  norm_num
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith
theorem shN_bd (x k : ℕ) : (x : ℝ) / 2 ^ k < (Nat.shiftRight x k : ℕ) + 1 := by
  have e : Nat.shiftRight x k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k
  rw [e, div_lt_iff₀ (by positivity)]
  have := Nat.lt_div_mul_add (a := x) (b := 2 ^ k) (by positivity)
  have t : x < (x / 2 ^ k + 1) * 2 ^ k := by nlinarith
  exact_mod_cast t

theorem mem_mul {x y : ℝ} {I J : Iv} (hx : Mem x I) (hy : Mem y J) : Mem (x * y) (mul I J) := by
  unfold Mem at *
  set X := x * 2 ^ 30 with hX
  set Y := y * 2 ^ 30 with hY
  have e : x * y * 2 ^ 30 = X * Y / 2 ^ 30 := by rw [hX, hY]; ring
  have k : |X * Y - I.m * J.m| ≤ |(I.m : ℝ)| * J.r + I.r * (|(J.m : ℝ)| + J.r) := by
    have : X * Y - I.m * J.m = I.m * (Y - J.m) + (X - I.m) * Y := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have yb : |Y| ≤ |(J.m : ℝ)| + J.r := by
      calc |Y| = |(J.m : ℝ) + (Y - J.m)| := by ring_nf
        _ ≤ |(J.m : ℝ)| + |Y - J.m| := abs_add_le _ _
        _ ≤ _ := by linarith
    exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _)) (mul_le_mul hx yb (abs_nonneg _) (Nat.cast_nonneg _))
  have s := sh_bd (I.m * J.m)
  have r := shN_bd (I.m.natAbs * J.r + I.r * (J.m.natAbs + J.r)) 30
  have r1 : ((mul I J).r : ℝ) = (Nat.shiftRight (I.m.natAbs * J.r + I.r * (J.m.natAbs + J.r)) 30 : ℕ) + 2 := by
    show ((Nat.shiftRight (I.m.natAbs * J.r + I.r * (J.m.natAbs + J.r)) 30 + 2 : ℕ) : ℝ) = _; push_cast; rfl
  have r2 : ((mul I J).m : ℝ) = (Int.shiftRight (I.m * J.m) 30 : ℤ) := rfl
  rw [e, r1, r2]
  push_cast at r s
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at r
  rw [abs_le] at k ⊢
  have k1 := div_le_div_of_nonneg_right k.1 (show (0 : ℝ) ≤ 2 ^ 30 by norm_num)
  have k2 := div_le_div_of_nonneg_right k.2 (show (0 : ℝ) ≤ 2 ^ 30 by norm_num)
  rw [neg_div, sub_div] at k1
  rw [sub_div] at k2
  constructor <;> linarith [s.1, s.2]

theorem pos_iff {I : Iv} (h : pos I = true) : (0 : ℝ) < (I.m : ℝ) - I.r := by
  unfold pos at h
  rw [leI_iff] at h
  have : ((I.r + 1 : ℕ) : ℤ) ≤ I.m := h
  have q : (((I.r + 1 : ℕ) : ℤ) : ℝ) ≤ (I.m : ℝ) := by exact_mod_cast this
  push_cast at q; linarith
theorem Mem.pos {x : ℝ} {I : Iv} (hx : Mem x I) (h : pos I = true) : 0 < x := by
  have := pos_iff h; rw [mem_iff] at hx; nlinarith [hx.1]

theorem mem_inv {x : ℝ} {I : Iv} (hx : Mem x I) (h : FaceK.pos I = true) : Mem (x⁻¹) (inv I) := by
  have p := pos_iff h
  have x0 := hx.pos h
  obtain ⟨n, hn⟩ : ∃ n : ℕ, I.m = n := Int.eq_ofNat_of_zero_le (by
    have : (0 : ℝ) < I.m := by linarith [show (0 : ℝ) ≤ I.r from Nat.cast_nonneg _]
    exact le_of_lt (by exact_mod_cast this))
  have mn : (I.m : ℝ) = n := by rw [hn]; simp
  rw [mn] at p
  have rn : I.r < n := by have : (I.r : ℝ) < n := by linarith
                          exact_mod_cast this
  have tn : Int.toNat I.m = n := by rw [hn]; rfl
  unfold Mem at hx ⊢
  set X := x * 2 ^ 30 with hX
  have X0 : 0 < X := by positivity
  have e : x⁻¹ * 2 ^ 30 = 2 ^ 60 / X := by rw [hX]; field_simp
  have e1 : ((inv I).m : ℝ) = ((2 ^ 60 / n : ℕ) : ℝ) := by
    show (((1152921504606846976 / Int.toNat I.m : ℕ) : ℤ) : ℝ) = _; rw [tn, Int.cast_natCast]; norm_num
  have e2 : ((inv I).r : ℝ) = ((2 ^ 60 * I.r / (n * (n - I.r)) : ℕ) : ℝ) + 2 := by
    show ((1152921504606846976 * I.r / (Int.toNat I.m * (Int.toNat I.m - I.r)) + 2 : ℕ) : ℝ) = _; rw [tn]; push_cast; norm_num
  have dv : ∀ a b : ℕ, 0 < b → ((a / b : ℕ) : ℝ) ≤ a / b ∧ (a : ℝ) / b < ((a / b : ℕ) : ℝ) + 1 := fun a b hb => by
    have b0 : (0 : ℝ) < b := by exact_mod_cast hb
    refine ⟨Nat.cast_div_le, ?_⟩
    rw [div_lt_iff₀ b0]
    have := Nat.lt_div_mul_add (a := a) hb
    have t : a < (a / b + 1) * b := by nlinarith
    exact_mod_cast t
  have n0 : 0 < n := by omega
  have d1 := dv (2 ^ 60) n n0
  have d2 := dv (2 ^ 60 * I.r) (n * (n - I.r)) (Nat.mul_pos n0 (by omega))
  rw [e, e1, e2]
  push_cast [Nat.cast_sub rn.le] at d1 d2 ⊢
  rw [mn] at hx
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have key : |2 ^ 60 / X - 2 ^ 60 / (n : ℝ)| ≤ 2 ^ 60 * (I.r : ℝ) / ((n : ℝ) * ((n : ℝ) - (I.r : ℝ))) := by
    have : 2 ^ 60 / X - 2 ^ 60 / (n : ℝ) = 2 ^ 60 * ((n - X) / (X * n)) := by field_simp
    rw [this, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < X * n), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have xb : (n : ℝ) - I.r ≤ X := by linarith [(abs_le.mp hx).1]
    rw [abs_sub_comm]
    calc |X - n| / (X * n) ≤ (I.r : ℝ) / (X * n) := by gcongr
      _ ≤ (I.r : ℝ) / ((n : ℝ) * ((n : ℝ) - (I.r : ℝ))) := by
        refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
        rw [mul_comm]; gcongr
  rw [abs_le] at key ⊢
  constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, key.1, key.2]

theorem stepInv {x : ℝ} {e : Iv} {f : Iv → Bool} (h : invK e f = true) (m : Mem x e) : 0 < x ∧ ∃ v, Mem x⁻¹ v ∧ f v = true := by
  unfold invK at h
  rw [and2_iff, forceV_eq] at h
  exact ⟨m.pos h.1, _, mem_inv m h.1, h.2⟩

theorem natAbs_cast (z : ℤ) : ((Int.natAbs z : ℕ) : ℝ) = |(z : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

/-- a point between two points -/
theorem mem_hull {x y z : ℝ} {a b : ℤ} {w : ℕ} (hx : |x * 2 ^ 30 - (a : ℝ)| ≤ (w : ℝ)) (hy : |y * 2 ^ 30 - (b : ℝ)| ≤ (w : ℝ))
    (h : (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)) : Mem z (hull a b w) := by
  unfold Mem
  have e1 : ((hull a b w).m : ℝ) = (Int.shiftRight (a + b) 1 : ℤ) := rfl
  have e2 : ((hull a b w).r : ℝ) = (Nat.shiftRight (b - a).natAbs 1 : ℕ) + 1 + w := by
    show ((Nat.shiftRight (b - a).natAbs 1 + 1 + w : ℕ) : ℝ) = _; push_cast; rfl
  have s1 : ((Int.shiftRight (a + b) 1 : ℤ) : ℝ) ≤ (a + b) / 2 ∧ ((a : ℝ) + b) / 2 ≤ (Int.shiftRight (a + b) 1 : ℤ) + 1 / 2 := by
    have e : Int.shiftRight (a + b) 1 = (a + b) / 2 ^ 1 := Int.shiftRight_eq_div_pow _ 1
    norm_num at e
    rw [e]
    have t1 : 2 * ((a + b) / 2) ≤ a + b := by omega
    have t2 : a + b ≤ 2 * ((a + b) / 2) + 1 := by omega
    have t1' : (2 : ℝ) * (((a + b) / 2 : ℤ) : ℝ) ≤ a + b := by exact_mod_cast t1
    have t2' : (a : ℝ) + b ≤ 2 * (((a + b) / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast t2
    constructor <;> linarith
  have s2 : |(b : ℝ) - a| / 2 ≤ (Nat.shiftRight (b - a).natAbs 1 : ℕ) + 1 / 2 := by
    have e : Nat.shiftRight (b - a).natAbs 1 = (b - a).natAbs / 2 ^ 1 := Nat.shiftRight_eq_div_pow _ 1
    rw [e]
    have t : (b - a).natAbs ≤ 2 * ((b - a).natAbs / 2 ^ 1) + 1 := by omega
    have t' : (((b - a).natAbs : ℕ) : ℝ) ≤ 2 * (((b - a).natAbs / 2 ^ 1 : ℕ) : ℝ) + 1 := by exact_mod_cast t
    rw [natAbs_cast] at t'; push_cast at t' ⊢; linarith
  rw [e1, e2]
  rw [abs_le] at *
  have c1 := neg_abs_le ((b : ℝ) - a)
  have c2 := le_abs_self ((b : ℝ) - a)
  constructor <;> rcases h with h | h <;> nlinarith [s1.1, s1.2, hx.1, hx.2, hy.1, hy.2, h.1, h.2]
end Tammes.FaceK
