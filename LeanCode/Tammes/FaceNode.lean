import Tammes.FaceSec

/-! # Soundness of the nodes: points of the unit circle, `arctan`, the values of the four functions at the nodes -/
noncomputable section
namespace Tammes.FaceK
open Tammes.Face Real

/-! ### Points of the unit circle -/
def Zc (z : Z) : ℂ := ((z.c : ℝ) : ℂ) + ((z.s : ℝ) : ℂ) * Complex.I
def ZOK (φ : ℝ) (z : Z) : Prop := ‖Zc z - 2 ^ 60 * Complex.exp (φ * Complex.I)‖ ≤ (z.e : ℝ)
theorem parts {X Y r : ℝ} (h : ‖(X : ℂ) + (Y : ℂ) * Complex.I‖ ≤ r) : |X| ≤ r ∧ |Y| ≤ r := by
  have a := (Complex.abs_re_le_norm _).trans h
  have b := (Complex.abs_im_le_norm _).trans h
  simp at a b
  exact ⟨a, b⟩
theorem norm_parts (X Y : ℝ) : ‖(X : ℂ) + (Y : ℂ) * Complex.I‖ ≤ |X| + |Y| := by
  have := Complex.norm_le_abs_re_add_abs_im ((X : ℂ) + (Y : ℂ) * Complex.I)
  simpa using this

theorem sh60 (x : ℤ) : |((Int.shiftRight x 60 : ℤ) : ℝ) - x / 2 ^ 60| ≤ 1 := by
  have e : Int.shiftRight x 60 = x / 1152921504606846976 := by
    have := Int.shiftRight_eq_div_pow x 60; norm_num at this; exact this
  rw [e]
  have a : 1152921504606846976 * (x / 1152921504606846976) ≤ x := by omega
  have b : x < 1152921504606846976 * (x / 1152921504606846976) + 1152921504606846976 := by omega
  have a' : (1152921504606846976 : ℝ) * ((x / 1152921504606846976 : ℤ) : ℝ) ≤ x := by exact_mod_cast a
  have b' : (x : ℝ) < 1152921504606846976 * ((x / 1152921504606846976 : ℤ) : ℝ) + 1152921504606846976 := by exact_mod_cast b
  have c : (x : ℝ) / 2 ^ 60 = x / 1152921504606846976 := by norm_num
  rw [c, abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ (by norm_num)]; linarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by norm_num)]; linarith

theorem ZOK.mul {φ ψ : ℝ} {z w : Z} (hz : ZOK φ z) (hw : ZOK ψ w) : ZOK (φ + ψ) (cmul z w) := by
  unfold ZOK at *
  set a := Complex.exp (φ * Complex.I) with ha
  set b := Complex.exp (ψ * Complex.I) with hb
  have na : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have nb : ‖b‖ = 1 := Complex.norm_exp_ofReal_mul_I ψ
  have e : Complex.exp ((φ + ψ : ℝ) * Complex.I) = a * b := by rw [ha, hb, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [e]
  have r1 := sh60 (z.c * w.c - z.s * w.s)
  have r2 := sh60 (z.c * w.s + z.s * w.c)
  set x := ((Int.shiftRight (z.c * w.c - z.s * w.s) 60 : ℤ) : ℝ) - ((z.c * w.c - z.s * w.s : ℤ) : ℝ) / 2 ^ 60 with hx
  set y := ((Int.shiftRight (z.c * w.s + z.s * w.c) 60 : ℤ) : ℝ) - ((z.c * w.s + z.s * w.c : ℤ) : ℝ) / 2 ^ 60 with hy
  have f1 : (((cmul z w).c : ℤ) : ℝ) = ((z.c * w.c - z.s * w.s : ℤ) : ℝ) / 2 ^ 60 + x := by
    rw [hx]; show ((Int.shiftRight (z.c * w.c - z.s * w.s) 60 : ℤ) : ℝ) = _; ring
  have f2 : (((cmul z w).s : ℤ) : ℝ) = ((z.c * w.s + z.s * w.c : ℤ) : ℝ) / 2 ^ 60 + y := by
    rw [hy]; show ((Int.shiftRight (z.c * w.s + z.s * w.c) 60 : ℤ) : ℝ) = _; ring
  have k : Zc (cmul z w) - 2 ^ 60 * (a * b) = ((Zc z - 2 ^ 60 * a) * (Zc w - 2 ^ 60 * b)) / 2 ^ 60 + (Zc z - 2 ^ 60 * a) * b + a * (Zc w - 2 ^ 60 * b)
      + ((x : ℂ) + y * Complex.I) := by
    have : Zc (cmul z w) = Zc z * Zc w / 2 ^ 60 + ((x : ℂ) + y * Complex.I) := by
      unfold Zc; rw [f1, f2]; push_cast
      have := Complex.I_sq
      field_simp
      linear_combination (-(z.s : ℂ) * w.s) * this
    rw [this]; field_simp; ring
  rw [k]
  have n1 : ‖(x : ℂ) + y * Complex.I‖ ≤ 2 := by
    have := norm_parts x y
    linarith
  have n2 : ‖((Zc z - 2 ^ 60 * a) * (Zc w - 2 ^ 60 * b)) / 2 ^ 60‖ ≤ (z.e * w.e : ℝ) / 2 ^ 60 := by
    rw [norm_div, norm_mul]
    have : ‖(2 : ℂ) ^ 60‖ = 2 ^ 60 := by rw [norm_pow]; norm_num
    rw [this]; gcongr
  have n3 : ‖(Zc z - 2 ^ 60 * a) * b‖ ≤ z.e := by rw [norm_mul, nb, mul_one]; exact hz
  have n4 : ‖a * (Zc w - 2 ^ 60 * b)‖ ≤ w.e := by rw [norm_mul, na, one_mul]; exact hw
  have s := shN_bd (z.e * w.e) 60
  have e2 : (((cmul z w).e : ℕ) : ℝ) = z.e + w.e + (Nat.shiftRight (z.e * w.e) 60 : ℕ) + 3 := by
    show ((z.e + w.e + Nat.shiftRight (z.e * w.e) 60 + 3 : ℕ) : ℝ) = _; push_cast; rfl
  rw [e2]
  push_cast at s
  refine (norm_add_le _ _).trans ?_
  have t := norm_add₃_le (a := ((Zc z - 2 ^ 60 * a) * (Zc w - 2 ^ 60 * b)) / 2 ^ 60) (b := (Zc z - 2 ^ 60 * a) * b) (c := a * (Zc w - 2 ^ 60 * b))
  refine (add_le_add (t.trans (add_le_add (add_le_add n2 n3) n4)) n1).trans ?_
  linarith

theorem ZOK.cs {φ : ℝ} {z : Z} (h : ZOK φ z) : |(z.c : ℝ) - 2 ^ 60 * cos φ| ≤ (z.e : ℝ) ∧ |(z.s : ℝ) - 2 ^ 60 * sin φ| ≤ (z.e : ℝ) := by
  unfold ZOK at h
  have e : Zc z - 2 ^ 60 * Complex.exp (φ * Complex.I) = (((z.c : ℝ) - 2 ^ 60 * cos φ : ℝ) : ℂ) + (((z.s : ℝ) - 2 ^ 60 * sin φ : ℝ) : ℂ) * Complex.I := by
    unfold Zc; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  rw [e] at h
  exact parts h

theorem ZOK.of {φ x y : ℝ} {z : Z} (hc : |(z.c : ℝ) - 2 ^ 60 * cos φ| ≤ x) (hs : |(z.s : ℝ) - 2 ^ 60 * sin φ| ≤ y) (h : x + y ≤ (z.e : ℝ)) : ZOK φ z := by
  unfold ZOK
  have e : Zc z - 2 ^ 60 * Complex.exp (φ * Complex.I) = (((z.c : ℝ) - 2 ^ 60 * cos φ : ℝ) : ℂ) + (((z.s : ℝ) - 2 ^ 60 * sin φ : ℝ) : ℂ) * Complex.I := by
    unfold Zc; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  rw [e]
  exact (norm_parts _ _).trans (by linarith)

theorem ZOK.neg {φ : ℝ} {z : Z} (h : ZOK φ z) : ZOK (-φ) ⟨z.c, Int.neg z.s, z.e⟩ := by
  obtain ⟨a, b⟩ := h.cs
  unfold ZOK at *
  have e : Zc ⟨z.c, Int.neg z.s, z.e⟩ - 2 ^ 60 * Complex.exp ((-φ : ℝ) * Complex.I) = (starRingEnd ℂ) (Zc z - 2 ^ 60 * Complex.exp (φ * Complex.I)) := by
    unfold Zc
    rw [show ((Int.neg z.s : ℤ) : ℝ) = -(z.s : ℝ) by show ((-z.s : ℤ) : ℝ) = _; push_cast; rfl]
    rw [map_sub, map_mul, map_add, map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_pow, Complex.ofReal_neg]
    rw [show (starRingEnd ℂ) 2 = 2 from Complex.conj_ofNat 2]
    push_cast; ring_nf
  rw [e, Complex.norm_conj]; exact h

theorem zok_one : ZOK 0 ⟨1152921504606846976, 0, 0⟩ :=
  ZOK.of (x := 0) (y := 0) (by norm_num) (by norm_num) (by norm_num)

theorem zok_third : ZOK (π / 3) ⟨576460752303423488, 998459311558907193, 3⟩ := by
  refine ZOK.of (x := 0) (y := 1) ?_ ?_ (by norm_num)
  · rw [cos_pi_div_three]; norm_num
  · rw [sin_pi_div_three]
    have h : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
    have p : 0 ≤ √3 := sqrt_nonneg 3
    rw [abs_le]; push_cast
    constructor <;> nlinarith

theorem cpow_sound {φ : ℝ} {z : Z} (hz : ZOK φ z) (n : ℕ) : ∀ {ψ : ℝ} {w : Z} (_ : ZOK ψ w) {f : Z → Bool}, cpow z n w f = true →
    ∃ v, ZOK (ψ + n * φ) v ∧ f v = true := by
  induction n with
  | zero => intro ψ w hw f h; exact ⟨w, by simpa using hw, h⟩
  | succ n ih =>
    intro ψ w hw f h
    have h' : forceZ (cmul z w) (fun w => cpow z n w f) = true := h
    rw [forceZ_eq] at h'
    obtain ⟨v, hv, hf⟩ := ih (hz.mul hw) h'
    refine ⟨v, ?_, hf⟩
    rwa [show φ + ψ + n * φ = ψ + (n + 1 : ℕ) * φ by push_cast; ring] at hv

/-! ### The function `arctan` -/
def aT (y : ℝ) : ℝ := y * (1 + y ^ 2 * (-1 / 3 + y ^ 2 * (1 / 5 + y ^ 2 * (-1 / 7 + y ^ 2 * (1 / 9 + y ^ 2 * (-1 / 11))))))

theorem arctan_pos_bd {y : ℝ} (h : 0 ≤ y) : aT y ≤ arctan y ∧ arctan y ≤ aT y + y ^ 13 / 13 := by
  have d : ∀ t, HasDerivAt aT ((1 - t ^ 12) / (1 + t ^ 2)) t := fun t => by
    have e : aT = fun y => y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7 + y ^ 9 / 9 - y ^ 11 / 11 := by funext y; unfold aT; ring
    rw [e]
    refine ((((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add ((hasDerivAt_pow 5 t).div_const 5)).sub
      ((hasDerivAt_pow 7 t).div_const 7)).add ((hasDerivAt_pow 9 t).div_const 9)).sub ((hasDerivAt_pow 11 t).div_const 11)).congr_deriv ?_
    have : 1 + t ^ 2 ≠ 0 := by positivity
    push_cast; field_simp; ring
  have mono : ∀ (f f' : ℝ → ℝ), f 0 = 0 → (∀ t, HasDerivAt f (f' t) t) → (∀ t, 0 ≤ f' t) → 0 ≤ f y := fun f f' h0 hd hp => by
    rw [← h0]
    exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) (fun t => by rw [(hd t).deriv]; exact hp t) h
  constructor
  · have := mono (fun t => arctan t - aT t) _ (by simp [aT]) (fun t => (hasDerivAt_arctan t).sub (d t)) (fun t => by
      rw [← sub_div]; exact div_nonneg (by nlinarith [sq_nonneg (t ^ 6)]) (by positivity))
    linarith
  · have := mono (fun t => aT t + t ^ 13 / 13 - arctan t) _ (by simp [aT])
      (fun t => ((d t).add ((hasDerivAt_pow 13 t).div_const 13)).sub (hasDerivAt_arctan t)) (fun t => by
        have : 0 < 1 + t ^ 2 := by positivity
        have e : (1 - t ^ 12) / (1 + t ^ 2) + ((13 : ℕ) : ℝ) * t ^ (13 - 1) / 13 - 1 / (1 + t ^ 2) = t ^ 14 / (1 + t ^ 2) := by push_cast; field_simp; ring
        rw [e]; positivity)
    linarith

theorem arctan_bd {y : ℝ} (h : |y| ≤ 3 / 10) : |arctan y - aT y| ≤ 14 / 2 ^ 30 := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 3 / 10 → |arctan y - aT y| ≤ 14 / 2 ^ 30 := fun y h0 h1 => by
    obtain ⟨a, b⟩ := arctan_pos_bd h0
    have : y ^ 13 ≤ (3 / 10) ^ 13 := pow_le_pow_left₀ h0 h1 13
    rw [abs_le]; norm_num at this ⊢; constructor <;> linarith
  rcases le_total 0 y with p | p
  · exact key y p ((le_abs_self y).trans h)
  · have := key (-y) (by linarith) ((neg_le_abs y).trans h)
    rw [arctan_neg, show aT (-y) = -aT y by unfold aT; ring] at this
    rwa [show -arctan y - -aT y = -(arctan y - aT y) by ring, abs_neg] at this

def ct (g : ℝ) : ℝ := cos g / sin g

theorem om_split {S Q g : ℝ} (hg : 0 < g) (hg' : g < π) (h : 0 < Face.p2 S Q) :
    omF S (ct g) Q = π / 2 - g + arctan (ct g * (1 - kap S Q) * (kap S Q + ct g * ct g)⁻¹) := by
  have k0 := kap_pos h
  have a : arctan (ct g) = π / 2 - g := by
    rw [← arctan_tan (x := π / 2 - g) (by linarith) (by linarith), tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div, ct]
  rw [← a]
  unfold omF
  generalize ct g = P at *
  generalize kap S Q = K at *
  have D : 0 < K + P * P := by nlinarith [mul_self_nonneg P]
  rw [arctan_add]
  · congr 1
    have : 1 - P * (P * (1 - K) * (K + P * P)⁻¹) = K * (1 + P * P) / (K + P * P) := by field_simp; ring
    rw [this]
    have q : (1 : ℝ) + P * P ≠ 0 := by nlinarith [mul_self_nonneg P]
    field_simp; ring
  · rw [← mul_assoc, ← div_eq_mul_inv, div_lt_one D]
    nlinarith [mul_nonneg k0.le (mul_self_nonneg P)]

/-! ### The nodes -/
theorem near_sound {h : ℤ} {I : Iv} {w : ℕ} {x : ℝ} (hn : near h I w = true) (hx : Mem x I) : |x * 2 ^ 30 - (h : ℝ)| ≤ (w : ℝ) := by
  have a : (h - I.m).natAbs + I.r ≤ w := Nat.le_of_ble_eq_true hn
  have a' : (((h - I.m).natAbs : ℕ) : ℝ) + I.r ≤ w := by exact_mod_cast a
  rw [natAbs_cast] at a'; push_cast at a'
  unfold Mem at hx
  rw [abs_le] at *
  have := neg_abs_le ((h : ℝ) - I.m)
  have := le_abs_self ((h : ℝ) - I.m)
  constructor <;> linarith [hx.1, hx.2]

theorem sh10 (x : ℤ) : |((Int.shiftRight x 10 : ℤ) : ℝ) - x / 2 ^ 10| ≤ 1 := by
  have e : Int.shiftRight x 10 = x / 1024 := by
    have := Int.shiftRight_eq_div_pow x 10; norm_num at this; exact this
  rw [e]
  have a : 1024 * (x / 1024) ≤ x := by omega
  have b : x < 1024 * (x / 1024) + 1024 := by omega
  have a' : (1024 : ℝ) * ((x / 1024 : ℤ) : ℝ) ≤ x := by exact_mod_cast a
  have b' : (x : ℝ) < 1024 * ((x / 1024 : ℤ) : ℝ) + 1024 := by exact_mod_cast b
  rw [abs_le]
  constructor <;> linarith

theorem mem_near {x : ℝ} {m : ℤ} {r : ℕ} (h : |x * 2 ^ 30 - (m : ℝ)| ≤ (r : ℝ)) : Mem x ⟨m, r⟩ := h

theorem quot_bd {p Sg C e c s : ℝ} (hc : |C - 2 ^ 60 * c| ≤ e) (hs : |Sg - 2 ^ 60 * s| ≤ e) (he : e ≤ 2 ^ 20) (s0 : 2 ^ 59 ≤ Sg) (cb : |c| ≤ 1)
    (a : |p * Sg - C * 2 ^ 30| ≤ Sg) : 0 < s ∧ |c / s * 2 ^ 30 - p| ≤ 2 := by
  have sg : 2 ^ 58 < 2 ^ 60 * s := by rw [abs_le] at hs; norm_num at *; linarith [hs.2]
  have sp : 0 < s := by norm_num at sg; linarith
  have Sp : 0 < Sg := lt_of_lt_of_le (by positivity) s0
  refine ⟨sp, ?_⟩
  have c1 : |C| ≤ 2 ^ 61 := by
    rw [abs_le] at *; norm_num at *; constructor <;> linarith [hc.1, hc.2, cb.1, cb.2]
  have hp : |p| ≤ 2 ^ 33 := by
    have k : |p| * Sg ≤ 2 ^ 33 * Sg := by
      rw [← abs_of_pos Sp, ← abs_mul, abs_of_pos Sp]
      have : p * Sg = (p * Sg - C * 2 ^ 30) + C * 2 ^ 30 := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30)]
      norm_num at *; linarith
    exact le_of_mul_le_mul_right k Sp
  have k : |p * (2 ^ 60 * s) - 2 ^ 60 * c * 2 ^ 30| ≤ Sg + 2 ^ 20 * 2 ^ 34 := by
    have : p * (2 ^ 60 * s) - 2 ^ 60 * c * 2 ^ 30 = (p * Sg - C * 2 ^ 30) + (-(p * (Sg - 2 ^ 60 * s)) + (C - 2 ^ 60 * c) * 2 ^ 30) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add a ((abs_add_le _ _).trans ?_))
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30)]
    have x1 : |p| * |Sg - 2 ^ 60 * s| ≤ 2 ^ 33 * 2 ^ 20 := mul_le_mul hp (hs.trans he) (abs_nonneg _) (by positivity)
    have x2 : |C - 2 ^ 60 * c| * 2 ^ 30 ≤ 2 ^ 20 * 2 ^ 30 := mul_le_mul_of_nonneg_right (hc.trans he) (by positivity)
    norm_num at *; linarith
  have q : c / s * 2 ^ 30 - p = -((p * (2 ^ 60 * s) - 2 ^ 60 * c * 2 ^ 30) / (2 ^ 60 * s)) := by field_simp; ring
  have pp : (0 : ℝ) < 2 ^ 60 * s := by positivity
  rw [q, abs_neg, abs_div, abs_of_pos pp, div_le_iff₀ pp]
  refine k.trans ?_
  have := (abs_le.mp hs).2
  norm_num at *; linarith

/-- the cotangent of a node -/
theorem node_P {r i : ℕ} {κ TQ : Iv} {t : ℤ} {z : Z} {g : ℝ} (h : node r i κ TQ t z = true) (hz : ZOK g z) :
    0 < sin g ∧ |ct g * 2 ^ 30 - (nd r i 0 : ℝ)| ≤ 2 := by
  unfold node at h
  simp only [forceI_eq, and2_iff] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  obtain ⟨hc, hs⟩ := hz.cs
  have e : (z.e : ℝ) ≤ 2 ^ 20 := by
    have : z.e ≤ 1048576 := Nat.le_of_ble_eq_true h1
    have t : ((z.e : ℕ) : ℝ) ≤ ((1048576 : ℕ) : ℝ) := Nat.cast_le.mpr this
    norm_num at t ⊢; exact t
  have s0 : (2 : ℝ) ^ 59 ≤ (z.s : ℝ) := by
    have := leI_iff.mp h2
    have : (576460752303423488 : ℝ) ≤ (z.s : ℝ) := by exact_mod_cast this
    norm_num; exact this
  have s0' : (0 : ℤ) ≤ z.s := le_trans (by norm_num) (leI_iff.mp h2)
  have a : |(nd r i 0 : ℝ) * (z.s : ℝ) - (z.c : ℝ) * 2 ^ 30| ≤ (z.s : ℝ) := by
    have a : (nd r i 0 * z.s - z.c * 1073741824).natAbs ≤ z.s.toNat := Nat.le_of_ble_eq_true h3
    have a1 : (((nd r i 0 * z.s - z.c * 1073741824).natAbs : ℕ) : ℝ) ≤ ((z.s.toNat : ℕ) : ℝ) := by exact_mod_cast a
    have a2 : ((z.s.toNat : ℕ) : ℝ) = (z.s : ℝ) := by
      have := Int.toNat_of_nonneg s0'
      exact_mod_cast this
    rw [natAbs_cast, a2] at a1; push_cast at a1
    norm_num at a1 ⊢; exact a1
  exact quot_bd hc hs e s0 (abs_cos_le_one g) a

/-- the values of the four functions at a node -/
theorem node_F {r i : ℕ} {κ TQ : Iv} {t : ℤ} {z : Z} {g S Q : ℝ} (h : node r i κ TQ t z = true) (hz : ZOK g z) (g0 : 0 < g) (g1 : g < π)
    (hg : g = π / 3 + t / 2 ^ 40) (hκ : Mem (kap S Q) κ) (hT : Mem (1 + Q * Q) TQ) (hp : 0 < Face.p2 S Q) (j : Fin 4) :
    |fn S (ct g) Q j * 2 ^ 30 - (nd r i (1 + j) : ℝ)| ≤ 1024 := by
  have mP := mem_near (r := 2) (by exact_mod_cast (node_P h hz).2)
  unfold node at h
  simp only [forceI_eq, and2_iff] at h
  obtain ⟨-, -, -, h⟩ := h
  obtain ⟨P, mP, h⟩ := step h mP
  unfold atn at h
  obtain ⟨P2, m1, h⟩ := step h (mem_mul mP mP)
  obtain ⟨d0, gi, m2, h⟩ := stepInv h (mem_add hκ m1)
  obtain ⟨y, my, h⟩ := step h (mem_mul (mem_mul mP (mem_sub mem_one hκ)) m2)
  obtain ⟨y2, my2, h⟩ := step h (mem_mul my my)
  have c11 : Mem (-1 / 11) ⟨-97612894, 1⟩ := by unfold Mem; rw [abs_le]; norm_num
  have c9 : Mem (1 / 9) ⟨119304647, 1⟩ := by unfold Mem; rw [abs_le]; norm_num
  have c7 : Mem (-1 / 7) ⟨-153391690, 1⟩ := by unfold Mem; rw [abs_le]; norm_num
  have c5 : Mem (1 / 5) ⟨214748364, 1⟩ := by unfold Mem; rw [abs_le]; norm_num
  have c3 : Mem (-1 / 3) ⟨-357913942, 1⟩ := by unfold Mem; rw [abs_le]; norm_num
  obtain ⟨t1, mt1, h⟩ := step h (mem_add c9 (mem_mul c11 my2))
  obtain ⟨t2, mt2, h⟩ := step h (mem_add c7 (mem_mul mt1 my2))
  obtain ⟨t3, mt3, h⟩ := step h (mem_add c5 (mem_mul mt2 my2))
  obtain ⟨t4, mt4, h⟩ := step h (mem_add c3 (mem_mul mt3 my2))
  obtain ⟨v, mv, h⟩ := step h (mem_mul (mem_add mem_one (mem_mul mt4 my2)) my)
  simp only [and2_iff] at h
  obtain ⟨hy, h⟩ := h
  have os := om_split g0 g1 hp
  set Y := ct g * (1 - kap S Q) * (kap S Q + ct g * ct g)⁻¹ with hY
  have yb : |Y| ≤ 3 / 10 := by
    have a : (y.m.natAbs + y.r : ℕ) ≤ 322122547 := Nat.le_of_ble_eq_true hy
    have a' : ((y.m.natAbs : ℕ) : ℝ) + y.r ≤ 322122547 := by exact_mod_cast a
    rw [natAbs_cast] at a'
    unfold Mem at my
    have : |Y * 2 ^ 30| ≤ 322122547 := by
      have q : Y * 2 ^ 30 = (Y * 2 ^ 30 - y.m) + y.m := by ring
      rw [q]; exact (abs_add_le _ _).trans (by linarith)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30)] at this
    norm_num at this; linarith
  have mO : Mem (omF S (ct g) Q) ⟨Int.sub (Int.add v.m 562209904) (Int.shiftRight t 10), Nat.add v.r 24⟩ := by
    have ab := arctan_bd yb
    have s := sh10 t
    have pl := pi_gt_d20
    have pu := pi_lt_d20
    unfold Mem at mv ⊢
    have ev : (1 + ((-1 / 3 + ((1 / 5 + ((-1 / 7 + ((1 / 9 + (-1 / 11) * (Y * Y)) * (Y * Y))) * (Y * Y))) * (Y * Y))) * (Y * Y))) * Y = aT Y := by unfold aT; ring
    rw [ev] at mv
    have e1 : ((Int.sub (Int.add v.m 562209904) (Int.shiftRight t 10) : ℤ) : ℝ) = v.m + 562209904 - (Int.shiftRight t 10 : ℤ) := by
      show ((v.m + 562209904 - Int.shiftRight t 10 : ℤ) : ℝ) = _; push_cast; ring
    have e2 : ((Nat.add v.r 24 : ℕ) : ℝ) = v.r + 24 := by show ((v.r + 24 : ℕ) : ℝ) = _; push_cast; ring
    show |omF S (ct g) Q * 2 ^ 30 - ((Int.sub (Int.add v.m 562209904) (Int.shiftRight t 10) : ℤ) : ℝ)| ≤ ((Nat.add v.r 24 : ℕ) : ℝ)
    rw [e1, e2, os, hg]
    generalize arctan Y = A at *
    generalize aT Y = B at *
    rw [abs_le] at *
    norm_num at *
    constructor <;> linarith [ab.1, ab.2, s.1, s.2, mv.1, mv.2]
  obtain ⟨O, mO, h⟩ := step h mO
  obtain ⟨T, mT, h⟩ := step h (mem_add mem_one (mem_mul mP mP))
  obtain ⟨T0, Ti, mTi, h⟩ := stepInv h mT
  obtain ⟨X, mX, h⟩ := step h ((mem_sub (mem_mul hT mTi) mem_one).congr (y := xF (ct g) Q) (by unfold xF; ring))
  obtain ⟨N, mN, h⟩ := step h (mem_mul mX mO)
  obtain ⟨q, mq, h⟩ := step h (mem_mul mX mN)
  simp only [and2_iff] at h
  obtain ⟨n1, n2, n3, n4⟩ := h
  match j with
  | 0 => exact_mod_cast near_sound n1 mO
  | 1 => exact_mod_cast near_sound n2 mX
  | 2 => exact_mod_cast near_sound n3 mN
  | 3 => exact_mod_cast near_sound n4 mq

/-! ### Rows -/
def ur (G : Par) : ℝ := G.a / 2 ^ 40
/-- `γ` and `θ` at the level `s = r u` and the place `b = β m` -/
def gar (G : Par) (b s : ℝ) : ℝ := π / 3 + (3 * b - G.m) * s
def thr (G : Par) (s : ℝ) : ℝ := π / 3 - G.m * s

/-- the meaning of the first fields of a row -/
structure RowOK (G : Par) (r k : ℕ) : Prop where
  half : (2 : ℝ) ^ 29 ≤ (fd r 0 : ℝ)
  pos : 0 < Face.p2 (Sr G) (ct (thr G (k * ur G)))
  κ : |kap (Sr G) (ct (thr G (k * ur G))) * 2 ^ 30 - (fd r 0 : ℝ)| ≤ 16
  Q : |ct (thr G (k * ur G)) * 2 ^ 30 - (nd r 0 0 : ℝ)| ≤ 2
  P : ∀ i ≤ G.m, |ct (gar G i (k * ur G)) * 2 ^ 30 - (nd r i 0 : ℝ)| ≤ 2
  F : ∀ i ≤ G.m, ∀ j : Fin 4, |fn (Sr G) (ct (gar G i (k * ur G))) (ct (thr G (k * ur G))) j * 2 ^ 30 - (nd r i (1 + j) : ℝ)| ≤ 1024

theorem nodes_sound {r : ℕ} {κ TQ : Iv} {d : Z} {dt : ℤ} {δ : ℝ} (hd : ZOK δ d) (n : ℕ) : ∀ {i : ℕ} {t : ℤ} {z : Z} {g : ℝ}, ZOK g z → nodes r κ TQ d dt n i t z = true →
    ∀ j < n, ∃ z', ZOK (g + j * δ) z' ∧ node r (i + j) κ TQ (t + j * dt) z' = true := by
  induction n with
  | zero => intro i t z g _ _ j hj; omega
  | succ n ih =>
    intro i t z g hz h j hj
    have h' : and2 (node r i κ TQ t z) (force (i + 1) fun i => forceI (t + dt) fun t => forceZ (cmul z d) fun z => nodes r κ TQ d dt n i t z) = true := h
    rw [and2_iff, force_eq, forceI_eq, forceZ_eq] at h'
    rcases j with _ | j
    · exact ⟨z, by simpa using hz, by simpa using h'.1⟩
    · obtain ⟨z', a, b⟩ := ih (hz.mul hd) h'.2 j (by omega)
      refine ⟨z', ?_, ?_⟩
      · rwa [show g + δ + j * δ = g + (j + 1 : ℕ) * δ by push_cast; ring] at a
      · rwa [show i + 1 + j = i + (j + 1) by ring, show t + dt + j * dt = t + ((j + 1 : ℕ) : ℤ) * dt by push_cast; ring] at b

theorem gar_range {G : Par} (hG : G.K * G.m * G.a ≤ 2 ^ 40) {b s : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ G.m) (s0 : 0 ≤ s) (s1 : s ≤ G.K * ur G) :
    0 < gar G b s ∧ gar G b s < π := by
  have e : (G.m : ℝ) * s ≤ 1 := by
    have : (G.m : ℝ) * s ≤ G.m * (G.K * ur G) := mul_le_mul_of_nonneg_left s1 (Nat.cast_nonneg _)
    refine this.trans ?_
    unfold ur
    have : (G.K * G.m * G.a : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hG
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_one (by positivity)]; linarith
  have pp := pi_gt_d20
  unfold gar
  have x1 : 0 ≤ b * s := mul_nonneg b0 s0
  have x2 : b * s ≤ G.m * s := mul_le_mul_of_nonneg_right b1 s0
  norm_num at pp
  constructor <;> nlinarith

theorem thr_eq (G : Par) (s : ℝ) : thr G s = gar G 0 s := by unfold thr gar; ring

theorem row_sound {G : Par} (hd : 0 < G.cd) (hG : G.K * G.m * G.a ≤ 2 ^ 40) {r k : ℕ} (hk : k ≤ G.K) {z d : Z} (hz : ZOK (π / 3 - k * G.m * ur G) z) (hdz : ZOK (3 * k * ur G) d)
    (h : row G r k z d = true) : RowOK G r k := by
  have u0 : 0 ≤ ur G := by unfold ur; positivity
  have ks : (k : ℝ) * ur G ≤ G.K * ur G := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) u0
  have k0 : 0 ≤ (k : ℝ) * ur G := by positivity
  unfold row at h
  rw [forceV_eq, forceV_eq, forceV_eq, forceI_eq, and2_iff, and2_iff, force_eq, forceI_eq, forceI_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have ns := nodes_sound hdz _ hz h3
  have thg : thr G (k * ur G) = π / 3 - k * G.m * ur G := by unfold thr; ring
  have hQ : |ct (thr G (k * ur G)) * 2 ^ 30 - (nd r 0 0 : ℝ)| ≤ 2 := by
    obtain ⟨z', a, b⟩ := ns 0 (Nat.succ_pos _)
    have := (node_P b a).2
    simp only [Nat.cast_zero, zero_mul, add_zero] at this
    rw [thg]; exact this
  have mQ : Mem (ct (thr G (k * ur G))) ⟨nd r 0 0, 2⟩ := mem_near (r := 2) (by exact_mod_cast hQ)
  have mT := mem_add mem_one (mem_mul mQ mQ)
  have mp := mem_sub mem_one (mem_sS (G := G) hd mT)
  rw [← p2_eq] at mp
  have half : (2 : ℝ) ^ 29 ≤ (fd r 0 : ℝ) := by
    have := leI_iff.mp h1
    have : ((536870912 : ℤ) : ℝ) ≤ ((fd r 0 : ℤ) : ℝ) := Int.cast_le.mpr this
    norm_num at this ⊢; exact this
  have hκ : 0 < Face.p2 (Sr G) (ct (thr G (k * ur G))) ∧ |kap (Sr G) (ct (thr G (k * ur G))) * 2 ^ 30 - (fd r 0 : ℝ)| ≤ 16 := by
    set p := sub (cst 1) (sS G (add (cst 1) (mul ⟨nd r 0 0, 2⟩ ⟨nd r 0 0, 2⟩))) with hp
    have a : (fd r 0 * fd r 0 - p.m * 1073741824).natAbs + p.r * 1073741824 ≤ 8589934592 := Nat.le_of_ble_eq_true h2
    have a' : (((fd r 0 * fd r 0 - p.m * 1073741824).natAbs : ℕ) : ℝ) + p.r * 1073741824 ≤ 8589934592 := by exact_mod_cast a
    rw [natAbs_cast] at a'; push_cast at a'
    unfold Mem at mp
    unfold kap
    generalize Face.p2 (Sr G) (ct (thr G (k * ur G))) = X at *
    generalize (fd r 0 : ℝ) = F at *
    have b : |X * 2 ^ 60 - F * F| ≤ 8589934592 := by
      have : X * 2 ^ 60 - F * F = (X * 2 ^ 30 - p.m) * 2 ^ 30 - (F * F - p.m * 1073741824) := by norm_num; ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30)]
      norm_num at *; linarith
    have X0 : 0 < X := by
      rw [abs_le] at b
      norm_num at *; nlinarith [b.1]
    refine ⟨X0, ?_⟩
    have sq : √X * √X = X := mul_self_sqrt X0.le
    have s0 := sqrt_nonneg X
    have c : |√X * 2 ^ 30 - F| * (√X * 2 ^ 30 + F) ≤ 8589934592 := by
      have : (0 : ℝ) ≤ √X * 2 ^ 30 + F := add_nonneg (mul_nonneg s0 (by norm_num)) (le_trans (by positivity) half)
      rw [← abs_of_nonneg this, ← abs_mul]
      have e : (√X * 2 ^ 30 - F) * (√X * 2 ^ 30 + F) = X * 2 ^ 60 - F * F := by
        rw [show (√X * 2 ^ 30 - F) * (√X * 2 ^ 30 + F) = (√X * √X) * 2 ^ 60 - F * F by ring, sq]
      rw [e]; exact b
    by_contra q
    rw [not_le] at q
    have t0 : 0 ≤ √X * 2 ^ 30 := by positivity
    have t3 : (536870912 : ℝ) ≤ F := by norm_num at half ⊢; exact half
    have t4 : 16 * F < |√X * 2 ^ 30 - F| * (√X * 2 ^ 30 + F) := by
      have : 16 * F ≤ |√X * 2 ^ 30 - F| * F := mul_le_mul_of_nonneg_right q.le (by linarith)
      have : 16 * F < |√X * 2 ^ 30 - F| * F := mul_lt_mul_of_pos_right q (by linarith)
      have : |√X * 2 ^ 30 - F| * F ≤ |√X * 2 ^ 30 - F| * (√X * 2 ^ 30 + F) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left t0) (abs_nonneg _)
      linarith
    linarith
  have e30 : ((536870912 : ℤ) : ℝ) = 2 ^ 29 := by norm_num
  have g : ∀ i ≤ G.m, ∃ z' t, ZOK (gar G i (k * ur G)) z' ∧ gar G i (k * ur G) = π / 3 + (t : ℤ) / 2 ^ 40 ∧
      node r i ⟨fd r 0, 16⟩ (add (cst 1) (mul ⟨nd r 0 0, 2⟩ ⟨nd r 0 0, 2⟩)) t z' = true := fun i hi => by
    obtain ⟨z', a, b⟩ := ns i (Nat.lt_succ_of_le hi)
    rw [zero_add] at b
    refine ⟨z', -(((k * G.a * G.m : ℕ)) : ℤ) + (i : ℤ) * ((3 * (k * G.a) : ℕ) : ℤ), ?_, ?_, b⟩
    · convert a using 1; unfold gar; ring
    · unfold gar ur; push_cast; ring
  refine ⟨half, hκ.1, hκ.2, hQ, fun i hi => ?_, fun i hi j => ?_⟩
  · obtain ⟨z', t, a, -, c⟩ := g i hi
    exact (node_P c a).2
  · obtain ⟨z', t, a, b, c⟩ := g i hi
    have rg := gar_range hG (b := i) (Nat.cast_nonneg _) (by exact_mod_cast hi) k0 ks
    exact node_F c a rg.1 rg.2 b (mem_near (r := 16) (by exact_mod_cast hκ.2)) mT hκ.1 j

theorem rows_sound {G : Par} (hd : 0 < G.cd) (hG : G.K * G.m * G.a ≤ 2 ^ 40) {em e3 : Z} (hm : ZOK (-(G.m * ur G)) em) (h3 : ZOK (3 * ur G) e3) (l : List ℕ) :
    ∀ {k : ℕ} {z d : Z}, k + l.length ≤ G.K + 1 → ZOK (π / 3 - k * G.m * ur G) z → ZOK (3 * k * ur G) d → rows G em e3 l k z d = true →
    ∀ j (hj : j < l.length), RowOK G (l[j]) (k + j) := by
  induction l with
  | nil => intro k z d _ _ _ _ j hj; simp at hj
  | cons r l ih =>
    intro k z d hk hz hdz h j hj
    have h' : and2 (row G r k z d) (force (k + 1) fun k => forceZ (cmul z em) fun z => forceZ (cmul d e3) fun d => rows G em e3 l k z d) = true := h
    rw [and2_iff, force_eq, forceZ_eq, forceZ_eq] at h'
    simp only [List.length_cons] at hk hj
    rcases j with _ | j
    · exact row_sound hd hG (by omega) hz hdz h'.1
    · have := ih (k := k + 1) (by omega) (by convert hz.mul hm using 1; push_cast; ring) (by convert hdz.mul h3 using 1; push_cast; ring) h'.2 j (by omega)
      rw [show k + 1 + j = k + (j + 1) by ring] at this
      simpa using this

theorem nodesOK_sound {G : Par} (hd : 0 < G.cd) (hG : G.K * G.m * G.a ≤ 2 ^ 40) {eu : Z} (hu : ZOK (ur G) eu) {l : List ℕ} (hl : l.length = G.K + 1)
    (h : nodesOK G eu l = true) (k : ℕ) (hk : k ≤ G.K) : RowOK G (l.getD k 0) k := by
  unfold nodesOK at h
  obtain ⟨e3, a, h⟩ := cpow_sound hu 3 zok_one h
  obtain ⟨em, b, h⟩ := cpow_sound hu.neg G.m zok_one h
  have := rows_sound hd hG (by convert b using 1; ring) (by convert a using 1; push_cast; ring) l (k := 0) (by omega) (by simpa using zok_third) (by simpa using zok_one) h k (by omega)
  rw [zero_add] at this
  rwa [List.getD_eq_getElem _ _ (by omega)]
end Tammes.FaceK
