import Tammes.Ref
import Lines.LocRef

/-! # Existence of the reference of a case from checked data

The points and their antipodes form a configuration of `2 n` points; the data of `Tammes/RefK.lean` describe all of them, with negated rows for the antipodes (`negOk`). -/

noncomputable section

open scoped RealInnerProductSpace
namespace Lines
open Tammes Tammes.RefK

/-- `Tammes.RefK.Data.exists_ref` (the same proof) with the solution `y` of the system. -/
theorem exists_sol (X : Data) (h : X.check = true) {N : ℕ} (hn : X.n = N) {T : Fin N → Fin 3 → ℤ} (hT : ∀ i m, T i m = at2 X.T i m) :
    ∃ y : Fin X.m → ℝ, (∀ l, F X y l = 0) ∧ IsRef T X.K X.Z X.lo X.hi (RefK.ext X y (X.m - 1)) fun i : Fin N => mk3 (Q X y i) := by
  subst hn
  simp only [Data.check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have o := ok1_spec h1
  obtain ⟨y, hy, z⟩ := solve o h2 h3 h4
  have D0 : (0 : ℝ) < X.D := by exact_mod_cast o.D
  have d0 : (0 : ℝ) < X.d := by exact_mod_cast o.d
  have r0 : 0 ≤ rad X := by unfold rad; positivity
  have r1 : rad X ≤ 1 := by unfold rad; exact (div_le_one D0).mpr (by exact_mod_cast o.r)
  have rD : rad X * X.D = X.rn := by unfold rad; field_simp
  simp only [Data.ok7, Bool.and_eq_true] at h7
  obtain ⟨h7, h8⟩ := h7
  have rot : ∀ a < 3, ∀ b < 3, at2 X.M 0 a * at2 X.M 0 b + at2 X.M 1 a * at2 X.M 1 b + at2 X.M 2 a * at2 X.M 2 b = if a = b then (X.d : ℤ) * X.d else 0 :=
    fun a ha b hb => by have := allR (allR h7 ha) hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  have ent : ∀ a < 3, ∀ b < 3, |(at2 X.M a b : ℝ) / X.d| ≤ 1 := fun a ha b hb => by
    have := allR (allR h7 ha) hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact at2_dvd o.d this.2
  let Y (i : Fin X.n) : V := mk3 (Q X y i)
  have inn (i j : Fin X.n) : ⟪Y i, Y j⟫ = Gr X y i j := (mk3_inner _ _).trans (Q_inner o.d rot y i j)
  -- the variable `c`
  have cy : |ext X y (X.m - 1) - (X.yc : ℝ) / X.D| ≤ rad X := by rw [← yc_y0 o, ← ext_sub]; exact (ext_le _ _).trans hy
  have cy' := abs_le.mp cy
  have near (i c : ℕ) : |P X y i c - P X (y0 X) i c| ≤ rad X := by rw [← P_sub]; exact (P_le _ _ _).trans hy
  -- the equations for all pairs
  have eqs {i j : ℕ} (s : X.same i j = true) : Gr X y i j = if i = j then 1 else ext X y (X.m - 1) := by
    obtain ⟨l, hl, a, b⟩ := same_spec s y
    have := z ⟨l, hl⟩
    unfold F rh at this
    rw [b, sub_eq_zero.mp this]
    by_cases q : i = j
    · rw [if_pos q, if_pos (a.mp q)]
    · rw [if_neg q, if_neg (fun e => q (a.mpr e))]
  simp only [Data.ok5, Bool.and_eq_true, List.all_eq_true (l := X.K), decide_eq_true_eq] at h5
  refine ⟨y, z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := o.lo
    have l : (X.lo : ℝ) * X.D ≤ (X.yc - X.rn) * 10 ^ 15 := by exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (l.trans ?_) D0
    have : (X.yc : ℝ) - X.rn ≤ ext X y (X.m - 1) * X.D := by
      have a := mul_le_mul_of_nonneg_right cy'.1 D0.le
      rw [sub_mul, div_mul_cancel₀ _ D0.ne', neg_mul, rD] at a; linarith
    nlinarith
  · have := o.hi
    have l : ((X.yc : ℝ) + X.rn) * 10 ^ 15 ≤ X.hi * X.D := by exact_mod_cast this
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (le_trans ?_ l) D0
    have : ext X y (X.m - 1) * X.D ≤ X.yc + X.rn := by
      have a := mul_le_mul_of_nonneg_right cy'.2 D0.le
      rw [sub_mul, div_mul_cancel₀ _ D0.ne', rD] at a; linarith
    nlinarith
  · intro i
    show ‖Y i‖ = 1
    have e := inn i i
    rw [eqs (allR h5.1 i.2), if_pos rfl, real_inner_self_eq_norm_sq] at e
    have n := norm_nonneg (Y i)
    nlinarith
  · intro i a
    have c := allR (allR h8 i.2) a.2
    simp only [decide_eq_true_eq] at c
    have c' : |((at2 X.M a 0 * X.pt i 0 + at2 X.M a 1 * X.pt i 1 + at2 X.M a 2 * X.pt i 2) * 10 ^ 12 - at2 X.T i a * X.d * X.D : ℝ)|
        + 3 * X.rn * X.d * 10 ^ 12 < 10 * X.d * X.D := by
      rw [Int.natCast_natAbs] at c; exact_mod_cast c
    have p0 (b : ℕ) : P X (y0 X) i b = (X.pt i b : ℝ) / X.D := vl_y0 o.len _
    have t (b : ℕ) (hb : b < 3) : |(at2 X.M a b : ℝ) / X.d * (P X y i b - P X (y0 X) i b)| ≤ rad X := by
      rw [abs_mul]
      calc _ ≤ 1 * rad X := mul_le_mul (ent a a.2 b hb) (near i b) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    show |Y i a - (T i a : ℝ) / 10 ^ 12| < 1 / 10 ^ 11
    have e : Y i a - (T i a : ℝ) / 10 ^ 12 = (at2 X.M a 0 : ℝ) / X.d * (P X y i 0 - P X (y0 X) i 0) + (at2 X.M a 1 : ℝ) / X.d * (P X y i 1 - P X (y0 X) i 1)
        + (at2 X.M a 2 : ℝ) / X.d * (P X y i 2 - P X (y0 X) i 2)
        + ((at2 X.M a 0 * X.pt i 0 + at2 X.M a 1 * X.pt i 1 + at2 X.M a 2 * X.pt i 2) * 10 ^ 12 - at2 X.T i a * X.d * X.D : ℝ) / (X.d * X.D * 10 ^ 12) := by
      show Q X y i a - _ = _
      unfold Q; rw [p0, p0, p0, hT]; field_simp; ring
    have u : |((at2 X.M a 0 * X.pt i 0 + at2 X.M a 1 * X.pt i 1 + at2 X.M a 2 * X.pt i 2) * 10 ^ 12 - at2 X.T i a * X.d * X.D : ℝ) / (X.d * X.D * 10 ^ 12)|
        < 1 / 10 ^ 11 - 3 * rad X := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < X.d * X.D * 10 ^ 12), div_lt_iff₀ (by positivity)]
      have : (1 / 10 ^ 11 - 3 * rad X) * (X.d * X.D * 10 ^ 12 : ℝ) = 10 * X.d * X.D - 3 * (rad X * X.D) * X.d * 10 ^ 12 := by ring
      rw [this, rD]; linarith
    rw [e]
    have t0 := t 0 (by norm_num)
    have t1 := t 1 (by norm_num)
    have t2 := t 2 (by norm_num)
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    have := (abs_add_le ((at2 X.M a 0 : ℝ) / X.d * (P X y i 0 - P X (y0 X) i 0) + (at2 X.M a 1 : ℝ) / X.d * (P X y i 1 - P X (y0 X) i 1))
      ((at2 X.M a 2 : ℝ) / X.d * (P X y i 2 - P X (y0 X) i 2))).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  · intro i j hk
    have := h5.2 _ hk
    show ⟪Y i, Y j⟫ = _
    rw [inn, eqs this.2, if_neg this.1]
  · intro i j ij nK nZ
    have c := allR (allR h6 j.2) (show (i : ℕ) < j from ij)
    simp only [Bool.or_eq_true, List.contains_iff_mem, nK, nZ, false_or, decide_eq_true_eq] at c
    have c' : (X.gram i j : ℝ) + 16 * X.rn * X.D < X.yc * X.D := by exact_mod_cast c
    show ⟪Y i, Y j⟫ < _
    rw [inn]
    have big (i c : ℕ) : |P X (y0 X) i c| ≤ 2 := by
      have : |ext X (y0 X) ((at2 X.co i c).natAbs - 1)| ≤ 2 := by
        unfold ext y0; split
        · rename_i lt
          rw [abs_div, abs_of_pos D0, div_le_iff₀ D0]
          have m := o.two _ (List.getElem_mem (l := X.y) (n := (at2 X.co i c).natAbs - 1) (by rw [o.len]; exact lt))
          rw [List.getD_eq_getElem _ _ (by rw [o.len]; exact lt), ← Int.cast_abs, ← Int.natCast_natAbs]
          exact_mod_cast m
        · norm_num
      unfold P vl; rw [abs_mul]
      calc _ ≤ 1 * (2 : ℝ) := mul_le_mul (sign_le _) this (abs_nonneg _) zero_le_one
        _ = 2 := one_mul _
    have one (c : ℕ) : P X y i c * P X y j c ≤ P X (y0 X) i c * P X (y0 X) j c + 5 * rad X := by
      have a := abs_le.mp (near i c)
      have b := abs_le.mp (near j c)
      have p := abs_le.mp (big i c)
      have q := abs_le.mp (big j c)
      generalize P X y i c = u at *
      generalize P X y j c = v at *
      generalize P X (y0 X) i c = u0 at *
      generalize P X (y0 X) j c = v0 at *
      have e : u * v = u0 * v0 + (u - u0) * v0 + u0 * (v - v0) + (u - u0) * (v - v0) := by ring
      have pr {s t r w : ℝ} (hs : |s| ≤ r) (ht : |t| ≤ w) (hr : 0 ≤ r) : s * t ≤ r * w :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hs ht (abs_nonneg _) hr)
      have x1 := pr (abs_le.mpr a) (abs_le.mpr q) r0
      have x2 := pr (abs_le.mpr p) (abs_le.mpr b) zero_le_two
      have x3 := pr (abs_le.mpr a) (abs_le.mpr b) r0
      have x4 : rad X * rad X ≤ rad X * 1 := mul_le_mul_of_nonneg_left r1 r0
      linarith
    have g0 := gram_y0 o.len i j
    have : (X.gram i j : ℝ) / X.D ^ 2 + 16 * rad X < X.yc / X.D := by
      have e : (X.gram i j : ℝ) / X.D ^ 2 + 16 * rad X = (X.gram i j + 16 * X.rn * X.D) / X.D ^ 2 := by unfold rad; field_simp
      have f : (X.yc : ℝ) / X.D = X.yc * X.D / X.D ^ 2 := by field_simp
      rw [e, f]; exact div_lt_div_of_pos_right c' (by positivity)
    have a := one 0
    have b := one 1
    have d := one 2
    unfold Gr at g0 ⊢
    linarith

/-- the rows of the antipodes are negated -/
def negOk (n : ℕ) (X : Data) : Bool := (List.range n).all fun i => (List.range 3).all fun c => decide (at2 X.co (i + n) c = -at2 X.co i c)

theorem Q_neg {n : ℕ} {X : Data} (h : negOk n X = true) (y : Fin X.m → ℝ) (i : ℕ) (hi : i < n) (a : ℕ) : Q X y (i + n) a = -Q X y i a := by
  have p (c : ℕ) (hc : c < 3) : P X y (i + n) c = -P X y i c := by
    have := of_decide_eq_true (allR (allR h hi) hc)
    unfold P vl; rw [this, Int.sign_neg, Int.natAbs_neg]; push_cast; ring
  unfold Q; rw [p 0 (by norm_num), p 1 (by norm_num), p 2 (by norm_num)]; ring

/-- the `n` lines of a solution -/
def sol (X : Data) (n : ℕ) (y : Fin X.m → ℝ) (i : Fin n) : V := mk3 (Q X y i)

theorem lift_sol {n N : ℕ} (h : N = n + n) {X : Data} (neg : negOk n X = true) (y : Fin X.m → ℝ) : lift h (sol X n y) = fun i : Fin N => mk3 (Q X y i) := by
  funext i
  unfold lift
  split_ifs with q
  · rfl
  · have : (i : ℕ) = (i - n) + n := by omega
    show -mk3 (Q X y (i - n)) = mk3 (Q X y i)
    conv_rhs => rw [this]
    refine PiLp.ext fun a => ?_
    exact (Q_neg neg y (i - n) (by have := i.2; omega) a).symm

/-- **Existence of the reference from the checked data.** `K`: the contacts of the data, `C`: the list of the local certificate. -/
theorem exists_refL {n N : ℕ} (h : N = n + n) (X : Data) (hn : X.n = N) (chk : X.check = true) (neg : negOk n X = true) {C : List (ℕ × ℕ)}
    (hC : (C.all fun e => Loc.K.has e.1 e.2 X.K) = true) :
    ∃ y : Fin X.m → ℝ, (∀ l, F X y l = 0) ∧ RefL h X.T C X.lo X.hi (RefK.ext X y (X.m - 1)) (sol X n y) := by
  obtain ⟨y, z, r⟩ := exists_sol X chk hn (T := fun i m => at2 X.T i m) fun _ _ => rfl
  rw [← lift_sol h neg y] at r
  refine ⟨y, z, r.lo, r.hi, fun i => ?_, fun i m => (r.tab i m).le, fun i j m => ?_⟩
  · have := r.sph ⟨i, by have := i.2; omega⟩
    simpa [lift] using this
  · rcases Loc.K.has_iff.mp (List.all_eq_true.mp hC _ m) with q | q
    · exact r.con i j q
    · rw [real_inner_comm]; exact r.con j i q

end Lines
#print axioms Lines.exists_refL
