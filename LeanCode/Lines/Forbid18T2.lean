import Lines.Forbid18T1

/-! # The cheaper form of the packed rows with rim layer gives the old one: (R2), (R3)

`blkT_ok` (`Lines/Forbid18T.lean`): a block that passes `blkT` (`Lines/Forbid18TK.lean`) passes `blkR` (`Lines/RimBlkK.lean`), for every table. -/

set_option linter.unusedVariables false
noncomputable section
namespace Lines.Forbid.G.Rt
open Lines.Forbid.G.Rr
open Lines.Forbid.V18 (one spr eN Vl)
open Tammes.FaceK (and2 force)
open Tammes.CertK.Blk (Bk Sd)
open Lines.Forbid.G.Pe (edQ edQ1)
local notation "dg" => dig 40 1099511627775

/-! ### (R2), (R3): the sides that end in a vertex, by a mask -/
theorem C108 : (324518553658426726783156020576255 : ℕ) = 2 ^ 108 - 1 := by norm_num
theorem I108_eq (r : ℕ) : I108 r = V18.Ls 108 r fun _ => 1 := by
  rw [← V18.rp_eq (by norm_num) r]
  unfold I108 V18.rp
  rw [show Nat.sub (Nat.pow 2 108) 1 = 324518553658426726783156020576255 by rfl]
theorem I108_mul_bit {r v j k : ℕ} (hj : j < r) (hk : k < 108) (hv : v < 2 ^ 108) : (Nat.mul (I108 r) v).testBit (108 * j + k) = v.testBit k := by
  rw [I108_eq, V18.Ls_mul, V18.Ls_bit (by norm_num) (fun u _ => by rw [Nat.one_mul]; exact hv), show (108 * j + k) / 108 = j by omega, show (108 * j + k) % 108 = k by omega, decide_eq_true hj, Bool.true_and, Nat.one_mul]
theorem I108_bit {r j : ℕ} (hj : j < r) : (I108 r).testBit (108 * j) = true := by
  have h := I108_mul_bit (v := 1) (k := 0) hj (by norm_num) (by norm_num)
  have e : Nat.mul (I108 r) 1 = I108 r := Nat.mul_one _
  rw [e] at h
  exact h
/-- the lane of a side with the label `v` has its bit in the mask -/
theorem fnd_bit {r E v j : ℕ} (hj : j < r) (hv : v < 64) (h : Nat.land (Nat.shiftRight E (108 * j)) 63 = v) : (fnd (I108 r) E v).testBit (108 * j) = true := by
  have x (i : ℕ) (h1 : 108 * j ≤ i) (h2 : i < 108 * j + 6) : (Nat.xor E (Nat.mul (I108 r) v)).testBit i = false := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hk : k < 6 := by omega
    have e1 : E.testBit (108 * j + k) = v.testBit k := by
      rw [← h]
      show _ = (E >>> (108 * j) &&& 63).testBit k
      rw [Nat.testBit_and, Nat.testBit_shiftRight, show (63 : ℕ) = 2 ^ 6 - 1 from rfl, Nat.testBit_two_pow_sub_one, decide_eq_true hk, Bool.and_true]
    show (E ^^^ Nat.mul (I108 r) v).testBit (108 * j + k) = false
    rw [Nat.testBit_xor, e1, I108_mul_bit hj (by omega) (by omega), Bool.xor_self]
  unfold fnd fn2
  generalize Nat.xor E (Nat.mul (I108 r) v) = X at x ⊢
  show (((((X ||| X >>> 1) ||| (X ||| X >>> 1) >>> 2) ||| (X ||| X >>> 1) >>> 4) ^^^ I108 r) &&& I108 r).testBit (108 * j) = true
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, I108_bit hj]
  rw [x _ (by omega) (by omega), x _ (by omega) (by omega), x _ (by omega) (by omega), x _ (by omega) (by omega), x _ (by omega) (by omega), x _ (by omega) (by omega)]
  rfl
theorem land_pred_odd (q : ℕ) : (2 * q + 1) &&& (2 * q) = 2 * q := by
  apply Nat.eq_of_testBit_eq
  intro k
  cases k with
  | zero => simp [Nat.testBit_zero]
  | succ k => rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, show (2 * q + 1) / 2 = q by omega, show 2 * q / 2 = q by omega, Bool.and_self]
theorem land_pred_even (a b : ℕ) : (2 * a) &&& (2 * b + 1) = 2 * (a &&& b) := by
  apply Nat.eq_of_testBit_eq
  intro k
  cases k with
  | zero => simp [Nat.testBit_zero]
  | succ k => rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, show (2 * b + 1) / 2 = b by omega, show 2 * a / 2 = a by omega, show 2 * (a &&& b) / 2 = a &&& b by omega, Nat.testBit_and]
/-- `M & (M - 1)`: the lowest bit is gone -/
theorem low_ex : ∀ M : ℕ, M ≠ 0 → ∃ i, M = 2 ^ i + (M &&& (M - 1)) ∧ ∀ k, M.testBit k = true → k = i ∨ (M &&& (M - 1)).testBit k = true := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro h0
    rcases Nat.even_or_odd' M with ⟨q, rfl | rfl⟩
    · obtain ⟨i, h1, h2⟩ := ih q (by omega) (by omega)
      have e : 2 * q &&& (2 * q - 1) = 2 * (q &&& (q - 1)) := by rw [show 2 * q - 1 = 2 * (q - 1) + 1 by omega, land_pred_even]
      refine ⟨i + 1, ?_, fun k hk => ?_⟩
      · rw [e, pow_succ]; omega
      · cases k with
        | zero => simp [Nat.testBit_zero] at hk
        | succ k =>
          rw [Nat.testBit_succ, show 2 * q / 2 = q by omega] at hk
          rw [e, Nat.testBit_succ, show 2 * (q &&& (q - 1)) / 2 = q &&& (q - 1) by omega]
          rcases h2 k hk with rfl | h
          · exact Or.inl rfl
          · exact Or.inr h
    · have e : (2 * q + 1) &&& (2 * q + 1 - 1) = 2 * q := by rw [show 2 * q + 1 - 1 = 2 * q by omega, land_pred_odd]
      refine ⟨0, ?_, fun k hk => ?_⟩
      · rw [e]; omega
      · cases k with
        | zero => exact Or.inl rfl
        | succ k => rw [e]; rw [Nat.testBit_succ, show (2 * q + 1) / 2 = q by omega] at hk; right; rw [Nat.testBit_succ, show 2 * q / 2 = q by omega]; exact hk
theorem low_ok {M : ℕ} (h : M ≠ 0) : ∃ i, low M = 2 ^ i ∧ ∀ k, M.testBit k = true → k = i ∨ (Nat.sub M (low M)).testBit k = true := by
  obtain ⟨i, h1, h2⟩ := low_ex M h
  have e : low M = 2 ^ i := by
    show M - (M &&& (M - 1)) = 2 ^ i
    exact Nat.sub_eq_of_eq_add h1
  refine ⟨i, e, fun k hk => (h2 k hk).imp id fun h => ?_⟩
  rw [e, show Nat.sub M (2 ^ i) = M &&& (M - 1) from (show M - 2 ^ i = _ from Nat.sub_eq_of_eq_add' h1)]
  exact h
theorem lan_eq (W j : ℕ) : lan W (2 ^ j) = Nat.land (Nat.shiftRight W j) 324518553658426726783156020576255 := by
  unfold lan
  show (W &&& 2 ^ j * 324518553658426726783156020576255) / 2 ^ j = W >>> j &&& 324518553658426726783156020576255
  rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow (2 ^ j * _), Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]
/-- a field inside a lane -/
theorem fldL (W : ℕ) {k w m : ℕ} (h : k + w ≤ 108) (hm : m = 2 ^ w - 1) : Nat.land (Nat.shiftRight (Nat.land W 324518553658426726783156020576255) k) m = Nat.land (Nat.shiftRight W k) m := by
  subst hm
  rw [C108]
  apply Nat.eq_of_testBit_eq
  intro i
  show (((W &&& (2 ^ 108 - 1)) >>> k) &&& (2 ^ w - 1)).testBit i = ((W >>> k) &&& (2 ^ w - 1)).testBit i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < w
  · rw [decide_eq_true (show k + i < 108 by omega), Bool.and_true]
  · rw [decide_eq_false hi, Bool.and_false, Bool.and_false]
theorem fld0 (W : ℕ) : Nat.land (Nat.land W 324518553658426726783156020576255) 63 = Nat.land W 63 := fldL W (k := 0) (w := 6) (by norm_num) (by norm_num)

section
variable {B : Bk} {E D0 T Z Q P V R : ℕ}
theorem t2n_ok {v a W W0 : ℕ} {g : ℕ → ℕ} {NQ : ℕ} : ∀ {f M : ℕ}, t2n B NQ D0 T Z P V R v a W W0 g f M = true → ∀ {j : ℕ}, M.testBit j = true →
    t2b B NQ D0 T Z P V R v a (g (lan W0 (2 ^ j))) W (lan W0 (2 ^ j)) = true
  | 0, M, h, j, hj => by
    have h : M = 0 := beq_iff.mp h
    rw [h, Nat.zero_testBit] at hj
    exact absurd hj (by decide)
  | f + 1, M, h, j, hj => by
    have h : (Bool.rec (motive := fun _ => Bool) (force (low M) fun l => and2 (force (lan W0 l) fun W' => force (g W') fun b => t2b B NQ D0 T Z P V R v a b W W') (t2n B NQ D0 T Z P V R v a W W0 g f (Nat.sub M l))) true (Nat.beq M 0) : Bool) = true := h
    rw [brec] at h
    have h0 : M ≠ 0 := fun e => by rw [e, Nat.zero_testBit] at hj; exact absurd hj (by decide)
    rw [if_neg fun e => h0 (beq_iff.mp e)] at h
    simp only [force_eq] at h
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    obtain ⟨i, e, k⟩ := low_ok h0
    rcases k j hj with rfl | hk
    · rw [e] at h1; exact h1
    · exact t2n_ok h2 hk
/-- the triangle with two rim sides -/
theorem t2b_eq (hQ : ∀ c, dg Z c ≠ 0 → Nat.land (dg Q c) 268435455 = E) {v a b W W' : ℕ} (hW : Nat.land (Nat.shiftRight W 40) 268435455 = E) (hW' : Nat.land (Nat.shiftRight W' 40) 268435455 = E) :
    t2b B (nqB B E) D0 T Z P V R v a b W (Nat.land W' 324518553658426726783156020576255) = l2b B D0 E T Z Q P V R v a b W W' := by
  unfold t2b l2b l2c t2d l2d
  rw [fldL W' (k := 12) (w := 28) (by norm_num) (by norm_num), fldL W' (k := 68) (w := 40) (by norm_num) (by norm_num), hW, hW']
  simp only [brec, tT_eq]
  by_cases h : Nat.beq (dg Z (cd a b (Nat.shiftRight a 1) (Nat.shiftRight b 1))) 0 = true
  · simp only [if_pos h]
  · simp only [if_neg h]
    rw [hQ _ fun e => h (beq_iff.mpr e)]
theorem l2i_of {v a W : ℕ} {E0 : ℕ} : ∀ {r W0 : ℕ}, (∀ j < r, (Nat.land (Nat.shiftRight (Nat.shiftRight W0 (108 * j)) 6) 63 = v → l2b B D0 E0 T Z Q P V R v a (Nat.land (Nat.shiftRight W0 (108 * j)) 63) W (Nat.shiftRight W0 (108 * j)) = true) ∧
      (Nat.land (Nat.shiftRight W0 (108 * j)) 63 = Nat.xor v 1 → l2b B D0 E0 T Z Q P V R v a (Nat.xor (Nat.land (Nat.shiftRight (Nat.shiftRight W0 (108 * j)) 6) 63) 1) W (Nat.shiftRight W0 (108 * j)) = true)) → l2i B D0 E0 T Z Q P V R v a W r W0 = true
  | 0, _, _ => rfl
  | r + 1, W0, h => by
    have g := h 0 (Nat.succ_pos r)
    have e : Nat.shiftRight W0 (108 * 0) = W0 := rfl
    rw [e] at g
    refine and2_iff.mpr ⟨?_, and2_iff.mpr ⟨?_, l2i_of fun j hj => ?_⟩⟩
    · rw [brec]; split_ifs with c
      · exact g.1 (beq_iff.mp c)
      · rfl
    · rw [brec]; split_ifs with c
      · exact g.2 (beq_iff.mp c)
      · rfl
    · have s : Nat.shiftRight (Nat.shiftRight W0 108) (108 * j) = Nat.shiftRight W0 (108 * (j + 1)) := by
        show W0 >>> 108 >>> (108 * j) = W0 >>> (108 * (j + 1))
        rw [← Nat.shiftRight_add]; congr 1; ring
      rw [s]
      exact h (j + 1) (Nat.succ_lt_succ hj)
theorem EqE_at : ∀ {r W : ℕ}, EqE E r W → ∀ j < r, Nat.land (Nat.shiftRight (Nat.shiftRight W (108 * j)) 40) 268435455 = E
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | r + 1, W, h, 0, _ => h.1
  | r + 1, W, h, j + 1, hj => by
    have := EqE_at h.2 j (Nat.lt_of_succ_lt_succ hj)
    have s : Nat.shiftRight (Nat.shiftRight W 108) (108 * j) = Nat.shiftRight W (108 * (j + 1)) := by
      show W >>> 108 >>> (108 * j) = W >>> (108 * (j + 1))
      rw [← Nat.shiftRight_add]; congr 1; ring
    rwa [s] at this
theorem x64 {v : ℕ} (h : v < 64) : Nat.xor v 1 < 64 := Nat.xor_lt_two_pow (n := 6) h (by norm_num)
theorem t2o_ok (hQ : ∀ c, dg Z c ≠ 0 → Nat.land (dg Q c) 268435455 = E) {c v a W r W0 : ℕ} (hv : v < 64) (hW : Nat.land (Nat.shiftRight W 40) 268435455 = E) (h0 : EqE E r W0)
    (h : t2o B (nqB B E) D0 T Z P V R c v a W r W0 = true) : l2o B D0 E T Z Q P V R c v a W r W0 = true := by
  unfold t2o at h
  unfold l2o
  rw [brec, brec] at h ⊢
  split_ifs at h ⊢ with h1 h2
  · rfl
  · rfl
  · obtain ⟨i1, i2⟩ := and2_iff.mp h
    refine l2i_of fun j hj => ⟨fun e => ?_, fun e => ?_⟩
    · have s : Nat.shiftRight (Nat.shiftRight W0 6) (108 * j) = Nat.shiftRight (Nat.shiftRight W0 (108 * j)) 6 := by
        show W0 >>> 6 >>> (108 * j) = W0 >>> (108 * j) >>> 6
        rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, Nat.add_comm]
      have := t2n_ok i1 (fnd_bit hj hv (by rw [s]; exact e))
      rw [lan_eq, t2b_eq hQ hW (EqE_at h0 j hj), fld0] at this
      exact this
    · have := t2n_ok i2 (fnd_bit hj (x64 hv) e)
      rw [lan_eq, t2b_eq hQ hW (EqE_at h0 j hj)] at this
      rw [fldL _ (k := 6) (w := 6) (by norm_num) (by norm_num)] at this
      exact this
theorem l63 (x : ℕ) : Nat.land x 63 < 64 := by rw [mask63]; exact Nat.mod_lt _ (by decide)
theorem tp2_ok (hQ : ∀ c, dg Z c ≠ 0 → Nat.land (dg Q c) 268435455 = E) {c n W0 : ℕ} (h0 : EqE E n W0) : ∀ {r W : ℕ}, EqE E r W → tp2 B (nqB B E) D0 T Z P V R c n W0 r W = true → lp2 B D0 E T Z Q P V R c n W0 r W = true
  | 0, _, _, _ => rfl
  | r + 1, W, he, h => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    simp only [force_eq] at h1
    obtain ⟨h1, h3⟩ := and2_iff.mp h1
    refine and2_iff.mpr ⟨?_, tp2_ok hQ h0 he.2 h2⟩
    simp only [force_eq]
    exact and2_iff.mpr ⟨t2o_ok hQ (l63 _) he.1 h0 h1, t2o_ok hQ (x64 (l63 _)) he.1 h0 h3⟩
end
end Lines.Forbid.G.Rt
end
