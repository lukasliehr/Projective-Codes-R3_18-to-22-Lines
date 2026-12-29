import Lines.RefLeadK
import Lines.RefPoly

/-! # The reference from coordinates in a number field, polynomial with a leading coefficient (soundness of `Lines/RefLeadK.lean`) -/

noncomputable section
namespace Lines.RefPoly
open Tammes Tammes.Loc.K Real
open scoped RealInnerProductSpace

variable {c : ℝ}

/-- `c` is a root of the polynomial with the leading coefficient `a` and the lower coefficients `L` -/
def IsRootA (a : ℕ) (L : List Int) (c : ℝ) : Prop := a * c ^ L.length + pev c L = 0

theorem pev_shiftA {a : ℕ} {L : List Int} (h : IsRootA a L c) (s : List Int) : pev c (shiftA a L s) = a * (c * pev c s) := by
  unfold shiftA
  split_ifs with q
  · rcases List.eq_nil_or_concat s with rfl | ⟨b, t, rfl⟩
    · simp [pev, pev_add, pev_smul]
    · have l : b.length + 1 = L.length := by simpa using q
      have h' : a * c ^ (b.length + 1) + pev c L = 0 := by rw [l]; exact h
      simp only [List.concat_eq_append, List.dropLast_concat, pev_add, pev_smul, pev, pev_append, List.getLastD_concat]
      push_cast
      linear_combination -(t : ℝ) * h'
  · rw [pev_smul]; simp [pev]
theorem pev_redA {a : ℕ} {L : List Int} (h : IsRootA a L c) : ∀ p : List Int, pev c (redA a L p) = a ^ p.length * pev c p
  | [] => by
    simp only [redA]
    have : ∀ M : List Int, pev c (M.map fun _ => 0) = 0 := fun M => by
      induction M with
      | nil => rfl
      | cons a M ih => simp only [List.map_cons, pev, ih]; simp
    rw [this]; simp [pev]
  | x :: p => by simp only [redA, pev_add, pev_shiftA h, pev_redA h p, pev, List.length_cons]; push_cast; ring

variable {X : Data} {n N : ℕ}

theorem inner_confA (hE : 0 < X.E) (w0 : Wt X c 0) (w1 : Wt X c 1) (w2 : Wt X c 2) {a : ℕ} (a0 : 0 < a) (hr : IsRootA a X.L c) (i j : Fin n) {q : List Int}
    (h : X.eqA a i j q = true) : ⟪conf X n c i, conf X n c j⟫ = pev c q := by
  have z := pev_zero (c := c) h
  rw [pev_redA hr] at z
  replace z := (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ (by exact_mod_cast a0.ne'))
  simp only [Data.difA, pev_add, pev_smul, pev_mul] at z
  have E0 : (X.E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  have t (k : ℕ) (w : Wt X c k) : (X.E : ℝ) * (crd X c i k * crd X c j k) = X.mu.getD k 0 * (pev c (X.pw k) * (pev c (X.px i k) * pev c (X.px j k))) := by
    have m : (X.mu.getD k 0 : ℝ) * X.e.getD k 0 * X.d.getD k 0 ^ 2 = X.E := by exact_mod_cast w.mu
    have e0 := w.e.ne'
    have d0 := w.d.ne'
    unfold crd
    have s := Real.mul_self_sqrt w.nn
    calc _ = X.E * ((√(pev c (X.pw k) / X.e.getD k 0) * √(pev c (X.pw k) / X.e.getD k 0)) * (pev c (X.px i k) / X.d.getD k 0 * (pev c (X.px j k) / X.d.getD k 0))) := by ring
      _ = _ := by rw [s, ← m]; field_simp
  refine mul_left_cancel₀ E0 ?_
  unfold conf
  rw [RefK.mk3_inner, mul_add, mul_add, t 0 w0, t 1 w1, t 2 w2]
  push_cast at z
  linear_combination z

/-- **The reference.** `K`: the contacts of the data; `C`: the list of the local certificate, `T`: its table, `a'`: the leading coefficient. -/
theorem refLA (h : N = n + n) (X : Data) {T : List (List Int)} {C : List (ℕ × ℕ)} {lo hi : ℕ} {a' : ℕ} (a0 : 0 < a') (chk : X.checkA a' n = true) (hr : IsRootA a' X.L c)
    (h1 : (X.c0 : ℝ) / X.D ≤ c) (h2 : c ≤ ((X.c0 : ℝ) + 1) / X.D) (hlo : lo * X.D ≤ X.c0 * 10 ^ 15) (hhi : (X.c0 + 1) * 10 ^ 15 ≤ hi * X.D)
    (hT : ((List.range n).all fun i => (List.range 3).all fun k => co T i k == co X.T i k && co T (i + n) k == -co X.T i k) = true)
    (hC : (C.all fun e => X.K.any fun p => (e.1 % n == p.1 && e.2 % n == p.2.1 || e.1 % n == p.2.1 && e.2 % n == p.1) && (p.2.2 == if (e.1 < n) = (e.2 < n) then 1 else -1)) = true) :
    RefL h T C lo hi c (conf X n c) := by
  simp only [Data.checkA, Bool.and_eq_true] at chk
  obtain ⟨⟨k1, k2⟩, k3⟩ := chk
  have D1 : 0 < X.D := by simp only [Data.ok1, Bool.and_eq_true, decide_eq_true_eq] at k1; exact k1.1.1.2
  have D0 : (0:ℝ) < X.D := by exact_mod_cast D1
  have c1 : (X.c0 : ℝ) ≤ c * X.D := (div_le_iff₀ D0).mp h1
  have c2 : c * X.D ≤ X.c0 + 1 := (le_div_iff₀ D0).mp h2
  obtain ⟨E1, -, S1, w0, w1, w2⟩ := ok1_spec k1 c1 c2
  simp only [Data.ok2A, Bool.and_eq_true] at k2
  have unit : OnSphere (conf X n c) := fun i => by
    have := inner_confA E1 w0 w1 w2 a0 hr i i (List.all_eq_true.mp k2.1 i (List.mem_range.mpr i.2))
    rw [real_inner_self_eq_norm_sq] at this
    have p : pev c [1] = 1 := by simp [pev]
    rw [p] at this
    nlinarith [norm_nonneg (conf X n c i)]
  have nr (i : Fin n) (m : Fin 3) : |conf X n c i m - (co X.T i m : ℝ) / 10 ^ 12| ≤ 1 / 10 ^ 11 := by
    have a := List.all_eq_true.mp (List.all_eq_true.mp k3 i (List.mem_range.mpr i.2)) m (List.mem_range.mpr m.2)
    have w : Wt X c m := by fin_cases m; exacts [w0, w1, w2]
    obtain ⟨b1, b2⟩ := rng_sound (S := X.S) D1 c1 c2 (X.px i m)
    unfold Data.rg at a
    generalize rng X.c0 X.D X.S (X.px i m) = z at *
    simp only [Bool.and_eq_true, decide_eq_true_eq] at a
    obtain ⟨a1, a2⟩ := a
    have s0 : (0:ℝ) < X.S := by exact_mod_cast S1
    have r0 : (0:ℝ) ≤ X.r.getD m 0 := Nat.cast_nonneg _
    have g1 := w.lo
    have g2 := w.hi
    show |√(pev c (X.pw m) / X.e.getD m 0) * (pev c (X.px i m) / X.d.getD m 0) - _| ≤ _
    generalize √(pev c (X.pw m) / X.e.getD m 0) = s at *
    generalize pev c (X.px i m) = v at *
    have d0 := w.d
    generalize (X.d.getD m 0) = dd at *
    generalize (X.r.getD m 0) = r at *
    have ss : 0 ≤ s * X.S := r0.trans g1
    have l1 : (((if 0 ≤ z.1 then z.1 * (r : Int) else z.1 * ((r : Int) + 1)) : Int) : ℝ) ≤ s * v * (X.S * X.S) := by
      split_ifs with q
      · have : (0:ℝ) ≤ z.1 := by exact_mod_cast q
        push_cast; nlinarith [mul_le_mul b1 g1 r0 (this.trans b1)]
      · have : (z.1:ℝ) < 0 := by exact_mod_cast not_le.mp q
        push_cast; nlinarith [mul_le_mul_of_nonneg_right b1 ss, mul_le_mul_of_nonpos_left g2 this.le]
    have l2 : s * v * (X.S * X.S) ≤ (((if 0 ≤ z.2 then z.2 * ((r : Int) + 1) else z.2 * (r : Int)) : Int) : ℝ) := by
      split_ifs with q
      · have : (0:ℝ) ≤ z.2 := by exact_mod_cast q
        push_cast; nlinarith [mul_le_mul_of_nonneg_right b2 ss, mul_le_mul_of_nonneg_left g2 this]
      · have : (z.2:ℝ) < 0 := by exact_mod_cast not_le.mp q
        push_cast; nlinarith [mul_le_mul_of_nonneg_right b2 ss, mul_le_mul_of_nonpos_left g1 this.le]
    generalize (if 0 ≤ z.1 then z.1 * (r : Int) else z.1 * ((r : Int) + 1)) = A at *
    generalize (if 0 ≤ z.2 then z.2 * ((r : Int) + 1) else z.2 * (r : Int)) = B at *
    have a1' : (co X.T i m : ℝ) * (X.S * X.S * dd) - 10 * (X.S * X.S * dd) ≤ A * 10 ^ 12 := by exact_mod_cast a1
    have a2' : (B : ℝ) * 10 ^ 12 ≤ (co X.T i m : ℝ) * (X.S * X.S * dd) + 10 * (X.S * X.S * dd) := by exact_mod_cast a2
    have M0 : (0:ℝ) < X.S * X.S * dd := mul_pos (mul_pos s0 s0) d0
    generalize (co X.T i m : ℝ) = t at *
    have e : s * (v / dd) - t / 10 ^ 12 = (s * v * (X.S * X.S) * 10 ^ 12 - t * (X.S * X.S * dd)) / (X.S * X.S * dd * 10 ^ 12) := by field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < X.S * X.S * dd * 10 ^ 12), div_le_iff₀ (by positivity)]
    have f : 1 / 10 ^ 11 * (X.S * X.S * dd * 10 ^ 12 : ℝ) = 10 * (X.S * X.S * dd) := by ring
    rw [f, abs_le]
    constructor <;> nlinarith
  refine ⟨?_, ?_, unit, fun k m => ?_, fun i j e => ?_⟩
  · refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by positivity) D0]; exact_mod_cast hlo
  · refine h2.trans ?_
    rw [div_le_div_iff₀ D0 (by positivity)]; exact_mod_cast hhi
  · rcases lab_or h k with ⟨i, rfl | rfl⟩
    · have a := List.all_eq_true.mp (List.all_eq_true.mp hT i (List.mem_range.mpr i.2)) m (List.mem_range.mpr m.2)
      simp only [Bool.and_eq_true, beq_iff_eq] at a
      rw [lift_lab, lab_val, a.1]; exact nr i m
    · have a := List.all_eq_true.mp (List.all_eq_true.mp hT i (List.mem_range.mpr i.2)) m (List.mem_range.mpr m.2)
      simp only [Bool.and_eq_true, beq_iff_eq] at a
      rw [lift_tau, lift_lab]
      have v : ((tau h (lab h i) : Fin N) : ℕ) = i + n := by rw [tau_val, lab_val, if_pos i.2]
      have := nr i m
      rw [v, a.2, PiLp.neg_apply]
      push_cast
      rw [← abs_neg]; convert this using 2; ring
  · obtain ⟨p, hp, q⟩ := List.any_eq_true.mp (List.all_eq_true.mp hC _ e)
    have hk := List.all_eq_true.mp k2.2 p hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at q
    have sg (k : Fin N) : ∃ (a : Fin n) (s : ℝ), (a : ℕ) = k % n ∧ s = (if (k : ℕ) < n then 1 else -1) ∧ lift h (conf X n c) k = s • conf X n c a := by
      have hk := k.2
      by_cases w : (k : ℕ) < n
      · exact ⟨⟨k, w⟩, 1, (Nat.mod_eq_of_lt w).symm, by rw [if_pos w], by simp [lift, w]⟩
      · refine ⟨⟨k - n, by omega⟩, -1, ?_, by rw [if_neg w], by simp [lift, w]⟩
        show (k : ℕ) - n = k % n
        rw [Nat.mod_eq_sub_mod (not_lt.mp w), Nat.mod_eq_of_lt (by omega)]
    obtain ⟨a, s, ha, hs, la⟩ := sg i
    obtain ⟨b, t, hb, ht, lb⟩ := sg j
    have in' (a b : Fin n) (h : X.eqA a' a b [0, p.2.2] = true) : ⟪conf X n c a, conf X n c b⟫ = c * p.2.2 := by
      rw [inner_confA E1 w0 w1 w2 a0 hr a b h]; simp [pev]
    have ab : ⟪conf X n c a, conf X n c b⟫ = c * p.2.2 := by
      rcases q.1 with q | q
      · exact in' a b (by rw [ha, hb, q.1, q.2]; exact hk)
      · rw [real_inner_comm]; exact in' b a (by rw [ha, hb, q.1, q.2]; exact hk)
    rw [la, lb, real_inner_smul_left, real_inner_smul_right, ab, q.2, hs, ht]
    by_cases u : (i : ℕ) < n <;> by_cases v : (j : ℕ) < n <;> simp [u, v]

end Lines.RefPoly
#print axioms Lines.RefPoly.refLA
