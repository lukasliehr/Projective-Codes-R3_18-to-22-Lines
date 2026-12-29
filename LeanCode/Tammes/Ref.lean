import Tammes.Model
import Tammes.RefFix
import Tammes.RefK

/-! # The reference configuration near a table of coordinates

`IsRef`: unit vectors near the table whose inner products on the list `K` are equal to `c`, and all others (except on `Z`) smaller; elementary estimates for such vectors. -/

noncomputable section
open Finset Matrix
open scoped RealInnerProductSpace
namespace Tammes
namespace RefK

/-! ## Sums -/

theorem sm_eq (f : ℕ → ℤ) (n : ℕ) : sm f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem dot_eq (a b : List ℤ) (m : ℕ) (h : a.length ≤ m) : dot a b = ∑ k ∈ range m, a.getD k 0 * b.getD k 0 := by
  induction a generalizing b m with
  | nil => simp [dot]
  | cons x a ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by simp at h; omega)
    rw [sum_range_succ']
    cases b with
    | nil => simp [dot]
    | cons y b =>
      simp only [dot, List.getD_cons_succ, List.getD_cons_zero]
      rw [ih b m (by simpa using h), add_comm]

/-! ## The points as functions of the variables -/
variable (X : Data)

/-- a vector of variables, continued by 0 -/
def ext (y : Fin X.m → ℝ) (k : ℕ) : ℝ := if h : k < X.m then y ⟨k, h⟩ else 0

/-- the value of the signed number `a` -/
def vl (y : Fin X.m → ℝ) (a : ℤ) : ℝ := (a.sign : ℝ) * ext X y (a.natAbs - 1)

/-- coordinate `c` of the point `i` in the symmetric frame -/
def P (y : Fin X.m → ℝ) (i c : ℕ) : ℝ := vl X y (at2 X.co i c)

/-- the inner product in the symmetric frame -/
def Gr (y : Fin X.m → ℝ) (i j : ℕ) : ℝ := P X y i 0 * P X y j 0 + P X y i 1 * P X y j 1 + P X y i 2 * P X y j 2

/-- the centre -/
def y0 (k : Fin X.m) : ℝ := (X.y.getD k 0 : ℝ) / X.D

variable {X}

theorem ext_sub (u v : Fin X.m → ℝ) (k : ℕ) : ext X (u - v) k = ext X u k - ext X v k := by
  unfold ext; split <;> simp

theorem ext_le (w : Fin X.m → ℝ) (k : ℕ) : |ext X w k| ≤ ‖w‖ := by
  unfold ext; split
  · rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w _
  · simp

theorem vl_sub (u v : Fin X.m → ℝ) (a : ℤ) : vl X (u - v) a = vl X u a - vl X v a := by unfold vl; rw [ext_sub]; ring

theorem sign_le (a : ℤ) : |(a.sign : ℝ)| ≤ 1 := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
  · rw [h]; norm_num
  · rw [Int.sign_eq_one_of_pos h]; norm_num

theorem vl_le (w : Fin X.m → ℝ) (a : ℤ) : |vl X w a| ≤ ‖w‖ := by
  unfold vl; rw [abs_mul]
  calc _ ≤ 1 * ‖w‖ := mul_le_mul (sign_le a) (ext_le w _) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem vl_y0 (hl : X.y.length = X.m) (a : ℤ) : vl X (y0 X) a = (val X.y a : ℝ) / X.D := by
  have e : ext X (y0 X) (a.natAbs - 1) = (X.y.getD (a.natAbs - 1) 0 : ℝ) / X.D := by
    unfold ext y0; split
    · rfl
    · rename_i h; rw [List.getD_eq_default _ _ (by omega)]; simp
  unfold vl val; rw [e]; push_cast; ring

/-- the derivative -/
theorem un_sum (w : Fin X.m → ℝ) (a : ℤ) : ∑ k : Fin X.m, (un k a : ℝ) * w k = vl X w a := by
  unfold vl ext un
  by_cases h : a.natAbs - 1 < X.m
  · rw [dif_pos h]
    by_cases a0 : a = 0
    · subst a0; simp
    · rw [Finset.sum_eq_single ⟨a.natAbs - 1, h⟩]
      · rw [if_pos (by have := Int.natAbs_pos.mpr a0; simp; omega)]
      · intro k _ hk
        rw [if_neg (fun e => hk (Fin.ext (by simp; omega)))]; simp
      · simp
  · rw [dif_neg h, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg (by have := k.2; omega)]; simp

/-! ## Equal polynomials -/

def tv (y : Fin X.m → ℝ) (t : ℤ × ℕ × ℕ) : ℝ := (t.1 : ℝ) * (ext X y t.2.1 * ext X y t.2.2)

theorem tv_tm (y : Fin X.m → ℝ) (a b : ℤ) : tv y (tm a b) = vl X y a * vl X y b := by
  unfold tm tv vl
  split
  · rename_i h
    have : (a.sign : ℝ) * b.sign = 0 := by exact_mod_cast h
    simp only [Int.cast_zero, zero_mul]
    linear_combination (-(ext X y (a.natAbs - 1) * ext X y (b.natAbs - 1))) * this
  · push_cast
    rcases le_total (a.natAbs - 1) (b.natAbs - 1) with h | h
    · rw [min_eq_left h, max_eq_right h]; ring
    · rw [min_eq_right h, max_eq_left h]; ring

theorem gr_tms (y : Fin X.m → ℝ) (i j : ℕ) : Gr X y i j = ((X.tms i j).map (tv y)).sum := by
  simp only [Data.tms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tv_tm, Gr, P]; ring

/-- the equation number `l` -/
def eqn (X : Data) (l : ℕ) : ℕ × ℕ := X.eq.getD l (0, 0)

theorem same_spec {i j : ℕ} (h : X.same i j = true) (y : Fin X.m → ℝ) :
    ∃ l < X.m, (i = j ↔ (eqn X l).1 = (eqn X l).2) ∧ Gr X y i j = Gr X y (eqn X l).1 (eqn X l).2 := by
  simp only [Data.same, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨l, hl, a, b⟩ := h
  refine ⟨l, hl, a, ?_⟩
  rw [gr_tms, gr_tms]
  exact ((List.isPerm_iff.mp b).map _).sum_eq

/-! ## The system -/

/-- the right side of an equation: `1` or `c` -/
def rh (y : Fin X.m → ℝ) (e : ℕ × ℕ) : ℝ := if e.1 = e.2 then 1 else ext X y (X.m - 1)

def F (X : Data) (y : Fin X.m → ℝ) (l : Fin X.m) : ℝ := Gr X y (eqn X l).1 (eqn X l).2 - rh y (eqn X l)
def Jm (X : Data) : Matrix (Fin X.m) (Fin X.m) ℝ := fun l k => (at2 X.JT k l : ℝ) / X.D
def Bm (X : Data) : Matrix (Fin X.m) (Fin X.m) ℝ := fun h l => (at2 X.B h l : ℝ) / X.S

theorem jac_mul (D0 : (X.D : ℝ) ≠ 0) (hl : X.y.length = X.m) (w : Fin X.m → ℝ) (l : Fin X.m)
    (h : ∀ k : Fin X.m, at2 X.JT k l = X.jac k (eqn X l).1 (eqn X l).2) :
    (Jm X *ᵥ w) l = (P X (y0 X) (eqn X l).1 0 * P X w (eqn X l).2 0 + P X w (eqn X l).1 0 * P X (y0 X) (eqn X l).2 0)
      + (P X (y0 X) (eqn X l).1 1 * P X w (eqn X l).2 1 + P X w (eqn X l).1 1 * P X (y0 X) (eqn X l).2 1)
      + (P X (y0 X) (eqn X l).1 2 * P X w (eqn X l).2 2 + P X w (eqn X l).1 2 * P X (y0 X) (eqn X l).2 2)
      - if (eqn X l).1 = (eqn X l).2 then 0 else ext X w (X.m - 1) := by
  generalize eqn X l = e at h ⊢
  have last : (∑ k : Fin X.m, ((if (k : ℕ) = X.m - 1 then (X.D : ℤ) else 0 : ℤ) : ℝ) * w k) = X.D * ext X w (X.m - 1) := by
    have m0 : X.m - 1 < X.m := by have := l.2; omega
    rw [Finset.sum_eq_single ⟨X.m - 1, m0⟩]
    · simp [ext, m0]
    · intro k _ hk; rw [if_neg (fun e => hk (Fin.ext e))]; simp
    · simp
  have dg (c : ℕ) : ∑ k : Fin X.m, (X.dg k e.1 e.2 c : ℝ) * w k = X.D * (P X (y0 X) e.1 c * P X w e.2 c + P X w e.1 c * P X (y0 X) e.2 c) := by
    unfold P Data.dg Data.pt
    rw [vl_y0 hl, vl_y0 hl, ← un_sum w (at2 X.co e.1 c), ← un_sum w (at2 X.co e.2 c)]
    push_cast
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    have : ∑ k : Fin X.m, (un k (at2 X.co e.1 c) : ℝ) * ((val X.y (at2 X.co e.2 c) : ℝ) * w k) =
        (val X.y (at2 X.co e.2 c) : ℝ) * ∑ k : Fin X.m, (un k (at2 X.co e.1 c) : ℝ) * w k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [this]; field_simp
  have key : (Jm X *ᵥ w) l * X.D = ∑ k : Fin X.m, (X.jac k e.1 e.2 : ℝ) * w k := by
    show (∑ k, Jm X l k * w k) * X.D = _
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    unfold Jm; rw [h k]; field_simp
  refine mul_right_cancel₀ D0 (key.trans ?_)
  have split : ∑ k : Fin X.m, (X.jac k e.1 e.2 : ℝ) * w k = ∑ k : Fin X.m, (X.dg k e.1 e.2 0 : ℝ) * w k + ∑ k : Fin X.m, (X.dg k e.1 e.2 1 : ℝ) * w k
      + ∑ k : Fin X.m, (X.dg k e.1 e.2 2 : ℝ) * w k - ∑ k : Fin X.m, ((if e.1 = e.2 then 0 else if (k : ℕ) = X.m - 1 then (X.D : ℤ) else 0 : ℤ) : ℝ) * w k := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by unfold Data.jac; push_cast; ring
  rw [split, dg, dg, dg]
  by_cases q : e.1 = e.2
  · simp only [if_pos q]; simp; ring
  · simp only [if_neg q]; rw [last]; ring

theorem P_le (w : Fin X.m → ℝ) (i c : ℕ) : |P X w i c| ≤ ‖w‖ := vl_le w _
theorem P_sub (u v : Fin X.m → ℝ) (i c : ℕ) : P X (u - v) i c = P X u i c - P X v i c := vl_sub u v _

/-- the nonlinear part of one product -/
theorem quad {a b a' b' p q r s : ℝ} (ha : |a - p| ≤ r) (hb : |b' - q| ≤ r) (x : |a - a'| ≤ s) (y : |b - b'| ≤ s) (r0 : 0 ≤ r) :
    |a * b - a' * b' - (p * (b - b') + (a - a') * q)| ≤ 2 * r * s := by
  have e : a * b - a' * b' - (p * (b - b') + (a - a') * q) = (a - p) * (b - b') + (a - a') * (b' - q) := by ring
  rw [e]
  have s0 : 0 ≤ s := (abs_nonneg _).trans x
  calc _ ≤ |(a - p) * (b - b')| + |(a - a') * (b' - q)| := abs_add_le _ _
    _ ≤ r * s + s * r := by rw [abs_mul, abs_mul]; exact add_le_add (mul_le_mul ha y (abs_nonneg _) r0) (mul_le_mul x hb (abs_nonneg _) s0)
    _ = _ := by ring

/-! ## The solution -/

/-- the radius -/
def rad (X : Data) : ℝ := (X.rn : ℝ) / X.D

theorem allR {n : ℕ} {p : ℕ → Bool} (h : (List.range n).all p = true) {k : ℕ} (hk : k < n) : p k = true :=
  List.all_eq_true.mp h k (List.mem_range.mpr hk)

structure Ok1 (X : Data) : Prop where
  D : 0 < X.D
  S : 0 < X.S
  d : 0 < X.d
  m : 0 < X.m
  r : X.rn ≤ X.D
  b : 24 * X.b * X.rn ≤ X.D
  len : X.y.length = X.m
  two : ∀ v ∈ X.y, v.natAbs ≤ 2 * X.D
  lo : (X.lo : ℤ) * X.D ≤ (X.yc - X.rn) * 10 ^ 15
  hi : (X.yc + X.rn) * 10 ^ 15 ≤ (X.hi : ℤ) * X.D

theorem ok1_spec (h : X.ok1 = true) : Ok1 X := by
  simp only [Data.ok1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem gram_y0 (hl : X.y.length = X.m) (i j : ℕ) : Gr X (y0 X) i j = (X.gram i j : ℝ) / X.D ^ 2 := by
  unfold Gr P Data.gram Data.pt
  simp only [vl_y0 hl]; push_cast; ring

theorem yc_y0 (o : Ok1 X) : ext X (y0 X) (X.m - 1) = (X.yc : ℝ) / X.D := by
  unfold ext y0 Data.yc; rw [dif_pos (by have := o.m; omega)]

theorem solve (o : Ok1 X) (h2 : X.ok2 = true) (h3 : X.ok3 = true) (h4 : X.ok4 = true) :
    ∃ y : Fin X.m → ℝ, ‖y - y0 X‖ ≤ rad X ∧ ∀ l, F X y l = 0 := by
  have D0 : (0 : ℝ) < X.D := by exact_mod_cast o.D
  have S0 : (0 : ℝ) < X.S := by exact_mod_cast o.S
  have r0 : 0 ≤ rad X := by unfold rad; positivity
  have br : 24 * (X.b : ℝ) * rad X ≤ 1 := by
    have : (24 : ℝ) * X.b * X.rn ≤ X.D := by exact_mod_cast o.b
    unfold rad; rw [← mul_div_assoc]; exact (div_le_one D0).mpr this
  have J2 : ∀ (l k : Fin X.m), at2 X.JT k l = X.jac k (eqn X l).1 (eqn X l).2 := fun l k => by
    have := allR (allR h2 k.2) l.2
    exact of_decide_eq_true this
  suffices key : ∃ y, ‖y - y0 X‖ ≤ rad X ∧ F X y = 0 by
    obtain ⟨y, hy, z⟩ := key
    exact ⟨y, hy, fun l => congrFun z l⟩
  refine exists_zero (F X) (Bm X) (Jm X) (y0 X) (r := rad X) (a := 1 / 4) (b := X.b) (L := 6 * rad X) (s := rad X / 2) r0 (by norm_num)
    (Nat.cast_nonneg _) (by positivity) (by positivity) ?_ ?_ ?_ ?_ (by linarith) (by nlinarith)
  · -- the nonlinear part
    intro u v hu hv l
    rw [jac_mul D0.ne' o.len (u - v) l (J2 l)]
    have q (c : ℕ) := quad (a := P X u (eqn X l).1 c) (b := P X u (eqn X l).2 c) (a' := P X v (eqn X l).1 c) (b' := P X v (eqn X l).2 c)
      (p := P X (y0 X) (eqn X l).1 c) (q := P X (y0 X) (eqn X l).2 c) (r := rad X) (s := ‖u - v‖)
      (by rw [← P_sub]; exact (P_le _ _ _).trans hu) (by rw [← P_sub]; exact (P_le _ _ _).trans hv)
      (by rw [← P_sub]; exact P_le _ _ _) (by rw [← P_sub]; exact P_le _ _ _) r0
    have q0 := abs_le.mp (q 0)
    have q1 := abs_le.mp (q 1)
    have q2 := abs_le.mp (q 2)
    have e : F X u l - F X v l - (P X (y0 X) (eqn X l).1 0 * P X (u - v) (eqn X l).2 0 + P X (u - v) (eqn X l).1 0 * P X (y0 X) (eqn X l).2 0
      + (P X (y0 X) (eqn X l).1 1 * P X (u - v) (eqn X l).2 1 + P X (u - v) (eqn X l).1 1 * P X (y0 X) (eqn X l).2 1)
      + (P X (y0 X) (eqn X l).1 2 * P X (u - v) (eqn X l).2 2 + P X (u - v) (eqn X l).1 2 * P X (y0 X) (eqn X l).2 2)
      - if (eqn X l).1 = (eqn X l).2 then 0 else ext X (u - v) (X.m - 1)) =
      (P X u (eqn X l).1 0 * P X u (eqn X l).2 0 - P X v (eqn X l).1 0 * P X v (eqn X l).2 0 -
        (P X (y0 X) (eqn X l).1 0 * (P X u (eqn X l).2 0 - P X v (eqn X l).2 0) + (P X u (eqn X l).1 0 - P X v (eqn X l).1 0) * P X (y0 X) (eqn X l).2 0))
      + (P X u (eqn X l).1 1 * P X u (eqn X l).2 1 - P X v (eqn X l).1 1 * P X v (eqn X l).2 1 -
        (P X (y0 X) (eqn X l).1 1 * (P X u (eqn X l).2 1 - P X v (eqn X l).2 1) + (P X u (eqn X l).1 1 - P X v (eqn X l).1 1) * P X (y0 X) (eqn X l).2 1))
      + (P X u (eqn X l).1 2 * P X u (eqn X l).2 2 - P X v (eqn X l).1 2 * P X v (eqn X l).2 2 -
        (P X (y0 X) (eqn X l).1 2 * (P X u (eqn X l).2 2 - P X v (eqn X l).2 2) + (P X u (eqn X l).1 2 - P X v (eqn X l).1 2) * P X (y0 X) (eqn X l).2 2)) := by
      simp only [F, rh, Gr, P_sub]
      split
      · ring
      · rw [ext_sub]; ring
    rw [e]
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith
  · -- the approximate inverse
    intro h
    have c := allR h3 h.2
    simp only [decide_eq_true_eq, sm_eq] at c
    have e (k : Fin X.m) : |(1 - Bm X * Jm X) h k| =
        ((((if (h : ℕ) = k then (X.S : ℤ) * X.D else 0) - dot (X.B.getD h []) (X.JT.getD k [])).natAbs : ℤ) : ℝ) / (X.S * X.D) := by
      have l4 := allR h4 h.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at l4
      have x : (1 - Bm X * Jm X) h k = (((if (h : ℕ) = k then (X.S : ℤ) * X.D else 0) - dot (X.B.getD h []) (X.JT.getD k []) : ℤ) : ℝ) / (X.S * X.D) := by
        rw [dot_eq _ _ X.m l4.2, Matrix.sub_apply, Matrix.mul_apply]
        push_cast
        rw [← Fin.sum_univ_eq_sum_range (fun i => (((X.B.getD h []).getD i 0 : ℤ) : ℝ) * (((X.JT.getD k []).getD i 0 : ℤ) : ℝ)) X.m, sub_div, sum_div]
        congr 1
        · by_cases q : h = k
          · subst q; simp; field_simp
          · rw [Matrix.one_apply_ne q, if_neg (fun e => q (Fin.ext e))]; simp
        · refine sum_congr rfl fun l _ => ?_
          unfold Bm Jm at2; field_simp
      rw [x, abs_div, abs_of_pos (mul_pos S0 D0), Int.natCast_natAbs, Int.cast_abs]
    simp only [e]
    rw [← sum_div, div_le_iff₀ (mul_pos S0 D0),
      Fin.sum_univ_eq_sum_range (fun k => ((((if (h : ℕ) = k then (X.S : ℤ) * X.D else 0) - dot (X.B.getD h []) (X.JT.getD k [])).natAbs : ℤ) : ℝ)) X.m]
    have c' : (4 : ℝ) * ∑ k ∈ range X.m, ((((if (h : ℕ) = k then (X.S : ℤ) * X.D else 0) - dot (X.B.getD h []) (X.JT.getD k [])).natAbs : ℤ) : ℝ) ≤ X.S * X.D := by
      exact_mod_cast c
    linarith
  · -- its size
    intro h
    have c := allR h4 h.2
    simp only [Bool.and_eq_true, decide_eq_true_eq, sm_eq] at c
    have e (l : Fin X.m) : |Bm X h l| = (((at2 X.B h l).natAbs : ℤ) : ℝ) / X.S := by
      unfold Bm; rw [abs_div, abs_of_pos S0, Int.natCast_natAbs, Int.cast_abs]
    simp only [e]
    rw [← sum_div, div_le_iff₀ S0, Fin.sum_univ_eq_sum_range (fun l => (((at2 X.B h l).natAbs : ℤ) : ℝ)) X.m]
    exact_mod_cast c.1.1
  · -- the residual
    intro h
    have c := allR h4 h.2
    simp only [Bool.and_eq_true, decide_eq_true_eq, sm_eq] at c
    have f (l : Fin X.m) : F X (y0 X) l = (X.res (eqn X l).1 (eqn X l).2 : ℝ) / X.D ^ 2 := by
      unfold F rh Data.res; rw [gram_y0 o.len, yc_y0 o]
      push_cast
      split <;> field_simp
    have e : (Bm X *ᵥ F X (y0 X)) h = ((∑ l ∈ range X.m, at2 X.B h l * X.res (eqn X l).1 (eqn X l).2 : ℤ) : ℝ) / (X.S * X.D ^ 2) := by
      show ∑ l, Bm X h l * F X (y0 X) l = _
      push_cast
      rw [sum_div, ← Fin.sum_univ_eq_sum_range (fun l => (at2 X.B h l : ℝ) * (X.res (eqn X l).1 (eqn X l).2 : ℝ) / (X.S * X.D ^ 2)) X.m]
      refine sum_congr rfl fun l _ => ?_
      rw [f l]; unfold Bm; field_simp
    have c' : 2 * |((∑ l ∈ range X.m, at2 X.B h l * X.res (eqn X l).1 (eqn X l).2 : ℤ) : ℝ)| ≤ X.rn * X.S * X.D := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast c.1.2
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < X.S * X.D ^ 2), div_le_iff₀ (by positivity)]
    unfold rad
    have g : (X.rn : ℝ) / X.D / 2 * (X.S * X.D ^ 2) = X.rn * X.S * X.D / 2 := by field_simp
    rw [g]; linarith

/-! ## The configuration -/

/-- What the reference satisfies: near the table `T` (unit `10⁻¹²`), inner product `c` on `K`, less than `c` on all other pairs except `Z`. -/
structure IsRef {N : ℕ} (T : Fin N → Fin 3 → ℤ) (K Z : List (ℕ × ℕ)) (lo hi : ℕ) (c : ℝ) (X : Fin N → V) : Prop where
  lo : (lo / 10 ^ 15 : ℝ) ≤ c
  hi : c ≤ (hi / 10 ^ 15 : ℝ)
  sph : OnSphere X
  tab : ∀ i m, |X i m - (T i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11
  con : ∀ i j : Fin N, ((i : ℕ), (j : ℕ)) ∈ K → ⟪X i, X j⟫ = c
  sep : ∀ i j : Fin N, i < j → ((i : ℕ), (j : ℕ)) ∉ K → ((i : ℕ), (j : ℕ)) ∉ Z → ⟪X i, X j⟫ < c

/-- the point `i` in the frame of the table -/
def Q (X : Data) (y : Fin X.m → ℝ) (i a : ℕ) : ℝ :=
  ((at2 X.M a 0 : ℝ) * P X y i 0 + (at2 X.M a 1 : ℝ) * P X y i 1 + (at2 X.M a 2 : ℝ) * P X y i 2) / X.d

theorem Q_inner (d0 : 0 < X.d) (h : ∀ a < 3, ∀ b < 3, at2 X.M 0 a * at2 X.M 0 b + at2 X.M 1 a * at2 X.M 1 b + at2 X.M 2 a * at2 X.M 2 b =
    if a = b then (X.d : ℤ) * X.d else 0) (y : Fin X.m → ℝ) (i j : ℕ) :
    Q X y i 0 * Q X y j 0 + Q X y i 1 * Q X y j 1 + Q X y i 2 * Q X y j 2 = Gr X y i j := by
  have d1 : (0 : ℝ) < X.d := by exact_mod_cast d0
  have g (a b : ℕ) (ha : a < 3) (hb : b < 3) : (at2 X.M 0 a : ℝ) * at2 X.M 0 b + (at2 X.M 1 a : ℝ) * at2 X.M 1 b + (at2 X.M 2 a : ℝ) * at2 X.M 2 b =
      if a = b then (X.d : ℝ) * X.d else 0 := by have := h a ha b hb; exact_mod_cast this
  have g00 := g 0 0 (by norm_num) (by norm_num)
  have g01 := g 0 1 (by norm_num) (by norm_num)
  have g02 := g 0 2 (by norm_num) (by norm_num)
  have g11 := g 1 1 (by norm_num) (by norm_num)
  have g12 := g 1 2 (by norm_num) (by norm_num)
  have g22 := g 2 2 (by norm_num) (by norm_num)
  norm_num at g00 g01 g02 g11 g12 g22
  refine mul_right_cancel₀ (mul_pos d1 d1).ne' ?_
  unfold Q Gr
  generalize P X y i 0 = a0; generalize P X y i 1 = a1; generalize P X y i 2 = a2
  generalize P X y j 0 = b0; generalize P X y j 1 = b1; generalize P X y j 2 = b2
  have e : ∀ u v w u' v' w' : ℝ, (u / X.d * (u' / X.d) + v / X.d * (v' / X.d) + w / X.d * (w' / X.d)) * ((X.d : ℝ) * X.d) = u * u' + v * v' + w * w' := by
    intros; field_simp
  rw [e]
  linear_combination a0 * b0 * g00 + (a0 * b1 + a1 * b0) * g01 + (a0 * b2 + a2 * b0) * g02 + a1 * b1 * g11 + (a1 * b2 + a2 * b1) * g12 + a2 * b2 * g22

/-- a point from its coordinates -/
def mk3 (f : ℕ → ℝ) : V := WithLp.toLp 2 fun a : Fin 3 => f a

theorem mk3_inner (f g : ℕ → ℝ) : ⟪mk3 f, mk3 g⟫ = f 0 * g 0 + f 1 * g 1 + f 2 * g 2 := by
  simp [mk3, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem at2_dvd {a : ℤ} {d : ℕ} (d0 : 0 < d) (h : a.natAbs ≤ d) : |(a : ℝ) / d| ≤ 1 := by
  have d1 : (0 : ℝ) < d := by exact_mod_cast d0
  rw [abs_div, abs_of_pos d1, div_le_one d1, ← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast h

/-- **Existence of the reference.** -/
theorem Data.exists_ref (X : Data) (h : X.check = true) {N : ℕ} (hn : X.n = N) {T : Fin N → Fin 3 → ℤ} (hT : ∀ i m, T i m = at2 X.T i m) :
    ∃ (c : ℝ) (Y : Fin N → V), IsRef T X.K X.Z X.lo X.hi c Y := by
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
  refine ⟨ext X y (X.m - 1), Y, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [inn, eqs this.2, if_neg this.1]
  · intro i j ij nK nZ
    have c := allR (allR h6 j.2) (show (i : ℕ) < j from ij)
    simp only [Bool.or_eq_true, List.contains_iff_mem, nK, nZ, false_or, decide_eq_true_eq] at c
    have c' : (X.gram i j : ℝ) + 16 * X.rn * X.D < X.yc * X.D := by exact_mod_cast c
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

end RefK
end Tammes
#print axioms Tammes.RefK.Data.exists_ref
