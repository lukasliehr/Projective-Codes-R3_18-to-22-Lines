import Lines.TriAng
import Tammes.FaceNode

/-! # Angles at the corners of a box: the directions `(8 + i) ^ j`

`dir8 j` is the exact Gaussian integer `(8 + i) ^ j`, its angle is `j * arctan (1 / 8)`. `angle_dir`: the exact formula. `angle_dir_mem`: bounds, with the numbers `t = U (x - y z)`,
`d0 <= U sqrt D <= d1` in an arbitrary unit `U`; all conditions are linear in `t`, `d0`, `d1`. `angle_dir_poly`: the same with the polynomial `aT` of `Tammes/FaceNode.lean`. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Real Set

/-- `(8 + i) ^ j` -/
def dir8 : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | j + 1 => (8 * (dir8 j).1 - (dir8 j).2, (dir8 j).1 + 8 * (dir8 j).2)

def th8 : ℝ := arctan (1 / 8)

theorem th8_cs : √65 * cos th8 = 8 ∧ √65 * sin th8 = 1 := by
  have c := cos_arctan_pos (1 / 8)
  have r : (√65 : ℝ) ^ 2 = 65 := sq_sqrt (by norm_num)
  have r0 : (0:ℝ) < √65 := sqrt_pos.mpr (by norm_num)
  have h : √65 * cos th8 = 8 := by
    have h2 : (√65 * cos th8) ^ 2 = 8 ^ 2 := by unfold th8; rw [mul_pow, r, cos_sq_arctan]; norm_num
    exact (pow_left_inj₀ (mul_pos r0 c).le (by norm_num) two_ne_zero).mp h2
  refine ⟨h, ?_⟩
  have := tan_arctan (1 / 8)
  rw [tan_eq_sin_div_cos, div_eq_iff c.ne'] at this
  unfold th8 at *
  rw [this]; linarith

theorem dir8_cs : ∀ j : ℕ, ((dir8 j).1 : ℝ) = √65 ^ j * cos (j * th8) ∧ ((dir8 j).2 : ℝ) = √65 ^ j * sin (j * th8)
  | 0 => by simp [dir8]
  | j + 1 => by
    obtain ⟨a, b⟩ := dir8_cs j
    obtain ⟨c, s⟩ := th8_cs
    have e : ((j + 1 : ℕ) : ℝ) * th8 = j * th8 + th8 := by push_cast; ring
    rw [e, cos_add, sin_add, pow_succ]
    simp only [dir8]
    push_cast
    rw [a, b]
    constructor
    · linear_combination (-(√65 ^ j * cos (j * th8))) * c + (√65 ^ j * sin (j * th8)) * s
    · linear_combination (-(√65 ^ j * cos (j * th8))) * s - (√65 ^ j * sin (j * th8)) * c

/-- an angle in the direction `(c, s)`, bounds linear in `sqrt D`, any unit `U` -/
theorem angle_mem_dir {x y z U t d0 d1 T0 T1 c s φ ρ : ℝ} (g : Good x y z) (hU : 0 < U) (ht : (x - y * z) * U = t)
    (p0 : 0 ≤ d0) (p1 : 0 ≤ d1) (h0 : d0 ^ 2 ≤ D x y z * U ^ 2) (h1 : D x y z * U ^ 2 ≤ d1 ^ 2)
    (φ0 : 0 ≤ φ) (φ1 : φ ≤ π) (ρ0 : 0 < ρ) (hc : c = ρ * cos φ) (hs : s = ρ * sin φ) (pos : 0 < t * c + d0 * s)
    (l0 : T0 * (t * c + d0 * s) ≤ d0 * c - t * s) (l1 : T0 * (t * c + d1 * s) ≤ d1 * c - t * s)
    (u0 : d0 * c - t * s ≤ T1 * (t * c + d0 * s)) (u1 : d1 * c - t * s ≤ T1 * (t * c + d1 * s)) :
    φ + arctan T0 ≤ angle x y z ∧ angle x y z ≤ φ + arctan T1 := by
  have s0 : 0 ≤ s := by rw [hs]; exact mul_nonneg ρ0.le (sin_nonneg_of_nonneg_of_le_pi φ0 φ1)
  have dp : 0 < D x y z := g.d
  set d := √(D x y z) * U with hd
  have d2 : d ^ 2 = D x y z * U ^ 2 := by rw [hd, mul_pow, sq_sqrt dp.le]
  have dn : 0 ≤ d := mul_nonneg (sqrt_nonneg _) hU.le
  have e0 : d0 ≤ d := (pow_le_pow_iff_left₀ p0 dn two_ne_zero).mp (by rw [d2]; exact h0)
  have e1 : d ≤ d1 := (pow_le_pow_iff_left₀ dn p1 two_ne_zero).mp (by rw [d2]; exact h1)
  have pd : 0 < t * c + d * s := by nlinarith [mul_le_mul_of_nonneg_right e0 s0]
  have pd' : (x - y * z) * c + √(D x y z) * s = (t * c + d * s) / U := by rw [hd, ← ht]; field_simp
  have qd' : √(D x y z) * c - (x - y * z) * s = (d * c - t * s) / U := by rw [hd, ← ht]; field_simp
  have e := angle_rot g φ0 φ1 ρ0 hc hs (by rw [pd']; exact div_pos pd hU)
  rw [pd', qd', div_div_div_cancel_right₀ hU.ne'] at e
  rw [e]
  have lin : ∀ a b : ℝ, 0 ≤ a + b * d0 → 0 ≤ a + b * d1 → 0 ≤ a + b * d := fun a b q0 q1 => by
    rcases le_total 0 b with p | p
    · nlinarith [mul_le_mul_of_nonneg_left e0 p]
    · nlinarith [mul_le_mul_of_nonpos_left e1 p]
  constructor
  · have := lin (-t * s - T0 * (t * c)) (c - T0 * s) (by linarith) (by linarith)
    have : T0 ≤ (d * c - t * s) / (t * c + d * s) := by rw [le_div_iff₀ pd]; linarith
    linarith [arctan_strictMono.monotone this]
  · have := lin (t * s + T1 * (t * c)) (T1 * s - c) (by linarith) (by linarith)
    have : (d * c - t * s) / (t * c + d * s) ≤ T1 := by rw [div_le_iff₀ pd]; linarith
    linarith [arctan_strictMono.monotone this]

/-- **the angle in a given direction**, exact form -/
theorem angle_dir {x y z : ℝ} (g : Good x y z) (j : ℕ) (hj : j * th8 ≤ π)
    (pos : 0 < (x - y * z) * (dir8 j).1 + √(D x y z) * (dir8 j).2) :
    angle x y z = j * th8 + arctan ((√(D x y z) * (dir8 j).1 - (x - y * z) * (dir8 j).2) / ((x - y * z) * (dir8 j).1 + √(D x y z) * (dir8 j).2)) :=
  angle_rot g (mul_nonneg (Nat.cast_nonneg j) (arctan_nonneg.mpr (by norm_num))) hj (by positivity) (dir8_cs j).1 (dir8_cs j).2 pos

/-- `arctan (1 / 8)` with twelve digits -/
theorem th8_bd : 0.1243549945466 ≤ th8 ∧ th8 ≤ 0.1243549945468 := by
  have := Tammes.FaceK.arctan_pos_bd (y := 1 / 8) (by norm_num)
  unfold Tammes.FaceK.aT at this
  unfold th8
  constructor
  · refine le_trans ?_ this.1; norm_num
  · refine this.2.trans ?_; norm_num

theorem dir_le {j : ℕ} (h : j ≤ 25) : j * th8 ≤ π := by
  have : (j : ℝ) ≤ 25 := by exact_mod_cast h
  nlinarith [th8_bd.2, th8_bd.1, pi_gt_d6]

/-- **bounds of an angle from integers**: `t`, `d0`, `d1` in the unit `U`, `C + i S = (8 + i) ^ j` -/
theorem angle_dir_mem {x y z U t d0 d1 T0 T1 : ℝ} (g : Good x y z) (hU : 0 < U) (ht : (x - y * z) * U = t)
    (p0 : 0 ≤ d0) (p1 : 0 ≤ d1) (h0 : d0 ^ 2 ≤ D x y z * U ^ 2) (h1 : D x y z * U ^ 2 ≤ d1 ^ 2) {j : ℕ} (hj : j ≤ 25)
    (pos : 0 < t * (dir8 j).1 + d0 * (dir8 j).2)
    (l0 : T0 * (t * (dir8 j).1 + d0 * (dir8 j).2) ≤ d0 * (dir8 j).1 - t * (dir8 j).2) (l1 : T0 * (t * (dir8 j).1 + d1 * (dir8 j).2) ≤ d1 * (dir8 j).1 - t * (dir8 j).2)
    (u0 : d0 * (dir8 j).1 - t * (dir8 j).2 ≤ T1 * (t * (dir8 j).1 + d0 * (dir8 j).2)) (u1 : d1 * (dir8 j).1 - t * (dir8 j).2 ≤ T1 * (t * (dir8 j).1 + d1 * (dir8 j).2)) :
    j * th8 + arctan T0 ≤ angle x y z ∧ angle x y z ≤ j * th8 + arctan T1 :=
  angle_mem_dir g hU ht p0 p1 h0 h1 (mul_nonneg (Nat.cast_nonneg j) (arctan_nonneg.mpr (by norm_num))) (dir_le hj) (by positivity) (dir8_cs j).1 (dir8_cs j).2 pos l0 l1 u0 u1

/-- the same with the polynomial `aT`, `|T0|, |T1| <= 3 / 10` -/
theorem angle_dir_poly {x y z U t d0 d1 T0 T1 : ℝ} (g : Good x y z) (hU : 0 < U) (ht : (x - y * z) * U = t)
    (p0 : 0 ≤ d0) (p1 : 0 ≤ d1) (h0 : d0 ^ 2 ≤ D x y z * U ^ 2) (h1 : D x y z * U ^ 2 ≤ d1 ^ 2) {j : ℕ} (hj : j ≤ 25)
    (pos : 0 < t * (dir8 j).1 + d0 * (dir8 j).2)
    (l0 : T0 * (t * (dir8 j).1 + d0 * (dir8 j).2) ≤ d0 * (dir8 j).1 - t * (dir8 j).2) (l1 : T0 * (t * (dir8 j).1 + d1 * (dir8 j).2) ≤ d1 * (dir8 j).1 - t * (dir8 j).2)
    (u0 : d0 * (dir8 j).1 - t * (dir8 j).2 ≤ T1 * (t * (dir8 j).1 + d0 * (dir8 j).2)) (u1 : d1 * (dir8 j).1 - t * (dir8 j).2 ≤ T1 * (t * (dir8 j).1 + d1 * (dir8 j).2))
    (s0 : |T0| ≤ 3 / 10) (s1 : |T1| ≤ 3 / 10) :
    j * th8 + Tammes.FaceK.aT T0 - 14 / 2 ^ 30 ≤ angle x y z ∧ angle x y z ≤ j * th8 + Tammes.FaceK.aT T1 + 14 / 2 ^ 30 := by
  have m := angle_dir_mem g hU ht p0 p1 h0 h1 hj pos l0 l1 u0 u1
  have a := abs_le.mp (Tammes.FaceK.arctan_bd s0)
  have b := abs_le.mp (Tammes.FaceK.arctan_bd s1)
  constructor <;> linarith [m.1, m.2, a.1, a.2, b.1, b.2]

end Lines.TriS
#print axioms Lines.TriS.angle_dir
#print axioms Lines.TriS.angle_dir_poly
