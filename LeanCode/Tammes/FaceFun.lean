import Tammes.Lib

/-! # Second derivatives of the functions of one side

`P = cot γ`, `Q = cot θ` along a line `γ' = a`, `θ' = b`, and `κ = √(1 - S (1 + Q²))` (the cosine of the circumradius, `S = sin² (d₀/2)`).
`om = arctan (P/κ)`, `x = (1 + Q²)/(1 + P²) - 1`. The formulas for the first two derivatives of `om`, `x`, `x om`, `x² om` are rational in `P, Q, κ`. -/

noncomputable section
namespace Tammes.Face
open Real

/-- Interpolation with an upper bound for the second derivative. -/
theorem interp {f f1 f2 : ℝ → ℝ} {a b C t : ℝ} (hab : a < b)
    (h1 : ∀ s ∈ Set.Icc a b, HasDerivAt f (f1 s) s) (h2 : ∀ s ∈ Set.Icc a b, HasDerivAt f1 (f2 s) s)
    (hC : ∀ s ∈ Set.Icc a b, f2 s ≤ C) (ht : t ∈ Set.Icc a b) :
    (b - t) / (b - a) * f a + (t - a) / (b - a) * f b - C * ((t - a) * (b - t) / 2) ≤ f t := by
  have sub : ∀ s ∈ interior (Set.Icc a b), s ∈ Set.Icc a b := fun s hs => interior_subset hs
  have conc : ConcaveOn ℝ (Set.Icc a b) (fun s => f s - C * (s ^ 2 / 2)) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun s => f1 s - C * s)
      (f'' := fun s => f2 s - C) (convex_Icc a b) ?_ ?_ ?_ ?_
    · intro s hs
      exact ((h1 s hs).continuousAt.sub (by fun_prop)).continuousWithinAt
    · intro s hs
      have e : HasDerivAt (fun s : ℝ => C * (s ^ 2 / 2)) (C * s) s := by
        exact (((hasDerivAt_pow 2 s).div_const 2).const_mul C).congr_deriv (by norm_num)
      exact ((h1 s (sub s hs)).sub e).hasDerivWithinAt
    · intro s hs
      have e : HasDerivAt (fun s : ℝ => C * s) C s := by simpa using (hasDerivAt_id s).const_mul C
      exact ((h2 s (sub s hs)).sub e).hasDerivWithinAt
    · intro s hs
      exact sub_nonpos.mpr (hC s (sub s hs))
  have hd : 0 < b - a := sub_pos.mpr hab
  have w := conc.2 (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
    (div_nonneg (sub_nonneg.mpr ht.2) hd.le) (div_nonneg (sub_nonneg.mpr ht.1) hd.le)
    (by field_simp; ring)
  simp only [smul_eq_mul] at w
  have e : (b - t) / (b - a) * a + (t - a) / (b - a) * b = t := by field_simp; ring
  rw [e] at w
  have q : (b - t) / (b - a) * (C * (a ^ 2 / 2)) + (t - a) / (b - a) * (C * (b ^ 2 / 2)) - C * (t ^ 2 / 2)
      = C * ((t - a) * (b - t) / 2) := by field_simp; ring
  linarith

/-- The upper form on a cell `[k u, (k+1) u]`, `t = (k + l) u`; `e` is a bound for the error. -/
theorem cell_upper {f f1 f2 : ℝ → ℝ} {k u l e : ℝ} (hu : 0 < u) (h0 : 0 ≤ l) (h1 : l ≤ 1) (he : 0 ≤ e)
    (d1 : ∀ s ∈ Set.Icc (k * u) ((k + 1) * u), HasDerivAt f (f1 s) s) (d2 : ∀ s ∈ Set.Icc (k * u) ((k + 1) * u), HasDerivAt f1 (f2 s) s)
    (hC : ∀ s ∈ Set.Icc (k * u) ((k + 1) * u), -f2 s * u ^ 2 ≤ 8 * e) :
    f ((k + l) * u) ≤ (1 - l) * f (k * u) + l * f ((k + 1) * u) + e := by
  have u2 : 0 < u ^ 2 := by positivity
  have := interp (f := fun s => -f s) (f1 := fun s => -f1 s) (f2 := fun s => -f2 s) (a := k * u) (b := (k + 1) * u) (C := 8 * e / u ^ 2) (t := (k + l) * u)
    (by nlinarith) (fun s hs => (d1 s hs).neg) (fun s hs => (d2 s hs).neg) (fun s hs => by rw [le_div_iff₀ u2]; exact hC s hs) ⟨by nlinarith, by nlinarith⟩
  have a1 : ((k + 1) * u - (k + l) * u) / ((k + 1) * u - k * u) = 1 - l := by field_simp; ring
  have a2 : ((k + l) * u - k * u) / ((k + 1) * u - k * u) = l := by field_simp; ring
  have a3 : 8 * e / u ^ 2 * (((k + l) * u - k * u) * ((k + 1) * u - (k + l) * u) / 2) = 4 * (l * (1 - l)) * e := by field_simp; ring
  rw [a1, a2, a3] at this
  have q : 4 * (l * (1 - l)) ≤ 1 := by nlinarith [sq_nonneg (2 * l - 1)]
  nlinarith

/-! ### The functions -/
section
variable (S a b : ℝ) (P Q : ℝ)

def p2 : ℝ := 1 - S * (1 + Q ^ 2)
def kap : ℝ := √(p2 S Q)
def omF : ℝ := arctan (P / kap S Q)
def xF : ℝ := (1 + Q ^ 2) / (1 + P ^ 2) - 1
/-- first derivatives -/
def om1 : ℝ := -(a * (1 + P ^ 2) * p2 S Q + b * P * Q * (S * (1 + Q ^ 2))) / (kap S Q * (p2 S Q + P ^ 2))
def x1 : ℝ := (1 + xF P Q) * (2 * (a * P - b * Q))
/-- second derivatives -/
def om2 : ℝ := (-(2 * a ^ 2 * P * (1 + P ^ 2) * p2 S Q * (S * (1 + Q ^ 2)))
    - 2 * a * (1 + P ^ 2) * (b * Q * (S * (1 + Q ^ 2))) * (P ^ 2 - p2 S Q)
    + P * ((b ^ 2 * (S * (1 + Q ^ 2)) * (1 + 3 * Q ^ 2) + (b * Q * (S * (1 + Q ^ 2))) ^ 2 / p2 S Q) * (p2 S Q + P ^ 2)
      + 2 * (b * Q * (S * (1 + Q ^ 2))) ^ 2)) / (kap S Q * (p2 S Q + P ^ 2) ^ 2)
def x2 : ℝ := (1 + xF P Q) * (2 * (a ^ 2 * P ^ 2 - a ^ 2 - 4 * (a * P * (b * Q)) + 3 * (b * Q) ^ 2 + b ^ 2))
end

section
variable {S a b : ℝ} {p q : ℝ → ℝ} {t : ℝ}

theorem kap_pos {Q : ℝ} (h : 0 < p2 S Q) : 0 < kap S Q := sqrt_pos.mpr h
theorem kap_sq {Q : ℝ} (h : 0 < p2 S Q) : kap S Q ^ 2 = p2 S Q := sq_sqrt h.le

theorem d_p2 (hq : HasDerivAt q (-(b * (1 + q t ^ 2))) t) :
    HasDerivAt (fun s => p2 S (q s)) (2 * b * q t * (S * (1 + q t ^ 2))) t := by
  refine ((((hq.pow 2).const_add 1).const_mul S).const_sub 1).congr_deriv ?_
  norm_num; ring

theorem d_kap (hq : HasDerivAt q (-(b * (1 + q t ^ 2))) t) (h : 0 < p2 S (q t)) :
    HasDerivAt (fun s => kap S (q s)) (b * q t * (S * (1 + q t ^ 2)) / kap S (q t)) t := by
  refine ((d_p2 (S := S) hq).sqrt h.ne').congr_deriv ?_
  have := (kap_pos h).ne'
  unfold kap at *; field_simp

theorem d_x (hp : HasDerivAt p (-(a * (1 + p t ^ 2))) t) (hq : HasDerivAt q (-(b * (1 + q t ^ 2))) t) :
    HasDerivAt (fun s => xF (p s) (q s)) (x1 a b (p t) (q t)) t := by
  have T : 1 + p t ^ 2 ≠ 0 := by positivity
  refine ((((hq.pow 2).const_add 1).div ((hp.pow 2).const_add 1) T).sub_const 1).congr_deriv ?_
  unfold x1 xF; norm_num; field_simp; ring

theorem d_x1 (hp : HasDerivAt p (-(a * (1 + p t ^ 2))) t) (hq : HasDerivAt q (-(b * (1 + q t ^ 2))) t) :
    HasDerivAt (fun s => x1 a b (p s) (q s)) (x2 a b (p t) (q t)) t := by
  refine (((d_x hp hq).const_add 1).mul (((hp.const_mul a).sub (hq.const_mul b)).const_mul 2)).congr_deriv ?_
  simp only [Pi.sub_apply]; unfold x2 x1; ring

theorem d_om (hp : HasDerivAt p (-(a * (1 + p t ^ 2))) t) (hq : HasDerivAt q (-(b * (1 + q t ^ 2))) t) (h : 0 < p2 S (q t)) :
    HasDerivAt (fun s => omF S (p s) (q s)) (om1 S a b (p t) (q t)) t := by
  have k0 := kap_pos h
  have k2 := kap_sq h
  refine ((hp.div (d_kap hq h) k0.ne').arctan).congr_deriv ?_
  unfold om1
  simp only [Pi.div_apply]
  rw [← k2]
  have g : kap S (q t) ^ 2 + p t ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem d_U (hq : HasDerivAt q (-(b * (1 + q t ^ 2))) t) :
    HasDerivAt (fun s => S * (1 + q s ^ 2)) (-(2 * b * q t * (S * (1 + q t ^ 2)))) t := by
  refine (((hq.pow 2).const_add 1).const_mul S).congr_deriv ?_
  norm_num; ring

theorem d_om1 (hp : HasDerivAt p (-(a * (1 + p t ^ 2))) t) (hq : HasDerivAt q (-(b * (1 + q t ^ 2))) t) (h : 0 < p2 S (q t)) :
    HasDerivAt (fun s => om1 S a b (p s) (q s)) (om2 S a b (p t) (q t)) t := by
  have k0 := kap_pos h
  have k2 := kap_sq h
  have g : kap S (q t) * (p2 S (q t) + p t ^ 2) ≠ 0 := by positivity
  have dT := (hp.pow 2).const_add 1
  have dU := d_U (S := S) hq
  have dp2 := d_p2 (S := S) hq
  refine (((((dT.const_mul a).mul dp2).add (((hp.const_mul b).mul hq).mul dU)).neg).div ((d_kap hq h).mul (dp2.add (hp.pow 2))) g).congr_deriv ?_
  unfold om2
  have e : p2 S (q t) = 1 - S * (1 + q t ^ 2) := rfl
  have g' : kap S (q t) ^ 2 + p t ^ 2 ≠ 0 := by positivity
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.neg_apply]
  have se : S * (1 + q t ^ 2) = 1 - kap S (q t) ^ 2 := by rw [k2, e]; ring
  rw [← k2, se]
  generalize kap S (q t) = K at *
  generalize p t = u at *
  generalize q t = v at *
  norm_num
  field_simp
  ring
end
end Tammes.Face

/-! ### The four functions of a side -/
namespace Tammes.Face
open Real
noncomputable section
variable (S a b : ℝ) (P Q : ℝ)
/-- `om`, `x`, `x om`, `x² om` -/
def fn (j : Fin 4) : ℝ := match j with
  | 0 => omF S P Q | 1 => xF P Q | 2 => xF P Q * omF S P Q | 3 => xF P Q * (xF P Q * omF S P Q)
def fn1 (j : Fin 4) : ℝ := match j with
  | 0 => om1 S a b P Q | 1 => x1 a b P Q | 2 => x1 a b P Q * omF S P Q + xF P Q * om1 S a b P Q
  | 3 => 2 * (xF P Q * x1 a b P Q) * omF S P Q + xF P Q * (xF P Q * om1 S a b P Q)
def fn2 (j : Fin 4) : ℝ := match j with
  | 0 => om2 S a b P Q | 1 => x2 a b P Q | 2 => x2 a b P Q * omF S P Q + 2 * (x1 a b P Q * om1 S a b P Q) + xF P Q * om2 S a b P Q
  | 3 => 2 * (x1 a b P Q * x1 a b P Q + xF P Q * x2 a b P Q) * omF S P Q + 4 * (xF P Q * (x1 a b P Q * om1 S a b P Q)) + xF P Q * (xF P Q * om2 S a b P Q)
variable {S a b} {p q : ℝ → ℝ} {t : ℝ}
theorem d_fn (hp : HasDerivAt p (-(a * (1 + p t ^ 2))) t) (hq : HasDerivAt q (-(b * (1 + q t ^ 2))) t) (h : 0 < p2 S (q t)) (j : Fin 4) :
    HasDerivAt (fun s => fn S (p s) (q s) j) (fn1 S a b (p t) (q t) j) t := by
  have o := d_om hp hq h
  have x := d_x hp hq
  match j with
  | 0 => exact o
  | 1 => exact x
  | 2 => exact x.mul o
  | 3 => refine (x.mul (x.mul o)).congr_deriv ?_; simp only [fn1, Pi.mul_apply]; ring
theorem d_fn1 (hp : HasDerivAt p (-(a * (1 + p t ^ 2))) t) (hq : HasDerivAt q (-(b * (1 + q t ^ 2))) t) (h : 0 < p2 S (q t)) (j : Fin 4) :
    HasDerivAt (fun s => fn1 S a b (p s) (q s) j) (fn2 S a b (p t) (q t) j) t := by
  have o := d_om hp hq h
  have x := d_x hp hq
  have o1 := d_om1 hp hq h
  have x1 := d_x1 hp hq
  match j with
  | 0 => exact o1
  | 1 => exact x1
  | 2 => refine ((x1.mul o).add (x.mul o1)).congr_deriv ?_; simp only [fn2]; ring
  | 3 => refine ((((x.mul x1).const_mul 2).mul o).add (x.mul (x.mul o1))).congr_deriv ?_; simp only [fn2, Pi.mul_apply]; ring
end
end Tammes.Face
