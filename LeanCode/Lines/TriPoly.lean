import Lines.TriRow

/-! # The second derivative of a weighted angle sum as a polynomial

`T2_poly`: `T2 = S ^ 3 / (1 - x ^ 2) ^ 2 * Qw` with a polynomial `Qw`. Its own second derivatives are bounded by constants on `[1/2, 7/8] ^ 3`, so the interpolation inequality once more gives
`Qw_le`: `Qw` is at most its largest value at the corners plus `1/2 * sum of h_j ^ 2 * K_j`. `T2_le_poly`: the bound `M` that a program needs. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Set

/-- the angle opposite to the changing side -/
def Qa (x y z : ℝ) : ℝ := -((x - y * z) * (1 - x ^ 2) ^ 2)
/-- the angle opposite to the side with the product `z`; the third angle is `Qb x z y` -/
def Qb (x y z : ℝ) : ℝ := (1 - x ^ 2) * (x - y * z) * (y - x * z) + D x y z * (2 * x * (y - x * z) - z * (1 - x ^ 2))
def Qw (wa wb wc x y z : ℝ) : ℝ := wa * Qa x y z + wb * Qb x y z + wc * Qb x z y

theorem Px_poly {x y z : ℝ} (hd : 0 < D x y z) (hx : 0 < 1 - x ^ 2) : Px x y z = S x y z ^ 3 / (1 - x ^ 2) ^ 2 * Qb x y z := by
  have q := S_sq hd
  have e : S x y z = S x y z ^ 3 * D x y z := by linear_combination (-S x y z) * q
  have h : (2 * x * al x y z - z) / (1 - x ^ 2) * S x y z = (2 * x * al x y z - z) / (1 - x ^ 2) * (S x y z ^ 3 * D x y z) := by rw [← e]
  unfold Px Sx Qb
  rw [h]
  unfold al
  have := hx.ne'
  generalize S x y z ^ 3 = s
  generalize D x y z = d
  field_simp
  ring

theorem T2_poly (wa wb wc : ℝ) {x y z : ℝ} (g : Good x y z) : T2 wa wb wc x y z = S x y z ^ 3 / (1 - x ^ 2) ^ 2 * Qw wa wb wc x y z := by
  have h2 := Px_poly (x := x) (y := z) (z := y) (by rw [D_swap]; exact g.d) g.x
  rw [S_swap] at h2
  have h1 : opp2 x y z = S x y z ^ 3 / (1 - x ^ 2) ^ 2 * Qa x y z := by
    unfold opp2 Sx Qa
    have := g.x.ne'
    field_simp
  unfold T2 Qw
  rw [h1, h2, Px_poly g.d g.x]; ring

/-! ## polynomials of one variable -/

theorem poly_dips {c0 c1 c2 c3 c4 c5 a b h K : ℝ} (K0 : 0 ≤ K) (hh : b - a ≤ 2 * h) (hK : ∀ t ∈ Icc a b, 2 * c2 + 6 * c3 * t + 12 * c4 * t ^ 2 + 20 * c5 * t ^ 3 ≤ K) :
    Dips (fun t => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5) a b (h ^ 2 * K / 2) :=
  Dips.of_deriv2 (f' := fun t => c1 + 2 * c2 * t + 3 * c3 * t ^ 2 + 4 * c4 * t ^ 3 + 5 * c5 * t ^ 4) (f'' := fun t => 2 * c2 + 6 * c3 * t + 12 * c4 * t ^ 2 + 20 * c5 * t ^ 3)
    (fun t _ => (((((((hasDerivAt_id' t).const_mul c1).const_add c0).fun_add ((hasDerivAt_pow 2 t).const_mul c2)).fun_add ((hasDerivAt_pow 3 t).const_mul c3)).fun_add
      ((hasDerivAt_pow 4 t).const_mul c4)).fun_add ((hasDerivAt_pow 5 t).const_mul c5)).congr_deriv (by push_cast; ring))
    (fun t _ => ((((((hasDerivAt_id' t).const_mul (2 * c2)).const_add c1).fun_add ((hasDerivAt_pow 2 t).const_mul (3 * c3))).fun_add ((hasDerivAt_pow 3 t).const_mul (4 * c4))).fun_add
      ((hasDerivAt_pow 4 t).const_mul (5 * c5))).congr_deriv (by push_cast; ring)) hK K0 hh

/-! ## the second derivatives of the polynomials -/

def Qaxx (x y z : ℝ) : ℝ := 12 * x - 20 * x ^ 3 + 12 * x ^ 2 * y * z - 4 * y * z
def Qbxx (x y z : ℝ) : ℝ := -2 * z + 12 * y ^ 2 * z + 2 * z ^ 3 - 18 * x * y * (1 + z ^ 2) + 24 * z * x ^ 2
def Qbyy (x y z : ℝ) : ℝ := -12 * x * (y - x * z)
def Qbzz (x y z : ℝ) : ℝ := 6 * (1 + x ^ 2) * (z - x * y)

theorem dips_Qx {wa wb wc y z a b h K : ℝ} (K0 : 0 ≤ K) (hh : b - a ≤ 2 * h) (hK : ∀ t ∈ Icc a b, -(wa * Qaxx t y z + wb * Qbxx t y z + wc * Qbxx t z y) ≤ K) :
    Dips (fun x => -Qw wa wb wc x y z) a b (h ^ 2 * K / 2) := by
  have e : (fun x => -Qw wa wb wc x y z) = fun t => -(wa * (y * z) + wb * (-(y ^ 2 * z) - z * (1 - y ^ 2 - z ^ 2)) + wc * (-(z ^ 2 * y) - y * (1 - y ^ 2 - z ^ 2)))
      + -(wa * -1 + wb * (y - y * z ^ 2 + 2 * y * (1 - y ^ 2 - z ^ 2)) + wc * (z - z * y ^ 2 + 2 * z * (1 - y ^ 2 - z ^ 2))) * t
      + -(wa * (-2 * (y * z)) + wb * (5 * y ^ 2 * z - z * (1 - y ^ 2 - z ^ 2)) + wc * (5 * z ^ 2 * y - y * (1 - y ^ 2 - z ^ 2))) * t ^ 2
      + -(wa * 2 + wb * (-3 * y * (1 + z ^ 2)) + wc * (-3 * z * (1 + y ^ 2))) * t ^ 3 + -(wa * (y * z) + wb * (2 * z) + wc * (2 * y)) * t ^ 4 + -(wa * -1) * t ^ 5 := by
    funext t; unfold Qw Qa Qb D; ring
  rw [e]
  refine poly_dips K0 hh fun t ht => le_trans (le_of_eq ?_) (hK t ht)
  unfold Qaxx Qbxx; ring

theorem dips_Qy {wa wb wc x z a b h K : ℝ} (K0 : 0 ≤ K) (hh : b - a ≤ 2 * h) (hK : ∀ t ∈ Icc a b, -(wb * Qbyy x t z + wc * Qbzz x z t) ≤ K) :
    Dips (fun y => -Qw wa wb wc x y z) a b (h ^ 2 * K / 2) := by
  have e : (fun y => -Qw wa wb wc x y z) = fun t => -(wa * (-(x * (1 - x ^ 2) ^ 2)) + wb * (-((1 - x ^ 2) * x ^ 2 * z) - (1 - x ^ 2 - z ^ 2) * z * (1 + x ^ 2))
        + wc * ((1 - x ^ 2) * x * z + 2 * x * z * (1 - x ^ 2 - z ^ 2)))
      + -(wa * (z * (1 - x ^ 2) ^ 2) + wb * ((1 - x ^ 2) * (x + x * z ^ 2) + 2 * x * (1 - x ^ 2 - z ^ 2) - 2 * x * z ^ 2 * (1 + x ^ 2))
        + wc * (-((1 - x ^ 2) * (x ^ 2 + z ^ 2)) + 4 * x ^ 2 * z ^ 2 - (1 + x ^ 2) * (1 - x ^ 2 - z ^ 2))) * t
      + -(wb * (6 * x ^ 2 * z) + wc * (-3 * x * z * (1 + x ^ 2))) * t ^ 2 + -(wb * (-2 * x) + wc * (1 + x ^ 2)) * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 := by
    funext t; unfold Qw Qa Qb D; ring
  rw [e]
  refine poly_dips K0 hh fun t ht => le_trans (le_of_eq ?_) (hK t ht)
  unfold Qbyy Qbzz; ring

theorem Qw_swap (wa wb wc x y z : ℝ) : Qw wa wb wc x y z = Qw wa wc wb x z y := by unfold Qw Qa; ring

theorem dips_Qz {wa wb wc x y a b h K : ℝ} (K0 : 0 ≤ K) (hh : b - a ≤ 2 * h) (hK : ∀ t ∈ Icc a b, -(wb * Qbzz x y t + wc * Qbyy x t y) ≤ K) :
    Dips (fun z => -Qw wa wb wc x y z) a b (h ^ 2 * K / 2) := by
  have e : (fun z => -Qw wa wb wc x y z) = fun z => -Qw wa wc wb x z y := by funext t; rw [Qw_swap]
  rw [e]
  exact dips_Qy K0 hh fun t ht => by have := hK t ht; linarith

/-! ## the constants on `[1/2, 7/8]` -/

/-- the range for which the constants hold -/
def Rng (t : ℝ) : Prop := 1 / 2 ≤ t ∧ t ≤ 7 / 8

theorem Qaxx_abs {x y z : ℝ} (hx : Rng x) (hy : Rng y) (hz : Rng z) : |Qaxx x y z| ≤ 33 / 10 := by
  have x0 : 0 ≤ x - 1 / 2 := by linarith [hx.1]
  have x1 : 0 ≤ 7 / 8 - x := by linarith [hx.2]
  have s0 : 0 ≤ y * z - 1 / 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hz.1), hy.1, hz.1]
  have s1 : 0 ≤ 49 / 64 - y * z := by nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hz.1), hy.2, hz.2, hz.1, hy.1]
  have e : Qaxx x y z = 12 * x - 20 * x ^ 3 + (12 * x ^ 2 - 4) * (y * z) := by unfold Qaxx; ring
  rw [e]
  generalize y * z = s at *
  have l1 : 12 * x - 20 * x ^ 3 + (12 * x ^ 2 - 4) * (1 / 4) ≤ 33 / 10 := by nlinarith [mul_nonneg (sq_nonneg (x - 1 / 2)) (by linarith : (0:ℝ) ≤ 20 * x + 17)]
  have l2 : 12 * x - 20 * x ^ 3 + (12 * x ^ 2 - 4) * (49 / 64) ≤ 33 / 10 := by
    nlinarith [mul_nonneg (sq_nonneg (x - 5 / 8)) (by linarith : (0:ℝ) ≤ 20 * x + 15), mul_nonneg x0 x1]
  have m1 : -(33 / 10) ≤ 12 * x - 20 * x ^ 3 + (12 * x ^ 2 - 4) * (1 / 4) := by nlinarith [mul_nonneg x0 x1, mul_nonneg (mul_nonneg x0 x1) x0]
  have m2 : -(33 / 10) ≤ 12 * x - 20 * x ^ 3 + (12 * x ^ 2 - 4) * (49 / 64) := by nlinarith [mul_nonneg x0 x1, mul_nonneg (mul_nonneg x0 x1) x0]
  rw [abs_le]
  constructor
  · rcases le_total 0 (12 * x ^ 2 - 4) with p | p
    · nlinarith [mul_nonneg p s0]
    · nlinarith [mul_nonneg (neg_nonneg.mpr p) s1]
  · rcases le_total 0 (12 * x ^ 2 - 4) with p | p
    · nlinarith [mul_nonneg p s1]
    · nlinarith [mul_nonneg (neg_nonneg.mpr p) s0]

theorem Qbxx_abs {x y z : ℝ} (hx : Rng x) (hy : Rng y) (hz : Rng z) : |Qbxx x y z| ≤ 9 / 2 := by
  have x0 : 0 ≤ x - 1 / 2 := by linarith [hx.1]
  have x1 : 0 ≤ 7 / 8 - x := by linarith [hx.2]
  have y0 : 0 ≤ y - 1 / 2 := by linarith [hy.1]
  have y1 : 0 ≤ 7 / 8 - y := by linarith [hy.2]
  have z0 : 0 ≤ z - 1 / 2 := by linarith [hz.1]
  have z1 : 0 ≤ 7 / 8 - z := by linarith [hz.2]
  unfold Qbxx
  rw [abs_le]
  constructor <;> linarith [mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 0) (pow_nonneg x1 2)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 2))) (mul_nonneg (pow_nonneg z0 0) (pow_nonneg z1 3)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 0) (pow_nonneg x1 2)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 2))) (mul_nonneg (pow_nonneg z0 1) (pow_nonneg z1 2)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 0) (pow_nonneg x1 2)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 2))) (mul_nonneg (pow_nonneg z0 2) (pow_nonneg z1 1)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 0) (pow_nonneg x1 2)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 2))) (mul_nonneg (pow_nonneg z0 3) (pow_nonneg z1 0)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 0) (pow_nonneg x1 2)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 0) (pow_nonneg z1 3)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 0) (pow_nonneg x1 2)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 1) (pow_nonneg z1 2)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 0) (pow_nonneg x1 2)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 2) (pow_nonneg z1 1)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 0) (pow_nonneg x1 2)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 3) (pow_nonneg z1 0)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 0) (pow_nonneg x1 2)) (mul_nonneg (pow_nonneg y0 2) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 0) (pow_nonneg z1 3)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 0) (pow_nonneg x1 2)) (mul_nonneg (pow_nonneg y0 2) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 1) (pow_nonneg z1 2)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 0) (pow_nonneg x1 2)) (mul_nonneg (pow_nonneg y0 2) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 2) (pow_nonneg z1 1)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 0) (pow_nonneg x1 2)) (mul_nonneg (pow_nonneg y0 2) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 3) (pow_nonneg z1 0)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 1) (pow_nonneg x1 1)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 2))) (mul_nonneg (pow_nonneg z0 0) (pow_nonneg z1 3)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 1) (pow_nonneg x1 1)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 2))) (mul_nonneg (pow_nonneg z0 1) (pow_nonneg z1 2)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 1) (pow_nonneg x1 1)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 2))) (mul_nonneg (pow_nonneg z0 2) (pow_nonneg z1 1)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 1) (pow_nonneg x1 1)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 2))) (mul_nonneg (pow_nonneg z0 3) (pow_nonneg z1 0)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 1) (pow_nonneg x1 1)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 0) (pow_nonneg z1 3)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 1) (pow_nonneg x1 1)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 1) (pow_nonneg z1 2)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 1) (pow_nonneg x1 1)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 2) (pow_nonneg z1 1)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 1) (pow_nonneg x1 1)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 3) (pow_nonneg z1 0)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 1) (pow_nonneg x1 1)) (mul_nonneg (pow_nonneg y0 2) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 0) (pow_nonneg z1 3)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 1) (pow_nonneg x1 1)) (mul_nonneg (pow_nonneg y0 2) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 1) (pow_nonneg z1 2)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 1) (pow_nonneg x1 1)) (mul_nonneg (pow_nonneg y0 2) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 2) (pow_nonneg z1 1)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 1) (pow_nonneg x1 1)) (mul_nonneg (pow_nonneg y0 2) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 3) (pow_nonneg z1 0)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 2) (pow_nonneg x1 0)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 2))) (mul_nonneg (pow_nonneg z0 0) (pow_nonneg z1 3)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 2) (pow_nonneg x1 0)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 2))) (mul_nonneg (pow_nonneg z0 1) (pow_nonneg z1 2)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 2) (pow_nonneg x1 0)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 2))) (mul_nonneg (pow_nonneg z0 2) (pow_nonneg z1 1)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 2) (pow_nonneg x1 0)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 2))) (mul_nonneg (pow_nonneg z0 3) (pow_nonneg z1 0)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 2) (pow_nonneg x1 0)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 0) (pow_nonneg z1 3)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 2) (pow_nonneg x1 0)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 1) (pow_nonneg z1 2)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 2) (pow_nonneg x1 0)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 2) (pow_nonneg z1 1)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 2) (pow_nonneg x1 0)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 3) (pow_nonneg z1 0)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 2) (pow_nonneg x1 0)) (mul_nonneg (pow_nonneg y0 2) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 0) (pow_nonneg z1 3)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 2) (pow_nonneg x1 0)) (mul_nonneg (pow_nonneg y0 2) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 1) (pow_nonneg z1 2)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 2) (pow_nonneg x1 0)) (mul_nonneg (pow_nonneg y0 2) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 2) (pow_nonneg z1 1)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 2) (pow_nonneg x1 0)) (mul_nonneg (pow_nonneg y0 2) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 3) (pow_nonneg z1 0))]

theorem Qbyy_abs {x y z : ℝ} (hx : Rng x) (hy : Rng y) (hz : Rng z) : |Qbyy x y z| ≤ 23 / 5 := by
  have x0 : 0 ≤ x - 1 / 2 := by linarith [hx.1]
  have x1 : 0 ≤ 7 / 8 - x := by linarith [hx.2]
  have y0 : 0 ≤ y - 1 / 2 := by linarith [hy.1]
  have y1 : 0 ≤ 7 / 8 - y := by linarith [hy.2]
  have z0 : 0 ≤ z - 1 / 2 := by linarith [hz.1]
  have z1 : 0 ≤ 7 / 8 - z := by linarith [hz.2]
  unfold Qbyy
  rw [abs_le]
  constructor <;> linarith [mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 0) (pow_nonneg x1 2)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 0) (pow_nonneg z1 1)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 0) (pow_nonneg x1 2)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 1) (pow_nonneg z1 0)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 0) (pow_nonneg x1 2)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 0) (pow_nonneg z1 1)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 0) (pow_nonneg x1 2)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 1) (pow_nonneg z1 0)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 1) (pow_nonneg x1 1)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 0) (pow_nonneg z1 1)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 1) (pow_nonneg x1 1)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 1) (pow_nonneg z1 0)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 1) (pow_nonneg x1 1)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 0) (pow_nonneg z1 1)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 1) (pow_nonneg x1 1)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 1) (pow_nonneg z1 0)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 2) (pow_nonneg x1 0)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 0) (pow_nonneg z1 1)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 2) (pow_nonneg x1 0)) (mul_nonneg (pow_nonneg y0 0) (pow_nonneg y1 1))) (mul_nonneg (pow_nonneg z0 1) (pow_nonneg z1 0)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 2) (pow_nonneg x1 0)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 0) (pow_nonneg z1 1)),
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg x0 2) (pow_nonneg x1 0)) (mul_nonneg (pow_nonneg y0 1) (pow_nonneg y1 0))) (mul_nonneg (pow_nonneg z0 1) (pow_nonneg z1 0))]

theorem Qbzz_abs {x y z : ℝ} (hx : Rng x) (hy : Rng y) (hz : Rng z) : |Qbzz x y z| ≤ 47 / 10 := by
  have x0 : 0 ≤ x - 1 / 2 := by linarith [hx.1]
  have x1 : 0 ≤ 7 / 8 - x := by linarith [hx.2]
  have a : z - x * y ≤ 7 / 8 - x / 2 := by nlinarith [mul_nonneg x0 (sub_nonneg.mpr hy.1), hz.2, hy.1, hx.1]
  have b : 1 / 2 - 7 / 8 * x ≤ z - x * y := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x) (sub_nonneg.mpr hy.2), hz.1]
  have p : 0 < 1 + x ^ 2 := by positivity
  unfold Qbzz
  rw [abs_le]
  constructor
  · have := mul_le_mul_of_nonneg_left b p.le
    nlinarith [mul_nonneg x0 x1, mul_nonneg (mul_nonneg x0 x1) x0]
  · have := mul_le_mul_of_nonneg_left a p.le
    nlinarith [mul_nonneg (sq_nonneg (x - 5 / 8)) x0, mul_nonneg (sq_nonneg (x - 5 / 8)) x1, sq_nonneg (x - 5 / 8), mul_nonneg x0 x1]

theorem neg_abs3 {wa wb wc a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) : -(wa * a + wb * b + wc * c) ≤ |wa| * A + |wb| * B + |wc| * C := by
  have h (w a A : ℝ) (ha : |a| ≤ A) : -(w * a) ≤ |w| * A := (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  linarith [h wa a A ha, h wb b B hb, h wc c C hc]

/-! ## the bounds on a box -/

/-- **the polynomial on a box** -/
theorem Qw_le {wa wb wc a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ B : ℝ} (r1 : 1 / 2 ≤ a₁ ∧ b₁ ≤ 7 / 8) (r2 : 1 / 2 ≤ a₂ ∧ b₂ ≤ 7 / 8) (r3 : 1 / 2 ≤ a₃ ∧ b₃ ≤ 7 / 8)
    (hh1 : b₁ - a₁ ≤ 2 * h₁) (hh2 : b₂ - a₂ ≤ 2 * h₂) (hh3 : b₃ - a₃ ≤ 2 * h₃)
    (c : ∀ x, x = a₁ ∨ x = b₁ → ∀ y, y = a₂ ∨ y = b₂ → ∀ z, z = a₃ ∨ z = b₃ → Qw wa wb wc x y z ≤ B)
    {x y z : ℝ} (hx : x ∈ Icc a₁ b₁) (hy : y ∈ Icc a₂ b₂) (hz : z ∈ Icc a₃ b₃) :
    Qw wa wb wc x y z ≤ B + (h₁ ^ 2 * (|wa| * (33 / 10) + |wb| * (9 / 2) + |wc| * (9 / 2)) + h₂ ^ 2 * (|wb| * (23 / 5) + |wc| * (47 / 10)) + h₃ ^ 2 * (|wb| * (47 / 10) + |wc| * (23 / 5))) / 2 := by
  have e1 := hx.1.trans hx.2
  have e2 := hy.1.trans hy.2
  have m1 : ∀ x ∈ Icc a₁ b₁, Rng x := fun x h => ⟨r1.1.trans h.1, h.2.trans r1.2⟩
  have m2 : ∀ x ∈ Icc a₂ b₂, Rng x := fun x h => ⟨r2.1.trans h.1, h.2.trans r2.2⟩
  have m3 : ∀ x ∈ Icc a₃ b₃, Rng x := fun x h => ⟨r3.1.trans h.1, h.2.trans r3.2⟩
  have en1 : ∀ x, x = a₁ ∨ x = b₁ → x ∈ Icc a₁ b₁ := fun x h => by rcases h with rfl | rfl <;> simp [e1]
  have en2 : ∀ x, x = a₂ ∨ x = b₂ → x ∈ Icc a₂ b₂ := fun x h => by rcases h with rfl | rfl <;> simp [e2]
  have := box_min (g := fun x y z => -Qw wa wb wc x y z) (m := -B)
    (fun y hy z hz => dips_Qx (K := |wa| * (33 / 10) + |wb| * (9 / 2) + |wc| * (9 / 2)) (by positivity) hh1
      fun t ht => neg_abs3 (Qaxx_abs (m1 t ht) (m2 y hy) (m3 z hz)) (Qbxx_abs (m1 t ht) (m2 y hy) (m3 z hz)) (Qbxx_abs (m1 t ht) (m3 z hz) (m2 y hy)))
    (fun x ex z hz => dips_Qy (K := |wb| * (23 / 5) + |wc| * (47 / 10)) (by positivity) hh2
      fun t ht => by
        have := neg_abs3 (wa := 0) (abs_zero.le : |(0:ℝ)| ≤ 0) (Qbyy_abs (m1 x (en1 x ex)) (m2 t ht) (m3 z hz)) (Qbzz_abs (m1 x (en1 x ex)) (m3 z hz) (m2 t ht)) (wb := wb) (wc := wc)
        simpa using this)
    (fun x ex y ey => dips_Qz (K := |wb| * (47 / 10) + |wc| * (23 / 5)) (by positivity) hh3
      fun t ht => by
        have := neg_abs3 (wa := 0) (abs_zero.le : |(0:ℝ)| ≤ 0) (Qbzz_abs (m1 x (en1 x ex)) (m2 y (en2 y ey)) (m3 t ht)) (Qbyy_abs (m1 x (en1 x ex)) (m3 t ht) (m2 y (en2 y ey))) (wb := wb) (wc := wc)
        simpa using this)
    (fun x ex y ey z ez => neg_le_neg (c x ex y ey z ez)) hx hy hz
  linarith

/-- **the bound `M` of the second derivative**: `s3` bounds `S ^ 3`, `m0` is below `1 - x ^ 2`, `B'` is at least `0` and at least the bound of `Qw_le` -/
theorem T2_le_poly {wa wb wc x y z s3 m0 B' M : ℝ} (g : Good x y z) (hs : S x y z ^ 3 ≤ s3) (m0p : 0 < m0) (hm : m0 ≤ 1 - x ^ 2) (B0 : 0 ≤ B')
    (hB : Qw wa wb wc x y z ≤ B') (hM : s3 * B' ≤ M * m0 ^ 2) : T2 wa wb wc x y z ≤ M := by
  rw [T2_poly wa wb wc g]
  have s0 : 0 < S x y z ^ 3 := pow_pos (S_pos g.d) 3
  have m2 : m0 ^ 2 ≤ (1 - x ^ 2) ^ 2 := pow_le_pow_left₀ m0p.le hm 2
  have p2 : 0 < m0 ^ 2 := by positivity
  have p3 : 0 < (1 - x ^ 2) ^ 2 := p2.trans_le m2
  have h1 : S x y z ^ 3 * Qw wa wb wc x y z ≤ s3 * B' := (mul_le_mul_of_nonneg_left hB s0.le).trans (mul_le_mul_of_nonneg_right hs B0)
  have M0 : 0 ≤ M := by
    have : 0 ≤ M * m0 ^ 2 := le_trans (mul_nonneg (s0.le.trans hs) B0) hM
    exact nonneg_of_mul_nonneg_left this p2
  rw [div_mul_eq_mul_div, div_le_iff₀ p3]
  exact h1.trans (hM.trans (mul_le_mul_of_nonneg_left m2 M0))

end Lines.TriS
#print axioms Lines.TriS.Qw_le
#print axioms Lines.TriS.T2_le_poly
