import Lines.Total18
import Lines.Star
import Tammes.DegSat
import Tammes.DegSlow
import Lines.Slow4
import L20.T32x32

/-! # 20 lines: the sum of all edge lengths, the lengths around a vertex

`ex c0 Y x u = (c0 - ⟪Y x, Y u⟫) / (1 - c0)`. One tile inequality bounds the sum over all edges, one each the sum over a star (degree at least 6) or over the opposite edges (degree at most 5). -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace Rows.Budget20
open L20 Tammes Tammes.CertK Lines Hull27 Finset
open scoped RealInnerProductSpace
local notation "c0" => (841442768/1000000000 : ℝ)
theorem small : small 33 T32x32.rows = true := by decide +kernel
theorem idx : (idx 33).length = lanes 33 := by decide +kernel
theorem tab : Grid c0 33 T32x32.rows := fun f₀ f₁ f₂ M h₀ h₁ h₂ h₃ h₄ h₅ ht => Tammes.Grid.Cov.grid T32x32.cov (by norm_num) f₀ f₁ f₂ M h₀ h₁ h₂ h₃ h₄ h₅ ht
theorem fast (r : Row) (hr : rowOK (tbOf 33 T32x32.rows) r = true) : TileBound c0 r.1 r.2.1 r.2.2.1 r.2.2.2 := row_sound tab (small_sound small) (tbOf_ok idx (small_sound small)) hr
theorem slow (r : Row) (hr : DegSlow.slowOK 33 T32x32.rows r = true) : TileBound c0 r.1 r.2.1 r.2.2.1 r.2.2.2 := DegSlow.slow_sound tab hr
def coeff : Side := (-5434,128,-1,68)
theorem price : TileBound c0 coeff coeff coeff (-585579934) := Slow4.sound T32x32.cov (by norm_num) (r := (coeff, coeff, coeff, (-585579934 : ℤ))) (by decide +kernel)
/-- Each projective edge has four lifted darts. -/
theorem budget {T : Atlas 40} {τ : Equiv.Perm (Fin 40)} {Y : Fin 40 → V} {R g : Fin 40 → Fin 40 → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) :
    (∑ x, ∑ u ∈ T.nbr x, Rows.ex c0 Y x u)/4 < 13891/1000 := by
  have h := Rows.sum_exq H s (by norm_num) (by norm_num) (-2717) 128 (-1) 68 (-585579934) (by norm_num) (by norm_num) price
  norm_num at h
  linarith only [h, Real.pi_lt_d20]
end Rows.Budget20

namespace Rows.Stars20
open L20 Tammes Tammes.CertK Lines Hull27 Finset Rows.Budget20
open scoped RealInnerProductSpace
local notation "c0" => (841442768/1000000000 : ℝ)
variable {T : Atlas 40} {τ : Equiv.Perm (Fin 40)} {Y : Fin 40 → V} {R g : Fin 40 → Fin 40 → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (u : Fin 40)
theorem face3 : TileBound c0 (449,0,0,0) (449,0,0,0) (0,0,0,-256) (32417238) := slow ((449,0,0,0), (449,0,0,0), (0,0,0,-256), (32417238 : ℤ)) (by decide +kernel)
include H s in
theorem deg3 (h : (T.nbr u).card = 3) : (5223464 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (449) 0 256 (32417238) face3
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
theorem face4 : TileBound c0 (673,0,0,0) (673,0,0,0) (0,0,0,-384) (48574204) := slow ((673,0,0,0), (673,0,0,0), (0,0,0,-384), (48574204 : ℤ)) (by decide +kernel)
include H s in
theorem deg4 (h : (T.nbr u).card = 4) : (3291274 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (673) 0 384 (48574204) face4
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
theorem face5 : TileBound c0 (335,0,0,0) (335,0,0,0) (0,0,0,-192) (24163076) := slow ((335,0,0,0), (335,0,0,0), (0,0,0,-192), (24163076 : ℤ)) (by decide +kernel)
include H s in
theorem deg5 (h : (T.nbr u).card = 5) : (1361305 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (335) 0 192 (24163076) face5
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
theorem face6 : TileBound c0 (-893,0,0,-256) (-893,0,0,-256) (0,0,0,0) (-64148762) := fast ((-893,0,0,-256), (-893,0,0,-256), (0,0,0,0), (-64148762 : ℤ)) (by decide +kernel)
include H s in
theorem deg6 (h : (T.nbr u).card = 6) : (511933 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-893) 256 0 (-64148762) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg7 (h : (T.nbr u).card = 7) : (2423715 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-893) 256 0 (-64148762) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg8 (h : (T.nbr u).card = 8) : (4335497 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-893) 256 0 (-64148762) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg9 (h : (T.nbr u).card = 9) : (6247280 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-893) 256 0 (-64148762) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg10 (h : (T.nbr u).card = 10) : (8159062 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-893) 256 0 (-64148762) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
theorem face11 : TileBound c0 (-335,0,0,-96) (-335,0,0,-96) (0,0,0,0) (-24060811) := fast ((-335,0,0,-96), (-335,0,0,-96), (0,0,0,0), (-24060811 : ℤ)) (by decide +kernel)
include H s in
theorem deg11 (h : (T.nbr u).card = 11) : (10071146 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-335) 96 0 (-24060811) face11
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
end Rows.Stars20
#print axioms Rows.Budget20.budget
#print axioms Rows.Stars20.deg9
