import Lines.Total18
import Lines.Star
import Tammes.DegSat
import Tammes.DegSlow
import Lines.Slow4
import L22.T32x32

/-! # 22 lines: the sum of all edge lengths, the lengths around a vertex

`ex c0 Y x u = (c0 - ⟪Y x, Y u⟫) / (1 - c0)`. One tile inequality bounds the sum over all edges, one each the sum over a star (degree at least 6) or over the opposite edges (degree at most 5). -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace Rows.Budget22
open L22 Tammes Tammes.CertK Lines Hull27 Finset
open scoped RealInnerProductSpace
local notation "c0" => (848923830/1000000000 : ℝ)
theorem small : small 33 T32x32.rows = true := by decide +kernel
theorem idx : (idx 33).length = lanes 33 := by decide +kernel
theorem tab : Grid c0 33 T32x32.rows := fun f₀ f₁ f₂ M h₀ h₁ h₂ h₃ h₄ h₅ ht => Tammes.Grid.Cov.grid T32x32.cov (by norm_num) f₀ f₁ f₂ M h₀ h₁ h₂ h₃ h₄ h₅ ht
theorem fast (r : Row) (hr : rowOK (tbOf 33 T32x32.rows) r = true) : TileBound c0 r.1 r.2.1 r.2.2.1 r.2.2.2 := row_sound tab (small_sound small) (tbOf_ok idx (small_sound small)) hr
theorem slow (r : Row) (hr : DegSlow.slowOK 33 T32x32.rows r = true) : TileBound c0 r.1 r.2.1 r.2.2.1 r.2.2.2 := DegSlow.slow_sound tab hr
def coeff : Side := (-9600,214,-2,113)
theorem price : TileBound c0 coeff coeff coeff (-1032184955) := Slow4.sound T32x32.cov (by norm_num) (r := (coeff, coeff, coeff, (-1032184955 : ℤ))) (by decide +kernel)
/-- Each projective edge has four lifted darts. -/
theorem budget {T : Atlas 44} {τ : Equiv.Perm (Fin 44)} {Y : Fin 44 → V} {R g : Fin 44 → Fin 44 → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) :
    (∑ x, ∑ u ∈ T.nbr x, Rows.ex c0 Y x u)/4 < 8889/1000 := by
  have h := Rows.sum_exq H s (by norm_num) (by norm_num) (-4800) 214 (-2) 113 (-1032184955) (by norm_num) (by norm_num) price
  norm_num at h
  linarith only [h, Real.pi_lt_d20]
end Rows.Budget22

namespace Rows.Stars22
open L22 Tammes Tammes.CertK Lines Hull27 Finset Rows.Budget22
open scoped RealInnerProductSpace
local notation "c0" => (848923830/1000000000 : ℝ)
variable {T : Atlas 44} {τ : Equiv.Perm (Fin 44)} {Y : Fin 44 → V} {R g : Fin 44 → Fin 44 → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (u : Fin 44)
theorem face3 : TileBound c0 (677,0,0,0) (677,0,0,0) (0,0,0,-384) (48797520) := slow ((677,0,0,0), (677,0,0,0), (0,0,0,-384), (48797520 : ℤ)) (by decide +kernel)
include H s in
theorem deg3 (h : (T.nbr u).card = 3) : (5260268 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (677) 0 384 (48797520) face3
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
theorem face4 : TileBound c0 (451,0,0,0) (451,0,0,0) (0,0,0,-256) (32488834) := slow ((451,0,0,0), (451,0,0,0), (0,0,0,-256), (32488834 : ℤ)) (by decide +kernel)
include H s in
theorem deg4 (h : (T.nbr u).card = 4) : (3323263 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (451) 0 256 (32488834) face4
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
theorem face5 : TileBound c0 (897,0,0,0) (897,0,0,0) (0,0,0,-512) (64565078) := slow ((897,0,0,0), (897,0,0,0), (0,0,0,-512), (64565078 : ℤ)) (by decide +kernel)
include H s in
theorem deg5 (h : (T.nbr u).card = 5) : (1386899 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (897) 0 512 (64565078) face5
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
theorem face6 : TileBound c0 (-897,0,0,-256) (-897,0,0,-256) (0,0,0,0) (-64290816) := fast ((-897,0,0,-256), (-897,0,0,-256), (0,0,0,0), (-64290816 : ℤ)) (by decide +kernel)
include H s in
theorem deg6 (h : (T.nbr u).card = 6) : (488247 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-897) 256 0 (-64290816) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg7 (h : (T.nbr u).card = 7) : (2404263 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-897) 256 0 (-64290816) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg8 (h : (T.nbr u).card = 8) : (4320278 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-897) 256 0 (-64290816) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
theorem face9 : TileBound c0 (-673,0,0,-192) (-673,0,0,-192) (0,0,0,0) (-48229748) := fast ((-673,0,0,-192), (-673,0,0,-192), (0,0,0,0), (-48229748 : ℤ)) (by decide +kernel)
include H s in
theorem deg9 (h : (T.nbr u).card = 9) : (6236365 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-673) 192 0 (-48229748) face9
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg10 (h : (T.nbr u).card = 10) : (8152843 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-673) 192 0 (-48229748) face9
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg11 (h : (T.nbr u).card = 11) : (10069321 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-673) 192 0 (-48229748) face9
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
end Rows.Stars22
#print axioms Rows.Budget22.budget
#print axioms Rows.Stars22.deg9
