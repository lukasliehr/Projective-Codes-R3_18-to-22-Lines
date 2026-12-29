import Lines.Total18
import Lines.Star
import Tammes.DegCase
import Tammes.DegSlow
import Lines.Slow4
import L18.T32x32

/-! # 18 lines: the sum of all edge lengths, the lengths around a vertex

`ex c0 Y x u = (c0 - ⟪Y x, Y u⟫) / (1 - c0)`. One tile inequality bounds the sum over all edges, one each the sum over a star (degree at least 6) or over the opposite edges (degree at most 5). -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace Rows.Budget18
open L18 Tammes Tammes.CertK Lines Hull27 Finset
open scoped RealInnerProductSpace
local notation "c0" => (825026957/1000000000 : ℝ)
theorem small : small 33 T32x32.rows = true := by decide +kernel
theorem idx : (idx 33).length = lanes 33 := by decide +kernel
theorem tab : Grid c0 33 T32x32.rows := fun f₀ f₁ f₂ M h₀ h₁ h₂ h₃ h₄ h₅ ht => Tammes.Grid.Cov.grid T32x32.cov (by norm_num) f₀ f₁ f₂ M h₀ h₁ h₂ h₃ h₄ h₅ ht
theorem fast (r : Row) (hr : rowOK (tbOf 33 T32x32.rows) r = true) : TileBound c0 r.1 r.2.1 r.2.2.1 r.2.2.2 := row_sound tab (small_sound small) (tbOf_ok idx (small_sound small)) hr
theorem slow (r : Row) (hr : DegSlow.slowOK 33 T32x32.rows r = true) : TileBound c0 r.1 r.2.1 r.2.2.1 r.2.2.2 := DegSlow.slow_sound tab hr
def coeff : Side := (-9016,234,1,128)
theorem price : TileBound c0 coeff coeff coeff (-976431365) := Slow4.sound T32x32.cov (by norm_num) (r := (coeff, coeff, coeff, (-976431365 : ℤ))) (by decide +kernel)
/-- Each projective edge has four lifted darts. -/
theorem budget {T : Atlas 36} {τ : Equiv.Perm (Fin 36)} {Y : Fin 36 → V} {R g : Fin 36 → Fin 36 → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) :
    (∑ x, ∑ u ∈ T.nbr x, Rows.ex c0 Y x u)/4 < 12779/1000 := by
  have h := Rows.sum_exq H s (by norm_num) (by norm_num) (-4508) 234 (1) 128 (-976431365) (by norm_num) (by norm_num) price
  norm_num at h
  linarith only [h, Real.pi_lt_d20]
end Rows.Budget18

namespace Rows.Stars18
open L18 Tammes Tammes.CertK Lines Hull27 Finset Rows.Budget18
open scoped RealInnerProductSpace
local notation "c0" => (825026957/1000000000 : ℝ)
variable {T : Atlas 36} {τ : Equiv.Perm (Fin 36)} {Y : Fin 36 → V} {R g : Fin 36 → Fin 36 → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (u : Fin 36)
theorem face3 : TileBound c0 (889,0,0,0) (889,0,0,0) (0,0,0,-512) (64508918) := slow ((889,0,0,0), (889,0,0,0), (0,0,0,-512), (64508918 : ℤ)) (by decide +kernel)
include H s in
theorem deg3 (h : (T.nbr u).card = 3) : (5142124 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (889) 0 512 (64508918) face3
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
theorem face4 : TileBound c0 (111,0,0,0) (111,0,0,0) (0,0,0,-64) (8047026) := slow ((111,0,0,0), (111,0,0,0), (0,0,0,-64), (8047026 : ℤ)) (by decide +kernel)
include H s in
theorem deg4 (h : (T.nbr u).card = 4) : (3223157 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (111) 0 64 (8047026) face4
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
theorem face5 : TileBound c0 (887,0,0,0) (887,0,0,0) (0,0,0,-512) (64293282) := slow ((887,0,0,0), (887,0,0,0), (0,0,0,-512), (64293282 : ℤ)) (by decide +kernel)
include H s in
theorem deg5 (h : (T.nbr u).card = 5) : (1304682 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (887) 0 512 (64293282) face5
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
theorem face6 : TileBound c0 (-221,0,0,-64) (-221,0,0,-64) (0,0,0,0) (-15954664) := fast ((-221,0,0,-64), (-221,0,0,-64), (0,0,0,0), (-15954664 : ℤ)) (by decide +kernel)
include H s in
theorem deg6 (h : (T.nbr u).card = 6) : (563352 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-221) 64 0 (-15954664) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg7 (h : (T.nbr u).card = 7) : (2465296 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-221) 64 0 (-15954664) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg8 (h : (T.nbr u).card = 8) : (4367241 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-221) 64 0 (-15954664) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg9 (h : (T.nbr u).card = 9) : (6269185 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-221) 64 0 (-15954664) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg10 (h : (T.nbr u).card = 10) : (8171129 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-221) 64 0 (-15954664) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
theorem face11 : TileBound c0 (-1327,0,0,-384) (-1327,0,0,-384) (0,0,0,0) (-95768968) := fast ((-1327,0,0,-384), (-1327,0,0,-384), (0,0,0,0), (-95768968 : ℤ)) (by decide +kernel)
include H s in
theorem deg11 (h : (T.nbr u).card = 11) : (10073849 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-1327) 384 0 (-95768968) face11
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
end Rows.Stars18
#print axioms Rows.Budget18.budget
#print axioms Rows.Stars18.deg9
