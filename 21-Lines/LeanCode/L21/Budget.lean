import Lines.Total18
import Lines.Star
import Tammes.DegSat
import Tammes.DegSlow
import Lines.Slow4
import L21.T32x32

/-! # 21 lines: the sum of all edge lengths, the lengths around a vertex

`ex c0 Y x u = (c0 - ⟪Y x, Y u⟫) / (1 - c0)`. One tile inequality bounds the sum over all edges, one each the sum over a star (degree at least 6) or over the opposite edges (degree at most 5). -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace Rows.Budget21
open L21 Tammes Tammes.CertK Lines Hull27 Finset
open scoped RealInnerProductSpace
local notation "c0" => (846043766/1000000000 : ℝ)
theorem small : small 33 T32x32.rows = true := by decide +kernel
theorem idx : (idx 33).length = lanes 33 := by decide +kernel
theorem tab : Grid c0 33 T32x32.rows := fun f₀ f₁ f₂ M h₀ h₁ h₂ h₃ h₄ h₅ ht => Tammes.Grid.Cov.grid T32x32.cov (by norm_num) f₀ f₁ f₂ M h₀ h₁ h₂ h₃ h₄ h₅ ht
theorem fast (r : Row) (hr : rowOK (tbOf 33 T32x32.rows) r = true) : TileBound c0 r.1 r.2.1 r.2.2.1 r.2.2.2 := row_sound tab (small_sound small) (tbOf_ok idx (small_sound small)) hr
theorem slow (r : Row) (hr : DegSlow.slowOK 33 T32x32.rows r = true) : TileBound c0 r.1 r.2.1 r.2.2.1 r.2.2.2 := DegSlow.slow_sound tab hr
def coeff : Side := (-10368,236,-2,125)
theorem price : TileBound c0 coeff coeff coeff (-1115722799) := Slow4.sound T32x32.cov (by norm_num) (r := (coeff, coeff, coeff, (-1115722799 : ℤ))) (by decide +kernel)
/-- Each projective edge has four lifted darts. -/
theorem budget {T : Atlas 42} {τ : Equiv.Perm (Fin 42)} {Y : Fin 42 → V} {R g : Fin 42 → Fin 42 → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) :
    (∑ x, ∑ u ∈ T.nbr x, Rows.ex c0 Y x u)/4 < 12119/1000 := by
  have h := Rows.sum_exq H s (by norm_num) (by norm_num) (-5184) 236 (-2) 125 (-1115722799) (by norm_num) (by norm_num) price
  norm_num at h
  linarith only [h, Real.pi_lt_d20]
end Rows.Budget21

namespace Rows.Stars21
open L21 Tammes Tammes.CertK Lines Hull27 Finset Rows.Budget21
open scoped RealInnerProductSpace
local notation "c0" => (846043766/1000000000 : ℝ)
variable {T : Atlas 42} {τ : Equiv.Perm (Fin 42)} {Y : Fin 42 → V} {R g : Fin 42 → Fin 42 → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (u : Fin 42)
theorem face3 : TileBound c0 (901,0,0,0) (901,0,0,0) (0,0,0,-512) (64994758) := slow ((901,0,0,0), (901,0,0,0), (0,0,0,-512), (64994758 : ℤ)) (by decide +kernel)
include H s in
theorem deg3 (h : (T.nbr u).card = 3) : (5245949 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (901) 0 512 (64994758) face3
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
theorem face4 : TileBound c0 (225,0,0,0) (225,0,0,0) (0,0,0,-128) (16219862) := slow ((225,0,0,0), (225,0,0,0), (0,0,0,-128), (16219862 : ℤ)) (by decide +kernel)
include H s in
theorem deg4 (h : (T.nbr u).card = 4) : (3310428 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (225) 0 128 (16219862) face4
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
theorem face5 : TileBound c0 (671,0,0,0) (671,0,0,0) (0,0,0,-384) (48329258) := slow ((671,0,0,0), (671,0,0,0), (0,0,0,-384), (48329258 : ℤ)) (by decide +kernel)
include H s in
theorem deg5 (h : (T.nbr u).card = 5) : (1377050 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (671) 0 384 (48329258) face5
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
theorem face6 : TileBound c0 (-1343,0,0,-384) (-1343,0,0,-384) (0,0,0,0) (-96340290) := fast ((-1343,0,0,-384), (-1343,0,0,-384), (0,0,0,0), (-96340290 : ℤ)) (by decide +kernel)
include H s in
theorem deg6 (h : (T.nbr u).card = 6) : (497264 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-1343) 384 0 (-96340290) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg7 (h : (T.nbr u).card = 7) : (2411374 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-1343) 384 0 (-96340290) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg8 (h : (T.nbr u).card = 8) : (4325483 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-1343) 384 0 (-96340290) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
theorem face9 : TileBound c0 (-7,0,0,-2) (-7,0,0,-2) (0,0,0,0) (-502017) := fast ((-7,0,0,-2), (-7,0,0,-2), (0,0,0,0), (-502017 : ℤ)) (by decide +kernel)
include H s in
theorem deg9 (h : (T.nbr u).card = 9) : (6239811 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-7) 2 0 (-502017) face9
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg10 (h : (T.nbr u).card = 10) : (8154854 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-7) 2 0 (-502017) face9
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg11 (h : (T.nbr u).card = 11) : (10069897 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-7) 2 0 (-502017) face9
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
end Rows.Stars21
#print axioms Rows.Budget21.budget
#print axioms Rows.Stars21.deg9
