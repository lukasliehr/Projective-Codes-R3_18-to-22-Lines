import Lines.SparseL
import L18.Budget

/-! # 18 lines: the numbers of the length exit. Unit: a millionth. -/

noncomputable section
namespace Rows.Sparse.N18
open Lines Tammes Hull27
open Finset
local notation "c₀" => (825026957/1000000000 : ℝ)
def starFee (k : ℕ) : ℕ := if k = 3 then 5142124 else if k = 4 then 3223157 else if k = 5 then 1304682 else if k = 6 then 563352 else if k = 7 then 2465296 else if k = 8 then 4367241 else if k = 9 then 6269185 else if k = 10 then 8171129 else if k = 11 then 10073849 else 0
def pathFee (k : ℕ) : ℕ := if k = 3 then 5572749 else if k = 4 then 2695733 else if k = 5 then 457497 else 0
def pr : Prices := ⟨12779000, 2650054, starFee, pathFee⟩

theorem bounds {τ : Equiv.Perm (Fin 36)} {T : Atlas 36} {Y : Fin 36 → V} {R g : Fin 36 → Fin 36 → ℝ} (H : IsHullA τ T c₀ Y R g) (sep : Sep c₀ Y) : Bounds pr T c₀ Y := by
  constructor
  · have hb := Rows.Budget18.budget H sep
    change 1000000 * _ ≤ 4 * (12779000 : ℝ)
    linarith only [hb]
  · norm_num [pr]
  · intro v
    dsimp only
    generalize hd : (T.nbr v).card = k
    intro pos
    have ran : 3 ≤ k ∧ k ≤ 11 := by
      change 0 < starFee k at pos
      unfold starFee at pos
      split_ifs at pos <;> omega
    obtain ⟨klo,khi⟩ := ran
    interval_cases k
    · have h := Rows.Stars18.deg3 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars18.deg4 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars18.deg5 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars18.deg6 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars18.deg7 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars18.deg8 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars18.deg9 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars18.deg10 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars18.deg11 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
  · intro k pos
    have ran : 3 ≤ k ∧ k ≤ 5 := by
      change 0 < pathFee k at pos
      unfold pathFee at pos
      split_ifs at pos <;> omega
    obtain ⟨klo,khi⟩ := ran
    interval_cases k
    · norm_num [pr,pathFee,Real.cos_pi_div_three]
    · have up : Real.sqrt 2 < 1414213562374/1000000000000 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      norm_num [pr,pathFee,Real.cos_pi_div_four]
      linarith only [up]
    · have up : Real.sqrt 5 < 2236067977500/1000000000000 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      norm_num [pr,pathFee,Real.cos_pi_div_five]
      linarith only [up]

/-- Realizability and a successful L exit are incompatible at this case threshold. -/
theorem noL {T : Atlas 36} {Y : Fin 36 → V} {R g : Fin 36 → Fin 36 → ℝ} (hull : IsHullA (tau (n := 18) rfl) T c₀ Y R g) (sep : Sep c₀ Y)
    {D K H Z G s : ℕ} {cost : Fin 36 → ℕ} {φ : ℕ → Fin 36} {ds : List Demand} (r : Gen.Real T (tau (n := 18) rfl) D cost 18 K H Z G s φ) (ok : okL pr ds K H Z G = true) : False :=
  okL_sound hull sep (by norm_num) (by norm_num) (by norm_num) (bounds hull sep) r ok

end Rows.Sparse.N18
end
#print axioms Rows.Sparse.N18.bounds
