import Lines.SparseL
import L22.Budget

/-! # 22 lines: the numbers of the length exit. Unit: a millionth. -/

noncomputable section
namespace Rows.Sparse.N22
open Lines Tammes Hull27
open Finset
local notation "c₀" => (848923830/1000000000 : ℝ)
def starFee (k : ℕ) : ℕ := if k = 3 then 5260268 else if k = 4 then 3323263 else if k = 5 then 1386899 else if k = 6 then 488247 else if k = 7 then 2404263 else if k = 8 then 4320278 else if k = 9 then 6236365 else if k = 10 then 8152843 else if k = 11 then 10069321 else 0
def pathFee (k : ℕ) : ℕ := if k = 3 then 6928766 else if k = 4 then 3754848 else if k = 5 then 1320752 else 0
def pr : Prices := ⟨8889000, 2697848, starFee, pathFee⟩

theorem bounds {τ : Equiv.Perm (Fin 44)} {T : Atlas 44} {Y : Fin 44 → V} {R g : Fin 44 → Fin 44 → ℝ} (H : IsHullA τ T c₀ Y R g) (sep : Sep c₀ Y) : Bounds pr T c₀ Y := by
  constructor
  · have hb := Rows.Budget22.budget H sep
    change 1000000 * _ ≤ 4 * (8889000 : ℝ)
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
    · have h := Rows.Stars22.deg3 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars22.deg4 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars22.deg5 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars22.deg6 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars22.deg7 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars22.deg8 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars22.deg9 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars22.deg10 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars22.deg11 H sep v hd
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
theorem noL {T : Atlas 44} {Y : Fin 44 → V} {R g : Fin 44 → Fin 44 → ℝ} (hull : IsHullA (tau (n := 22) rfl) T c₀ Y R g) (sep : Sep c₀ Y)
    {D K H Z G s : ℕ} {cost : Fin 44 → ℕ} {φ : ℕ → Fin 44} {ds : List Demand} (r : Gen.Real T (tau (n := 22) rfl) D cost 22 K H Z G s φ) (ok : okL pr ds K H Z G = true) : False :=
  okL_sound hull sep (by norm_num) (by norm_num) (by norm_num) (bounds hull sep) r ok

end Rows.Sparse.N22
end
#print axioms Rows.Sparse.N22.bounds
