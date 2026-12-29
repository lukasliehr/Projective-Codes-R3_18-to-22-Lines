import Lines.SparseL
import L21.Budget

/-! # 21 lines: the numbers of the length exit. Unit: a millionth. -/

noncomputable section
namespace Rows.Sparse.N21
open Lines Tammes Hull27
open Finset
local notation "c₀" => (846043766/1000000000 : ℝ)
def starFee (k : ℕ) : ℕ := if k = 3 then 5245949 else if k = 4 then 3310428 else if k = 5 then 1377050 else if k = 6 then 497264 else if k = 7 then 2411374 else if k = 8 then 4325483 else if k = 9 then 6239811 else if k = 10 then 8154854 else if k = 11 then 10069897 else 0
def pathFee (k : ℕ) : ℕ := if k = 3 then 6743028 else if k = 4 then 3609778 else if k = 5 then 1202509 else 0
def pr : Prices := ⟨12119000, 2692088, starFee, pathFee⟩

theorem bounds {τ : Equiv.Perm (Fin 42)} {T : Atlas 42} {Y : Fin 42 → V} {R g : Fin 42 → Fin 42 → ℝ} (H : IsHullA τ T c₀ Y R g) (sep : Sep c₀ Y) : Bounds pr T c₀ Y := by
  constructor
  · have hb := Rows.Budget21.budget H sep
    change 1000000 * _ ≤ 4 * (12119000 : ℝ)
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
    · have h := Rows.Stars21.deg3 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars21.deg4 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars21.deg5 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars21.deg6 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars21.deg7 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars21.deg8 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars21.deg9 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars21.deg10 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars21.deg11 H sep v hd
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
theorem noL {T : Atlas 42} {Y : Fin 42 → V} {R g : Fin 42 → Fin 42 → ℝ} (hull : IsHullA (tau (n := 21) rfl) T c₀ Y R g) (sep : Sep c₀ Y)
    {D K H Z G s : ℕ} {cost : Fin 42 → ℕ} {φ : ℕ → Fin 42} {ds : List Demand} (r : Gen.Real T (tau (n := 21) rfl) D cost 21 K H Z G s φ) (ok : okL pr ds K H Z G = true) : False :=
  okL_sound hull sep (by norm_num) (by norm_num) (by norm_num) (bounds hull sep) r ok

end Rows.Sparse.N21
end
#print axioms Rows.Sparse.N21.bounds
