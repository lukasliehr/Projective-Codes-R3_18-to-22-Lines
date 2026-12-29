import Lines.Model

/-! # 22 lines: the threshold

The best coherence is about `0.84892382934672200`. Everything except the best configuration itself is proved for coherence at most `c0`, the next number with nine digits. -/

namespace L22

/-- a rational number slightly above the best coherence -/
noncomputable def c0 : ℝ := 848923830 / 1000000000

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num
/-- the number of points on the sphere -/
theorem hN : 44 = 22 + 22 := rfl

end L22
