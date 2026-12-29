import Lines.Model

/-! # 20 lines: the threshold

The best coherence is about `0.84144276773734200`. Everything except the best configuration itself is proved for coherence at most `c0`, the next number with nine digits. -/

namespace L20

/-- a rational number slightly above the best coherence -/
noncomputable def c0 : ℝ := 841442768 / 1000000000

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num
/-- the number of points on the sphere -/
theorem hN : 40 = 20 + 20 := rfl

end L20
