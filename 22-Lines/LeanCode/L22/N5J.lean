import L22.N5T0
import L22.N5T1
import L22.N5T2
import L22.N5T3
import L22.N5T4
import L22.N5T5
import L22.N5T6
import L22.N5T7
import L22.F5J

/-! # The small maps of all batches of the family 5 do not occur -/

set_option maxRecDepth 100000
noncomputable section
open Lines Lines.Forbid Tammes Hull27
namespace L22.N5J
theorem tabs {τ : Equiv.Perm (Fin 44)} {T : Atlas 44} {Y : Fin 44 → V} {R g : Fin 44 → Fin 44 → ℝ} (H : IsHullA τ T (848923830 / 1000000000) Y R g) (s : Sep (848923830 / 1000000000) Y) (F : Fam5.In T) : F5.Tabs fun w => None T τ (patK w) where
  t0 := N50.tab H s F
  t1 := N51.tab H s F
  t2 := N52.tab H s F
  t3 := N53.tab H s F
  t4 := N54.tab H s F
  t5 := N55.tab H s F
  t6 := N56.tab H s F
  t7 := N57.tab H s F
  t8 := N58.tab H s F
  t9 := N59.tab H s F
  t10 := N510.tab H s F
  t11 := N511.tab H s F
  t12 := N512.tab H s F
  t13 := N513.tab H s F
  t14 := N514.tab H s F
  t15 := N515.tab H s F
  t16 := N516.tab H s F
  t17 := N517.tab H s F
  t18 := N518.tab H s F
  t19 := N519.tab H s F
  t20 := N520.tab H s F
  t21 := N521.tab H s F
  t22 := N522.tab H s F
  t23 := N523.tab H s F
  t24 := N524.tab H s F
  t25 := N525.tab H s F
  t26 := N526.tab H s F
  t27 := N527.tab H s F
  t28 := N528.tab H s F
  t29 := N529.tab H s F
  t30 := N530.tab H s F
  t31 := N531.tab H s F
  t32 := N532.tab H s F
  t33 := N533.tab H s F
  t34 := N534.tab H s F
  t35 := N535.tab H s F
  t36 := N536.tab H s F
  t37 := N537.tab H s F
  t38 := N538.tab H s F
  t39 := N539.tab H s F
  t40 := N540.tab H s F
  t41 := N541.tab H s F
  t42 := N542.tab H s F
  t43 := N543.tab H s F
  t44 := N544.tab H s F
  t45 := N545.tab H s F
  t46 := N546.tab H s F
  t47 := N547.tab H s F
  t48 := N548.tab H s F
  t49 := N549.tab H s F
  t50 := N550.tab H s F
  t51 := N551.tab H s F
  t52 := N552.tab H s F
  t53 := N553.tab H s F
  t54 := N554.tab H s F
  t55 := N555.tab H s F
  t56 := N556.tab H s F
  t57 := N557.tab H s F
  t58 := N558.tab H s F
  t59 := N559.tab H s F
  t60 := N560.tab H s F
  t61 := N561.tab H s F
  t62 := N562.tab H s F
  t63 := N563.tab H s F
  t64 := N564.tab H s F
  t65 := N565.tab H s F
  t66 := N566.tab H s F
  t67 := N567.tab H s F
  t68 := N568.tab H s F
  t69 := N569.tab H s F
  t70 := N570.tab H s F
  t71 := N571.tab H s F
  t72 := N572.tab H s F
  t73 := N573.tab H s F
  t74 := N574.tab H s F
  t75 := N575.tab H s F
  t76 := N576.tab H s F
  t77 := N577.tab H s F
  t78 := N578.tab H s F
  t79 := N579.tab H s F
  t80 := N580.tab H s F
  t81 := N581.tab H s F
  t82 := N582.tab H s F
  t83 := N583.tab H s F
  t84 := N584.tab H s F
  t85 := N585.tab H s F
  t86 := N586.tab H s F
  t87 := N587.tab H s F
  t88 := N588.tab H s F
  t89 := N589.tab H s F
  t90 := N590.tab H s F
  t91 := N591.tab H s F
  t92 := N592.tab H s F
  t93 := N593.tab H s F
  t94 := N594.tab H s F
  t95 := N595.tab H s F
  t96 := N596.tab H s F
  t97 := N597.tab H s F
  t98 := N598.tab H s F
  t99 := N599.tab H s F
  t100 := N5100.tab H s F
  t101 := N5101.tab H s F
  t102 := N5102.tab H s F
  t103 := N5103.tab H s F
  t104 := N5104.tab H s F
  t105 := N5105.tab H s F
  t106 := N5106.tab H s F
  t107 := N5107.tab H s F
  t108 := N5108.tab H s F
  t109 := N5109.tab H s F
  t110 := N5110.tab H s F
  t111 := N5111.tab H s F
  t112 := N5112.tab H s F
  t113 := N5113.tab H s F
  t114 := N5114.tab H s F
  t115 := N5115.tab H s F
  t116 := N5116.tab H s F
  t117 := N5117.tab H s F
  t118 := N5118.tab H s F
  t119 := N5119.tab H s F
  t120 := N5120.tab H s F
  t121 := N5121.tab H s F
  t122 := N5122.tab H s F
  t123 := N5123.tab H s F
  t124 := N5124.tab H s F
  t125 := N5125.tab H s F
  tt := fun _ h => absurd h (Nat.not_lt_zero _)
end L22.N5J
end
#print axioms L22.N5J.tabs
