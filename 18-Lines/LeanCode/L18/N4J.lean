import L18.N4T0
import L18.N4T1
import L18.N4T2
import L18.N4T3
import L18.N4T4
import L18.N4T5
import L18.N4T6
import L18.N4T7
import L18.N4T8
import L18.N4T9
import L18.N4T10
import L18.N4T11
import L18.F4J

/-! # The small maps of all batches of the family 4 do not occur -/

set_option maxRecDepth 100000
noncomputable section
open Lines Lines.Forbid Tammes Hull27
namespace L18.N4J
theorem tabs {τ : Equiv.Perm (Fin 36)} {T : Atlas 36} {Y : Fin 36 → V} {R g : Fin 36 → Fin 36 → ℝ} (H : IsHullA τ T (825026957 / 1000000000) Y R g) (s : Sep (825026957 / 1000000000) Y) (F : Fam4.In T) : F4.Tabs fun w => None T τ (patK w) where
  t0 := N40.tab H s F
  t1 := N41.tab H s F
  t2 := N42.tab H s F
  t3 := N43.tab H s F
  t4 := N44.tab H s F
  t5 := N45.tab H s F
  t6 := N46.tab H s F
  t7 := N47.tab H s F
  t8 := N48.tab H s F
  t9 := N49.tab H s F
  t10 := N410.tab H s F
  t11 := N411.tab H s F
  t12 := N412.tab H s F
  t13 := N413.tab H s F
  t14 := N414.tab H s F
  t15 := N415.tab H s F
  t16 := N416.tab H s F
  t17 := N417.tab H s F
  t18 := N418.tab H s F
  t19 := N419.tab H s F
  t20 := N420.tab H s F
  t21 := N421.tab H s F
  t22 := N422.tab H s F
  t23 := N423.tab H s F
  t24 := N424.tab H s F
  t25 := N425.tab H s F
  t26 := N426.tab H s F
  t27 := N427.tab H s F
  t28 := N428.tab H s F
  t29 := N429.tab H s F
  t30 := N430.tab H s F
  t31 := N431.tab H s F
  t32 := N432.tab H s F
  t33 := N433.tab H s F
  t34 := N434.tab H s F
  t35 := N435.tab H s F
  t36 := N436.tab H s F
  t37 := N437.tab H s F
  t38 := N438.tab H s F
  t39 := N439.tab H s F
  t40 := N440.tab H s F
  t41 := N441.tab H s F
  t42 := N442.tab H s F
  t43 := N443.tab H s F
  t44 := N444.tab H s F
  t45 := N445.tab H s F
  t46 := N446.tab H s F
  t47 := N447.tab H s F
  t48 := N448.tab H s F
  t49 := N449.tab H s F
  t50 := N450.tab H s F
  t51 := N451.tab H s F
  t52 := N452.tab H s F
  t53 := N453.tab H s F
  t54 := N454.tab H s F
  t55 := N455.tab H s F
  t56 := N456.tab H s F
  t57 := N457.tab H s F
  t58 := N458.tab H s F
  t59 := N459.tab H s F
  t60 := N460.tab H s F
  t61 := N461.tab H s F
  t62 := N462.tab H s F
  t63 := N463.tab H s F
  t64 := N464.tab H s F
  t65 := N465.tab H s F
  t66 := N466.tab H s F
  t67 := N467.tab H s F
  t68 := N468.tab H s F
  t69 := N469.tab H s F
  t70 := N470.tab H s F
  t71 := N471.tab H s F
  t72 := N472.tab H s F
  t73 := N473.tab H s F
  t74 := N474.tab H s F
  t75 := N475.tab H s F
  t76 := N476.tab H s F
  t77 := N477.tab H s F
  t78 := N478.tab H s F
  t79 := N479.tab H s F
  t80 := N480.tab H s F
  t81 := N481.tab H s F
  t82 := N482.tab H s F
  t83 := N483.tab H s F
  t84 := N484.tab H s F
  t85 := N485.tab H s F
  t86 := N486.tab H s F
  t87 := N487.tab H s F
  t88 := N488.tab H s F
  t89 := N489.tab H s F
  t90 := N490.tab H s F
  t91 := N491.tab H s F
  t92 := N492.tab H s F
  t93 := N493.tab H s F
  t94 := N494.tab H s F
  t95 := N495.tab H s F
  t96 := N496.tab H s F
  t97 := N497.tab H s F
  t98 := N498.tab H s F
  t99 := N499.tab H s F
  t100 := N4100.tab H s F
  t101 := N4101.tab H s F
  t102 := N4102.tab H s F
  t103 := N4103.tab H s F
  t104 := N4104.tab H s F
  t105 := N4105.tab H s F
  t106 := N4106.tab H s F
  t107 := N4107.tab H s F
  t108 := N4108.tab H s F
  t109 := N4109.tab H s F
  t110 := N4110.tab H s F
  t111 := N4111.tab H s F
  t112 := N4112.tab H s F
  t113 := N4113.tab H s F
  t114 := N4114.tab H s F
  t115 := N4115.tab H s F
  t116 := N4116.tab H s F
  t117 := N4117.tab H s F
  t118 := N4118.tab H s F
  t119 := N4119.tab H s F
  t120 := N4120.tab H s F
  t121 := N4121.tab H s F
  t122 := N4122.tab H s F
  t123 := N4123.tab H s F
  t124 := N4124.tab H s F
  t125 := N4125.tab H s F
  t126 := N4126.tab H s F
  t127 := N4127.tab H s F
  t128 := N4128.tab H s F
  t129 := N4129.tab H s F
  t130 := N4130.tab H s F
  t131 := N4131.tab H s F
  t132 := N4132.tab H s F
  t133 := N4133.tab H s F
  t134 := N4134.tab H s F
  t135 := N4135.tab H s F
  t136 := N4136.tab H s F
  t137 := N4137.tab H s F
  t138 := N4138.tab H s F
  t139 := N4139.tab H s F
  t140 := N4140.tab H s F
  t141 := N4141.tab H s F
  t142 := N4142.tab H s F
  t143 := N4143.tab H s F
  t144 := N4144.tab H s F
  t145 := N4145.tab H s F
  t146 := N4146.tab H s F
  t147 := N4147.tab H s F
  t148 := N4148.tab H s F
  t149 := N4149.tab H s F
  t150 := N4150.tab H s F
  t151 := N4151.tab H s F
  t152 := N4152.tab H s F
  t153 := N4153.tab H s F
  t154 := N4154.tab H s F
  t155 := N4155.tab H s F
  t156 := N4156.tab H s F
  t157 := N4157.tab H s F
  t158 := N4158.tab H s F
  t159 := N4159.tab H s F
  t160 := N4160.tab H s F
  t161 := N4161.tab H s F
  t162 := N4162.tab H s F
  t163 := N4163.tab H s F
  t164 := N4164.tab H s F
  t165 := N4165.tab H s F
  t166 := N4166.tab H s F
  t167 := N4167.tab H s F
  t168 := N4168.tab H s F
  t169 := N4169.tab H s F
  t170 := N4170.tab H s F
  t171 := N4171.tab H s F
  t172 := N4172.tab H s F
  t173 := N4173.tab H s F
  t174 := N4174.tab H s F
  t175 := N4175.tab H s F
  t176 := N4176.tab H s F
  t177 := N4177.tab H s F
  t178 := N4178.tab H s F
  t179 := N4179.tab H s F
  t180 := N4180.tab H s F
  t181 := N4181.tab H s F
  t182 := N4182.tab H s F
  t183 := N4183.tab H s F
  tt := fun _ h => absurd h (Nat.not_lt_zero _)
end L18.N4J
end
#print axioms L18.N4J.tabs
