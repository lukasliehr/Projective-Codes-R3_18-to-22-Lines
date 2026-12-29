import L22.N4T0
import L22.N4T1
import L22.N4T2
import L22.F4J

/-! # The small maps of all batches of the family 4 do not occur -/

set_option maxRecDepth 100000
noncomputable section
open Lines Lines.Forbid Tammes Hull27
namespace L22.N4J
theorem tabs {τ : Equiv.Perm (Fin 44)} {T : Atlas 44} {Y : Fin 44 → V} {R g : Fin 44 → Fin 44 → ℝ} (H : IsHullA τ T (848923830 / 1000000000) Y R g) (s : Sep (848923830 / 1000000000) Y) (F : Fam4.In T) : F4.Tabs fun w => None T τ (patK w) where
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
  tt := fun _ h => absurd h (Nat.not_lt_zero _)
end L22.N4J
end
#print axioms L22.N4J.tabs
