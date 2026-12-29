import L20.RegArea20P0
import L20.RegArea20P1
import L20.RegArea20P2
import L20.RegArea20P3
import L20.RegArea20P4
import L20.RegArea20P5
import L20.RegArea20P6

/-! 20 lines: end region of the best configurations -/
namespace Zone.Area20
open Tammes Tammes.Loc.K Lines Lines.LocK Zone.Wide20
noncomputable section
theorem t16 : Tree 20 25 es 1 4000 s16 := .near (by decide +kernel)
theorem t15 : Tree 20 25 es 1 4000 s15 := .step p15 pass15 t16
theorem t14 : Tree 20 25 es 1 4000 s14 := .step p14 pass14 t15
theorem t13 : Tree 20 25 es 1 4000 s13 := .step p13 pass13 t14
theorem t12 : Tree 20 25 es 1 4000 s12 := .step p12 pass12 t13
theorem t11 : Tree 20 25 es 1 4000 s11 := .step p11 pass11 t12
theorem t28 : Tree 20 25 es 1 4000 s28 := .dead (by decide +kernel)
theorem t27 : Tree 20 25 es 1 4000 s27 := .step p27 pass27 t28
theorem t26 : Tree 20 25 es 1 4000 s26 := .step p26 pass26 t27
theorem t25 : Tree 20 25 es 1 4000 s25 := .step p25 pass25 t26
theorem t24 : Tree 20 25 es 1 4000 s24 := .step p24 pass24 t25
theorem t23 : Tree 20 25 es 1 4000 s23 := .step p23 pass23 t24
theorem t22 : Tree 20 25 es 1 4000 s22 := .step p22 pass22 t23
theorem t21 : Tree 20 25 es 1 4000 s21 := .step p21 pass21 t22
theorem t20 : Tree 20 25 es 1 4000 s20 := .step p20 pass20 t21
theorem t32 : Tree 20 25 es 1 4000 s32 := .dead (by decide +kernel)
theorem t31 : Tree 20 25 es 1 4000 s31 := .step p31 pass31 t32
theorem t30 : Tree 20 25 es 1 4000 s30 := .step p30 pass30 t31
theorem t29 : Tree 20 25 es 1 4000 s29 := .step p29 pass29 t30
theorem t19 : Tree 20 25 es 1 4000 s19 := .split 29 (-5213360) t20 t29
theorem t18 : Tree 20 25 es 1 4000 s18 := .step p18 pass18 t19
theorem t17 : Tree 20 25 es 1 4000 s17 := .step p17 pass17 t18
theorem t10 : Tree 20 25 es 1 4000 s10 := .split 15 (5362632) t11 t17
theorem t9 : Tree 20 25 es 1 4000 s9 := .step p9 pass9 t10
theorem t8 : Tree 20 25 es 1 4000 s8 := .step p8 pass8 t9
theorem t7 : Tree 20 25 es 1 4000 s7 := .step p7 pass7 t8
theorem t6 : Tree 20 25 es 1 4000 s6 := .step p6 pass6 t7
theorem t5 : Tree 20 25 es 1 4000 s5 := .step p5 pass5 t6
theorem t4 : Tree 20 25 es 1 4000 s4 := .step p4 pass4 t5
theorem t3 : Tree 20 25 es 1 4000 s3 := .step p3 pass3 t4
theorem t2 : Tree 20 25 es 1 4000 s2 := .step p2 pass2 t3
theorem t1 : Tree 20 25 es 1 4000 s1 := .step p1 pass1 t2
theorem t0 : Tree 20 25 es 1 4000 s0 := .step p0 pass0 t1
theorem entrance : rgIn inst unit 841442767737343 (10^15) box = true := by decide +kernel
theorem start_ok : rgOk inst unit 841442767737343 (10^15) box (reps es) s0 = true := by decide +kernel
theorem region {c : ℝ} {X : Fin 20 → V}
    (ref : RefL L20.V00.h40 inst.T inst.C 841442767737342 841442767737343 c X)
    (small : SUniqueL L20.V00.h40 c X L20.V00.edges L20.V00.faces (prodT inst.T) (1/4000)) :
    ∀ Z : Fin 20 → V, SepL c Z → NearR box unit L20.V00.faces (prodT inst.T) (lift L20.V00.h40 Z) → CongruentL Z X :=
  ref.region corners geometry links distinct placed (by decide +kernel) entrance start_ok (by decide +kernel) t0
    (by rfl) (by rfl) (by rfl) small (by norm_num)
#print axioms region
end
end Zone.Area20
