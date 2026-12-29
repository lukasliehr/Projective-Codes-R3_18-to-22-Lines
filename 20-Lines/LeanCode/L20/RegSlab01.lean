import L20.RegSlab01P0
import L20.RegSlab01P1
import L20.RegSlab01P2

/-! 20 lines: end region of the best configurations -/
namespace Zone.Slab01
open Tammes Tammes.Loc.K Lines Lines.LocK Zone.Frame01
noncomputable section
theorem t12 : Tree 20 25 es 1 4000 s12 := .dead (by decide +kernel)
theorem t11 : Tree 20 25 es 1 4000 s11 := .step p11 pass11 t12
theorem t10 : Tree 20 25 es 1 4000 s10 := .step p10 pass10 t11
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
    (ref : RefL L20.V01.h40 inst.T inst.C 841442767737342 841442767737343 c X)
    (small : SUniqueL L20.V01.h40 c X L20.V01.edges L20.V01.faces (prodT inst.T) (1/4000)) :
    ∀ Z : Fin 20 → V, SepL c Z → NearR box unit L20.V01.faces (prodT inst.T) (lift L20.V01.h40 Z) → CongruentL Z X :=
  ref.region corners geometry links distinct placed (by decide +kernel) entrance start_ok (by decide +kernel) t0
    (by rfl) (by rfl) (by rfl) small (by norm_num)
#print axioms region
end
end Zone.Slab01
