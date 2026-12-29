import L21.RegK0_0
import L21.RegK0_1
import L21.RegK0_2
import L21.RegK0_3
import L21.RegK0_4
import L21.RegK0_5
import L21.RegK0_6
import L21.RegK0_7
import L21.RegK0_8
import L21.RegK0_9
import L21.RegK0_10
import L21.RegK0_11
import L21.RegK0_12
import L21.RegK0_13
import L21.RegK0_14
import L21.RegK0_15
import L21.Loc
import Lines.RegionMk

/-! # 21 lines: the first cell of the region of `L21/RegionX.lean`

A tree of 64 passes leads into the neighbourhood of `L21/Loc.lean`, into empty intervals, or into smaller cells. -/

noncomputable section
namespace L21
open Tammes Lines Tammes.Loc.K Lines.LocK
open scoped RealInnerProductSpace

namespace RegG0
open Reg0
theorem end0 : finB 3 1000 state11 = true := by decide +kernel
theorem end1 : finB 3 1000 state16 = true := by decide +kernel
theorem end2 : finB 3 1000 state25 = true := by decide +kernel
theorem end3 : finB 3 1000 state33 = true := by decide +kernel
theorem end4 : finB 3 1000 state43 = true := by decide +kernel
theorem end5 : finB 3 1000 state51 = true := by decide +kernel
theorem end6 : finB 3 1000 state59 = true := by decide +kernel
theorem end7 : finB 3 1000 state64 = true := by decide +kernel
def kids : List (List (Rg 42)) := []

theorem tree : TreeL 21 25 Reg0.edges (leafQ 21 3 1000 inst.T Reg0.edges 1000000 kids) state0 :=
  .step _ step0 <| .step _ step1 <| .split 4 (0)
  (.step _ step2 <| .split 24 (0)
   (.step _ step3 <| .step _ step4 <| .split 31 (0)
    (.step _ step5 <| .step _ step6 <| .step _ step7 <| .step _ step8 <| .step _ step9 <| .step _ step10 <| .leaf (Or.inl end0))
    (.step _ step11 <| .step _ step12 <| .step _ step13 <| .step _ step14 <| .step _ step15 <| .leaf (Or.inl end1)))
   (.step _ step16 <| .split 31 (0)
    (.step _ step17 <| .step _ step18 <| .step _ step19 <| .step _ step20 <| .step _ step21 <| .step _ step22 <| .step _ step23 <| .step _ step24 <| .leaf (Or.inl end2))
    (.step _ step25 <| .step _ step26 <| .step _ step27 <| .step _ step28 <| .step _ step29 <| .step _ step30 <| .step _ step31 <| .step _ step32 <| .leaf (Or.inl end3))))
  (.step _ step33 <| .split 16 (0)
   (.step _ step34 <| .split 43 (0)
    (.step _ step35 <| .step _ step36 <| .step _ step37 <| .step _ step38 <| .step _ step39 <| .step _ step40 <| .step _ step41 <| .step _ step42 <| .leaf (Or.inl end4))
    (.step _ step43 <| .step _ step44 <| .step _ step45 <| .step _ step46 <| .step _ step47 <| .step _ step48 <| .step _ step49 <| .step _ step50 <| .leaf (Or.inl end5)))
   (.step _ step51 <| .split 31 (0)
    (.step _ step52 <| .step _ step53 <| .step _ step54 <| .step _ step55 <| .step _ step56 <| .step _ step57 <| .step _ step58 <| .leaf (Or.inl end6))
    (.step _ step59 <| .step _ step60 <| .step _ step61 <| .step _ step62 <| .step _ step63 <| .leaf (Or.inl end7))))
theorem wide2 : ok2 21 inst acute = true := by decide +kernel
theorem wide3 : ok3 21 inst acute = true := by decide +kernel
theorem places : placesOk 21 Reg0.edges inst.E = true := by decide +kernel
theorem start : rgOkA inst 1000000 846043765504475 (10 ^ 15) (mkReg L21.edges bnd) (reps Reg0.edges) state0 = true := by decide +kernel
theorem inn : rgInA inst 1000000 846043765504475 (10 ^ 15) (mkReg L21.edges bnd) = true := by decide +kernel
end RegG0

set_option maxHeartbeats 4000000 in
theorem IsX.RegG0 {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : Goes h42 c X 1000000 faces (mkReg L21.edges Reg0.bnd) :=
  goes_ref (D := Reg0.inst) r rfl RegG0.wide2 RegG0.wide3 (by decide +kernel) RegG0.places (by norm_num) RegG0.inn RegG0.start (by norm_num) RegG0.tree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    r.local_unique (by norm_num) (fun B hB => by simp [RegG0.kids] at hB)
end L21
#print axioms L21.IsX.RegG0
