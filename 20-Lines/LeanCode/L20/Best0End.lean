import Lines.Cert18PartsS
import L20.CTab
import L20.GenL
import L20.Best0E0
import L20.Best0E1
import L20.Best0E2
import L20.CBest0
import L20.CBest0_1
import L20.CBest0_2
import L20.CBest0_3
import L20.CBest0_4
import L20.CBest0_5
import L20.CBest0_6
import L20.CBest0_7
import L20.CBest0_8
import L20.CBest0_9
import L20.CBest0_10
import L20.CBest0_11
import L20.CBest0_12
import L20.CBest0_13
import L20.CBest0_14
import L20.CBest0_15
import L20.CBest0_16
import L20.CBest0_17
import L20.CBest0_18
import L20.CBest0_19
import L20.CBest0_20
import L20.CBest0_21
import L20.CBest0_22
import L20.CBest0_23
import L20.CBest0_24

/-! # 20 lines: every realization of the triangulation of the best configuration is congruent to it

The tree of boxes in L20/CBest0.lean and L20/CBest0_1.lean to L20/CBest0_24.lean leads from the whole space to 114 boxes. In each of them there is only the best configuration (L20/Best0A.lean). -/

set_option maxRecDepth 100000
noncomputable section
namespace L20.Best0End
open Tammes Lines Lines.Pair Lines.LocK
/-- the last boxes of the tree -/
def Es : List ℕ := Es0 ++ (Es1 ++ (Es2 ++ []))
theorem iso0 : isoQ 20 CBest0.p0.c.M.F GenL.win0 108873724432616589554458274966207996112469623040 108873724432616589554458274966207996112469623040 = true := by decide +kernel
theorem ends_ok : cellsC 20 CBest0.p0.c.M.EL D Best0.cells 1000000 841442768 1000000000 Es = true := app ok0 (app ok1 (app ok2 rfl))

/-- **Every realization of the triangulation is congruent to the best configuration `X`.** -/
theorem fin (c : ℝ) (X : Fin 20 → V) (r : IsX c X) : SEndL hN c0 c (full hN (triQ 40 20 GenL.win0)) fun Y => CongruentL Y X := by
  have q := CertP.joinS (n := 20) hN CBest0.p0 CQ_eq (by unfold c0; norm_num) c0_lt_one (by unfold c0; norm_num) tabs_good (Es := Es) 168 (
    .cons CBest0_20.ch1_0 <|
    .cons CBest0_5.ch1_0 <|
    .cons CBest0_7.ch1_0 <|
    .cons CBest0_1.ch0_0 <|
    .cons CBest0_23.ch0_0 <|
    .cons CBest0_21.ch1_0 <|
    .cons CBest0_18.ch1_0 <|
    .cons CBest0_2.ch1_0 <|
    .cons CBest0_9.ch1_0 <|
    .cons CBest0_20.ch0_0 <|
    .cons CBest0_15.ch0_0 <|
    .cons CBest0_2.ch0_0 <|
    .cons CBest0_21.ch0_0 <|
    .cons CBest0_9.ch2_0 <|
    .cons CBest0_22.ch0_0 <|
    .cons CBest0_14.ch0_0 <|
    .cons CBest0_12.ch0_0 <|
    .cons CBest0_11.ch1_0 <|
    .cons CBest0_19.ch0_0 <|
    .cons CBest0_3.ch0_0 <|
    .cons CBest0_19.ch1_0 <|
    .cons CBest0_4.ch0_0 <|
    .cons CBest0_5.ch0_0 <|
    .cons CBest0_6.ch0_0 <|
    .cons CBest0_16.ch1_0 <|
    .cons CBest0_6.ch1_0 <|
    .cons CBest0_10.ch1_0 <|
    .cons CBest0_10.ch2_0 <|
    .cons CBest0_4.ch1_0 <|
    .cons CBest0_15.ch1_0 <|
    .cons CBest0_14.ch1_0 <|
    .cons CBest0_8.ch2_0 <|
    .cons CBest0_7.ch0_0 <|
    .cons CBest0_8.ch0_0 <|
    .cons CBest0_22.ch1_0 <|
    .cons CBest0_23.ch1_0 <|
    .cons CBest0_16.ch0_0 <|
    .cons CBest0_7.ch2_0 <|
    .cons CBest0_17.ch1_0 <|
    .cons CBest0_11.ch0_0 <|
    .cons CBest0_6.ch2_0 <|
    .cons CBest0_1.ch1_0 <|
    .cons CBest0_9.ch0_0 <|
    .cons CBest0_5.ch2_0 <|
    .cons CBest0_13.ch0_0 <|
    .cons CBest0_18.ch0_0 <|
    .cons CBest0_8.ch1_0 <|
    .cons CBest0_12.ch1_0 <|
    .cons CBest0_3.ch1_0 <|
    .cons CBest0_17.ch0_0 <|
    .cons CBest0_24.ch1_0 <|
    .cons CBest0_24.ch0_0 <|
    .cons CBest0_10.ch0_0 <|
    .cons CBest0_13.ch1_0 <|
    .nil)
    (by decide +kernel)
  exact ends_cellsC hN c0_nonneg c0_lt_one q.1 q.2 iso0 iso ends_ok (by unfold c0; norm_num) (Best0.c_lo r) ((Best0.c_hi r).trans (by unfold c0; norm_num)) (Best0.best r)
end L20.Best0End
#print axioms L20.Best0End.fin
