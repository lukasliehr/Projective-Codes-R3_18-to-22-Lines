import Lines.CertPairPart
import L21.CTab
import L21.F6C
import L21.F6R
import L21.F6R_1
import L21.F6R_2
import L21.F6R_3
import L21.F6R_4
import L21.F6R_5
import L21.F6R_6
import L21.F6R_7

/-! # 21 lines: every realization of the triangulation of the flipped map 6 is congruent to the best configuration

The hull of the best configuration has almost flat edges; this triangulation arises when some of them are replaced by the other diagonal of their quadrilateral. The tree of boxes in L21/F6R.lean and
L21/F6R_1.lean to L21/F6R_7.lean leads from the whole space to 2 boxes. In each of them there is only the best configuration (L21/F6C.lean). -/

set_option maxRecDepth 100000
noncomputable section
namespace L21.F6End
open Tammes Lines Lines.Pair Lines.LocK
/-- the triangulation in the labels of the certificates -/
def G : ℕ := 0xa6736798da4d32190b9252e344a46228b94995324b2487601e030730d1cd7c77dd1d44864a81a87862091496c58ca10a204205110a03a120d24434630ce6026250a590215b05ba41a4c04c3c13d7056680699019380382002580
/-- the renumberings from the labels of the tree to those of `L21.VF6.half`, and back -/
def D : List (ℕ × ℕ) := [(29338906471050674953628154929291868389231120482560, 29338906471050674953628154929291868389231120482560)]
/-- the last boxes of the tree -/
def Es : List ℕ := [928418686786002872999167007188076425570389351899561388747520736900440469272404612912781482397838967924471889159028244689196506434097568592436358990501369376626452632038456154899117689329904684330842674227347333527497273680094999984163419309178186549623233807514816955392145709847972891550092543456118141365521017975997708632042841903947546877872453474082733469703641976105786721480579970874684435808568954231378709836945381367554048, 1010119472747222036266237137812554883158852837646670663823696217137885634092975494832617033005363767260812341735098358561986322766865414049147112610487091412703520624522280607192675493109895331649469797613932605229405401554896303802990495961470417379085327109114368319325995511771326376427636219347518955676679306529201318459272764634107735097423252686447914592882050798005878622807888217446029413499554230779486730410047065463209984]
theorem iso0 : isoQ 21 F6R.p0.c.M.F G 54303967866948429299878875979945522168453386735900 11920640439505229093502246954272566617785339349540 = true := by decide +kernel
theorem iso : (D.all fun d => isoQ 21 F6R.p0.c.M.F F6T.F0 d.1 d.2) = true := by decide +kernel
theorem ends_ok : cellsC 21 F6R.p0.c.M.EL D F6T.cells 1000000 846043766 1000000000 Es = true := by decide +kernel

/-- **Every realization of the triangulation is congruent to the best configuration `X`.** -/
theorem fin (c : ℝ) (X : Fin 21 → V) (r : IsX c X) : SEndL hN c0 c (full hN (triQ 42 21 G)) fun Y => CongruentL Y X := by
  have q := CertP.join (n := 21) hN F6R.p0 CQ_eq (by unfold c0; norm_num) c0_lt_one (by unfold c0; norm_num) tabs_good (Es := Es) (
    .cons F6R_1.ch0_0 (by decide +kernel) <|
    .cons F6R_1.ch1_0 (by decide +kernel) <|
    .cons F6R_2.ch0_0 (by decide +kernel) <|
    .cons F6R_2.ch1_0 (by decide +kernel) <|
    .cons F6R_3.ch0_0 (by decide +kernel) <|
    .cons F6R_3.ch1_0 (by decide +kernel) <|
    .cons F6R_4.ch0_0 (by decide +kernel) <|
    .cons F6R_4.ch1_0 (by decide +kernel) <|
    .cons F6R_5.ch0_0 (by decide +kernel) <|
    .cons F6R_5.ch1_0 (by decide +kernel) <|
    .cons F6R_5.ch2_0 (by decide +kernel) <|
    .cons F6R_6.ch0_0 (by decide +kernel) <|
    .cons F6R_6.ch1_0 (by decide +kernel) <|
    .cons F6R_7.ch0_0 (by decide +kernel) <|
    .cons F6R_7.ch1_0 (by decide +kernel) <|
    .nil)
    (by decide +kernel)
  exact ends_cellsC hN c0_nonneg c0_lt_one q.1 q.2 iso0 iso ends_ok (by unfold c0; norm_num) (F6T.c_lo r) ((F6T.c_hi r).trans (by unfold c0; norm_num)) (F6T.best r)
end L21.F6End
#print axioms L21.F6End.fin
