import Lines.CertPairPart
import L21.CTab
import L21.F4C
import L21.F4R
import L21.F4R_1
import L21.F4R_2
import L21.F4R_3

/-! # 21 lines: every realization of the triangulation of the flipped map 4 is congruent to the best configuration

The hull of the best configuration has almost flat edges; this triangulation arises when some of them are replaced by the other diagonal of their quadrilateral. The tree of boxes in L21/F4R.lean and
L21/F4R_1.lean to L21/F4R_3.lean leads from the whole space to 2 boxes. In each of them there is only the best configuration (L21/F4C.lean). -/

set_option maxRecDepth 100000
noncomputable section
namespace L21.F4End
open Tammes Lines Lines.Pair Lines.LocK
/-- the triangulation in the labels of the certificates -/
def G : ℕ := 0x8a72674c94d42697882a121f3073201d39c69dc19c2862a61a388588914974568e10e3c43e61262842881086845130d31831a60e63c33e50d8a42a4808884284b08b40241808d4814870478015a20228c08e402440040b00b580
/-- the renumberings from the labels of the tree to those of `L21.VF4.half`, and back -/
def D : List (ℕ × ℕ) := [(29338906471050674953628154929291868389231120482560, 29338906471050674953628154929291868389231120482560)]
/-- the last boxes of the tree -/
def Es : List ℕ := [1121529744326914971721914873084411103951673123515290330315059756869315981344731087679990325675063239887004193386941639997312499178421401674502970294153027511205405254454226588368435583075983537007762425627431702937451564479129704276810139634642112072061609789495197165419110047863458771147557517206436862201376239654621204477558700463347182762274187819119602107675278318894654456728554913578294568008260005559090892006815633745760256, 987837429587436072281428341811014212283380068757877884311158944385506416479901909739764794256625403866642376719604258981461437187321980645755291876499970058633494622338329096681864211514686377993493727080551207127890035895884875195967353534177775722163211182767044035165620785281649266004953659386506738148238135691544755959122863172905943811884025262774370600313000022025438628696078624833977358833076858912398807851395589425389568]
theorem iso0 : isoQ 21 F4R.p0.c.M.F G 14683659635104511292768349778253102815777229373710 4590408921881506618448074257554237737045584314640 = true := by decide +kernel
theorem iso : (D.all fun d => isoQ 21 F4R.p0.c.M.F F4T.F0 d.1 d.2) = true := by decide +kernel
theorem ends_ok : cellsC 21 F4R.p0.c.M.EL D F4T.cells 1000000 846043766 1000000000 Es = true := by decide +kernel

/-- **Every realization of the triangulation is congruent to the best configuration `X`.** -/
theorem fin (c : ℝ) (X : Fin 21 → V) (r : IsX c X) : SEndL hN c0 c (full hN (triQ 42 21 G)) fun Y => CongruentL Y X := by
  have q := CertP.join (n := 21) hN F4R.p0 CQ_eq (by unfold c0; norm_num) c0_lt_one (by unfold c0; norm_num) tabs_good (Es := Es) (
    .cons F4R_1.ch0_0 (by decide +kernel) <|
    .cons F4R_1.ch1_0 (by decide +kernel) <|
    .cons F4R_2.ch0_0 (by decide +kernel) <|
    .cons F4R_2.ch1_0 (by decide +kernel) <|
    .cons F4R_3.ch0_0 (by decide +kernel) <|
    .cons F4R_3.ch1_0 (by decide +kernel) <|
    .cons F4R_3.ch2_0 (by decide +kernel) <|
    .nil)
    (by decide +kernel)
  exact ends_cellsC hN c0_nonneg c0_lt_one q.1 q.2 iso0 iso ends_ok (by unfold c0; norm_num) (F4T.c_lo r) ((F4T.c_hi r).trans (by unfold c0; norm_num)) (F4T.best r)
end L21.F4End
#print axioms L21.F4End.fin
