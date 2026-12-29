import Lines.Cert18Parts
import Lines.Cert18Pair
import L20.CTab
import L20.F5C
import L20.F5R
import L20.F5R_1
import L20.F5R_2
import L20.F5R_3
import L20.F5R_4
import L20.F5R_5
import L20.F5R_6
import L20.F5R_7
import L20.F5R_8
import L20.F5R_9
import L20.F5R_10
import L20.F5R_11
import L20.F5R_12
import L20.F5R_13
import L20.F5R_14
import L20.F5R_15
import L20.F5R_16

/-! # 20 lines: every realization of the triangulation of the flipped map 5 is congruent to the best configuration

The hull of the best configuration has almost flat edges; this triangulation arises when some of them are replaced by the other diagonal of their quadrilateral. The tree of boxes in L20/F5R.lean and
L20/F5R_1.lean to L20/F5R_16.lean leads from the whole space to 5 boxes. In each of them there is only the best configuration (L20/F5C.lean). -/

set_option maxRecDepth 100000
noncomputable section
namespace L20.F5End
open Tammes Lines Lines.Pair Lines.LocK
/-- the triangulation in the labels of the certificates -/
def G : ℕ := 0x9903cf40d8212e18cb42624b8c89e01e02c72c81c82872a21d274674e18e6c66d319344695a15a98598f14f70594510570471e10478378e0ce7430dd09d9029210914c14cc04c3413560559409440040c00c2002540
/-- the renumberings from the labels of the tree to those of `L20.VF5.half`, and back -/
def D : List (ℕ × ℕ) := [(108873724432616589554458274966207996112469623040, 108873724432616589554458274966207996112469623040)]
/-- the last boxes of the tree -/
def Es : List ℕ := [512733570356061157298226088283583751438493593632433024850909905581852589792429471677246085872560226628968930132259980201654248481844428662386081257044848681784399807446088210443261092869015403348776539193056623824156560170286431496097507822757525283715828348853312194950767145926496958936604076497688318167190425254405774264297781666264053994616270138727965361299450762856348178388621269748225725963227123085312, 503296749762145115003569696515531371625956908520726692014124077543593242390419953234878978991207878759146040725414264420245998034026005661729086258087259213317912944512647007519537499669677463825548491152808444018612067749662544856618415224431125843070642488405778988317810516409933209919439896635353765801718638414573930247266602709251249921285264691391933835201997590950617669351186998278375661345678836928512, 559917644170538618561161440235664004692040507487181030484709076977366174794968247704700024144512754410788308079306265262368082578327469743194949461567662437972730111625515365153324600362359740597373628000459571209316791830501945554816387773073723742000933313987889612099771495063764920787848870077226822476733270354930100477023822933508029809879006431896767275740482619344943346835459158134844414508812085739520, 432520672367246653678807363618122452091274982148485400847242634240789753459682817285464502638095093161642491985712131703352297359526607845479837614801526286583135711202948705217133885852050921632857070932095481467675230669456484971331338032040641626227017047661285225077502680029729075436600547593336335608753615627410474998118098409198286676694442196634968270641666499583746796323940444239565459328364964921344, 787973968926140775206004161430297630925668768127700628994393490070951794233694154114529152387874876759760061202994217657048562701273452161597888243997141207492956186975405841359011915884862870280268557592303603916006604053411826779970357896771961201256917094601262508320134038362878562386573759062479585448534671208384768970582621499232703659235746892632149046757483278084521243102119002053106958276434307686400]
theorem iso0 : isoQ 20 F5R.p0.c.M.F G 23394271522122565218894606981260953307696008715 29304584246010668609523059421023501681705949215 = true := by decide +kernel
theorem iso : (D.all fun d => isoQ 20 F5R.p0.c.M.F F5T.F0 d.1 d.2) = true := by decide +kernel
/-- the box (number in `cells`) and the renumbering (number in `D`) of every exit -/
def Ix : List (ℕ × ℕ) := [(4, 0), (3, 0), (2, 0), (1, 0), (0, 0)]
theorem ends_ok : cellsC 20 F5R.p0.c.M.EL D F5T.cells 1000000 841442768 1000000000 Es = true := pairQ_sound (Ix := Ix) (by decide +kernel)

/-- **Every realization of the triangulation is congruent to the best configuration `X`.** -/
theorem fin (c : ℝ) (X : Fin 20 → V) (r : IsX c X) : SEndL hN c0 c (full hN (triQ 40 20 G)) fun Y => CongruentL Y X := by
  have q := CertP.joinT (n := 20) hN F5R.p0 CQ_eq (by unfold c0; norm_num) c0_lt_one (by unfold c0; norm_num) tabs_good (Es := Es) (
    .cons F5R_4.ch1_0 (by decide +kernel) <|
    .cons F5R_1.ch1_0 (by decide +kernel) <|
    .cons F5R_12.ch1_0 (by decide +kernel) <|
    .cons F5R_13.ch2_0 (by decide +kernel) <|
    .cons F5R_8.ch1_0 (by decide +kernel) <|
    .cons F5R_5.ch0_0 (by decide +kernel) <|
    .cons F5R_14.ch1_0 (by decide +kernel) <|
    .cons F5R_14.ch2_0 (by decide +kernel) <|
    .cons F5R_8.ch0_0 (by decide +kernel) <|
    .cons F5R_15.ch0_0 (by decide +kernel) <|
    .cons F5R_12.ch2_0 (by decide +kernel) <|
    .cons F5R_13.ch0_0 (by decide +kernel) <|
    .cons F5R_3.ch1_0 (by decide +kernel) <|
    .cons F5R_6.ch0_0 (by decide +kernel) <|
    .cons F5R_5.ch1_0 (by decide +kernel) <|
    .cons F5R_13.ch1_0 (by decide +kernel) <|
    .cons F5R_7.ch0_0 (by decide +kernel) <|
    .cons F5R_16.ch1_0 (by decide +kernel) <|
    .cons F5R_1.ch0_0 (by decide +kernel) <|
    .cons F5R_11.ch0_0 (by decide +kernel) <|
    .cons F5R_7.ch1_0 (by decide +kernel) <|
    .cons F5R_16.ch2_0 (by decide +kernel) <|
    .cons F5R_9.ch0_0 (by decide +kernel) <|
    .cons F5R_14.ch0_0 (by decide +kernel) <|
    .cons F5R_9.ch1_0 (by decide +kernel) <|
    .cons F5R_2.ch1_0 (by decide +kernel) <|
    .cons F5R_2.ch0_0 (by decide +kernel) <|
    .cons F5R_3.ch0_0 (by decide +kernel) <|
    .cons F5R_10.ch1_0 (by decide +kernel) <|
    .cons F5R_6.ch1_0 (by decide +kernel) <|
    .cons F5R_15.ch1_0 (by decide +kernel) <|
    .cons F5R_4.ch0_0 (by decide +kernel) <|
    .cons F5R_15.ch2_0 (by decide +kernel) <|
    .cons F5R_11.ch1_0 (by decide +kernel) <|
    .cons F5R_16.ch0_0 (by decide +kernel) <|
    .cons F5R_12.ch0_0 (by decide +kernel) <|
    .cons F5R_10.ch0_0 (by decide +kernel) <|
    .nil)
    (by decide +kernel)
  exact ends_cellsC hN c0_nonneg c0_lt_one q.1 q.2 iso0 iso ends_ok (by unfold c0; norm_num) (F5T.c_lo r) ((F5T.c_hi r).trans (by unfold c0; norm_num)) (F5T.best r)
end L20.F5End
#print axioms L20.F5End.fin
