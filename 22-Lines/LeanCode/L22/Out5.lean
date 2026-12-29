import Lines.OutCover18
import L22.GenL
import L22.COut
import L22.COut2
import L22.NoneFOut

/-! # 22 lines: all maps of the search except that of the best configuration are excluded

`d..`: a set of certificates, as a bit mask for the numbers in `GenL.left5`. `NoneFOut`: the map with 61 end boxes closed by triangle rows and convexity cuts. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L22
open Tammes Lines Lines.Pair
namespace Out5
theorem d0 : Done hN c0 GenL.left5 7931 := Done.pick (A := COut.left) COut.all (by decide +kernel)
theorem d1 : Done hN c0 GenL.left5 256 := Done.pick (A := COut2.left) COut2.all (by decide +kernel)
theorem d2 : Done hN c0 GenL.left5 4 := Done.pick (A := NoneFOut.one) NoneFOut.all (by decide +kernel)
end Out5
open Out5 in
/-- **No 22 lines with coherence at most `c0` have one of the triangulations `GenL.left5`.** -/
theorem out5 : ∀ F ∈ GenL.left5, SOutL hN c0 (mapL hN F) := Done.all (k := 13) ((d0.or d1).or d2) (by decide +kernel) (by decide +kernel)
end L22
#print axioms L22.out5
