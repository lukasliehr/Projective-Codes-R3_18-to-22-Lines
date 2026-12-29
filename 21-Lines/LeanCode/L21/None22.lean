import L22.Final
import L21.Low22
import L22.Out5
import L21.Base

/-! # No 22 lines have coherence at most the threshold of 21 lines

The search of 22 lines (threshold `L22.c0 > L21.c0`) leaves 14 maps. `out`: 13 of them are excluded at `L22.c0`; the map of the best 22 lines is excluded at `L21.c0` (`L22.CLow`). -/

namespace L21
open Tammes Lines Lines.Pair
theorem none22_of_out (out : ∀ F ∈ L22.GenL.left5, SOutL L22.hN L22.c0 (mapL L22.hN F)) : SNoneL 22 c0 :=
  L22.none22_of_end L22.CLow.lt.le out (L22.CLow.all _ (List.mem_singleton_self _))
/-- **No 22 lines with coherence at most `c0`.** -/
theorem none22 : SNoneL 22 c0 := none22_of_out L22.out5
end L21
#print axioms L21.none22
