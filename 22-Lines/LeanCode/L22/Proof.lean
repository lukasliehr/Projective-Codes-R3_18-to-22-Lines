import L22.Final
import L22.Out5
import L22.RegEnd

/-! # 22 lines: the theorem without hypotheses

`search'`: the triangulation of 22 lines with coherence at most `c0` is one of 14 maps. `out5`: 13 of them have no realization. `RegEnd.fin`: every realization of the last map with
coherence at most that of the best configuration is congruent to it. -/

noncomputable section
namespace L22
/-- **The best packing of 22 lines in space and its uniqueness.** -/
theorem lines22 : Lines22 := lines22_of_end out5 RegEnd.fin
end L22
end
#print axioms L22.lines22
