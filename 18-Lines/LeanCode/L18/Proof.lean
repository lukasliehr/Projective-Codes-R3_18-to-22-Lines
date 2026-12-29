import L18.Search
import L18.Final
import L18.Out5
import L18.Out4
import L18.CBestEnd

/-! # 18 lines: the theorem without hypotheses

`search`: the triangulation of 18 lines with coherence at most `c0` is one of 1,216 maps. `out5`, `out4`: 1,215 of them have no realization. `CBestEnd.fin`: every realization of the last map with
coherence at most that of the best configuration is congruent to it. -/

noncomputable section
namespace L18
/-- **The best packing of 18 lines in space and its uniqueness.** -/
theorem lines18 : Lines18 := lines18_of_reg search out5 out4 CBestEnd.fin
end L18
end
#print axioms L18.lines18
