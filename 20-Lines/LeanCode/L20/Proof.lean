import L20.Final
import L20.Search

/-! # 20 lines: the theorem without hypotheses

`search`: the triangulation of 20 lines with coherence at most `c0` is one of 5081 maps. `lines20_of_maps`: all of them but seven have no realization, and every realization of the seven with coherence at most
that of the best configuration is congruent to it. -/

noncomputable section
namespace L20
open Lines Lines.Pair
/-- **The best packing of 20 lines in space and its uniqueness.** -/
theorem lines20 : Lines20 := lines20_of_maps search
end L20
end
#print axioms L20.lines20
