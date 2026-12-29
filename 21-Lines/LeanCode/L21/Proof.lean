import L21.Final
import L21.Search

/-! # 21 lines: the theorem without hypotheses

`search`: the triangulation of 21 lines with coherence at most `c0` is one of 766 maps. `lines21_of_maps`: 759 of them have no realization, and every realization of the other seven with coherence at most
that of the best configuration is congruent to it. -/

noncomputable section
namespace L21
/-- **The best packing of 21 lines in space and its uniqueness.** -/
theorem lines21 : Lines21 := lines21_of_maps search
end L21
end
#print axioms L21.lines21
