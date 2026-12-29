import L18.None19K
import L18.Base
import Lines.TripleEnd

namespace L18
open Lines

theorem none19_upstream : SNoneL 19 (825028 / 1000000) :=
  TriK.no_lines None19.data.dec check19 rfl (by norm_num) (by
    change (119 : ℝ) * (825028 / 1000000)^2 ≤ 81
    norm_num)

theorem none19 : SNoneL 19 c0 := fun X s =>
  none19_upstream X (s.mono (by norm_num [c0]))
end L18
#print axioms L18.none19
