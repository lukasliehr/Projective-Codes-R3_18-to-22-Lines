import Lines.NoneBest
import L21.Proof
import L21.Statement
import L20.Base
import Tammes.GenPrice

/-! # No 21 lines have coherence at most the threshold of 20 lines

It follows from the theorem for 21 lines: every system of 21 lines with coherence at most that of the best configuration is congruent to it, and the best configuration has 40 pairs with this coherence, which is larger
than the threshold `L20.c0`. So the maps of the best 21 lines need no certificates at the smaller threshold. -/

namespace L20
open Tammes Lines
theorem none21_of_lines (l : L21.Lines21) : SNoneL 21 c0 := by
  obtain ⟨c, X, b, u⟩ := l
  exact SNoneL.of_card (lt_of_lt_of_le (by unfold c0; norm_num) b.lo) b.card (by norm_num) u
/-- **No 21 lines with coherence at most `c0`.** -/
theorem none21 : SNoneL 21 c0 := none21_of_lines L21.lines21
end L20
#print axioms L20.none21
