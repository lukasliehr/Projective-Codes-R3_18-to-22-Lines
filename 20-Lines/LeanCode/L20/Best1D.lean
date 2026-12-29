import Lines.CertPairPart
import Lines.TriZip
import L20.CBest1
import L20.Best1A

/-! # 20 lines: the exits of the tree of rows and the end boxes: the renumberings -/

set_option maxRecDepth 100000
noncomputable section
namespace L20.Best1End
open Tammes Lines Lines.Pair Lines.LocK
/-- the renumberings from the labels of the tree of rows to those of the trees of states, and back -/
def D : List (ℕ × ℕ) := [(120246322884492373095848800314618034220608067615, 23463439008093321107793380954599934191466129165)]
theorem iso : (D.all fun d => isoQ 20 CBest1.p0.c.M.F Best1.F0 d.1 d.2) = true := by decide +kernel
theorem app {EL D : List (ℕ × ℕ)} {Cs : List (List (Rg 40))} {q : ℕ} {cn cd : ℤ} {A B : List ℕ} (a : cellsC 20 EL D Cs q cn cd A = true) (b : cellsC 20 EL D Cs q cn cd B = true) : cellsC 20 EL D Cs q cn cd (A ++ B) = true := by
  unfold cellsC at *; rw [List.all_append, a, b]; rfl
end L20.Best1End
