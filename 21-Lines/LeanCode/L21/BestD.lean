import Lines.CertPairPart
import Lines.TriZip
import L21.CBest
import L21.BestA

/-! # 21 lines: the exits of the tree of rows and the end boxes: the renumberings -/

set_option maxRecDepth 100000
noncomputable section
namespace L21.BestEnd
open Tammes Lines Lines.Pair Lines.LocK
/-- the renumberings from the labels of the tree of rows to those of the trees of states, and back -/
def D : List (ℕ × ℕ) := [(29338906471050674953628154929291868389231120482560, 29338906471050674953628154929291868389231120482560)]
theorem iso : (D.all fun d => isoQ 21 CBest.p0.c.M.F Best.F0 d.1 d.2) = true := by decide +kernel
theorem app {EL D : List (ℕ × ℕ)} {Cs : List (List (Rg 42))} {q : ℕ} {cn cd : ℤ} {A B : List ℕ} (a : cellsC 21 EL D Cs q cn cd A = true) (b : cellsC 21 EL D Cs q cn cd B = true) : cellsC 21 EL D Cs q cn cd (A ++ B) = true := by
  unfold cellsC at *; rw [List.all_append, a, b]; rfl
end L21.BestEnd
