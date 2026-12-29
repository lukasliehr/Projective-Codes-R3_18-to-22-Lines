import L20.F4Z0
import L20.F4Z1
import L20.F4Z2

/-! # 20 lines: in the end boxes of the flipped map 4 there is only the best configuration

Base: L20/F4ZB.lean, the boxes: L20/F4Z0.lean to L20/F4Z2.lean. -/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
noncomputable section
namespace L20.F4T
open Tammes Tammes.CertK Lines Lines.Pair Lines.LocK Lines.TriS
variable {c : ℝ} {X : Fin 20 → V}
/-- the boxes -/
def bnds : List (List (ℤ × Option ℕ)) := (bnds0 ++ (bnds1 ++ bnds2))
def cells : List (List (Rg 40)) := bnds.map (mkReg VF4.edges)
theorem best (r : IsX c X) : ∀ B ∈ cells, GoesC h40 c X 1000000 (full h40 (triQ 40 20 F0)) B := fun B hB => by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
  exact ((List.forall_mem_append.mpr ⟨best0 r, (List.forall_mem_append.mpr ⟨best1 r, best2 r⟩)⟩) : ∀ b ∈ bnds, GoesC h40 c X 1000000 M (mkReg VF4.edges b)) b hb
end L20.F4T
#print axioms L20.F4T.best
