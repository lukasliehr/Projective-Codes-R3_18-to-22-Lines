import Lines.TriCellK
import Lines.TriFlat1

/-! # `walkC` with the flat form of `tri2`  -/

noncomputable section
namespace Lines.TriS
/-- `walkC`, faster in the kernel -/
def walkCF (G : Geo) (tab : List Rf) (qs : List Quad) (regs : List (List Iv)) (t : Nd) (st : List Iv) : Bool := walkW (fun p st k => Cell.run Flat1.tri2VF G tab p st k) qs regs t st
theorem walkCF_eq : walkCF = walkC := by unfold walkCF walkC Stp.runC; rw [Flat1.tri2VF_eq, Flat1.tri2V_eq]
end Lines.TriS
#print axioms Lines.TriS.walkCF_eq
