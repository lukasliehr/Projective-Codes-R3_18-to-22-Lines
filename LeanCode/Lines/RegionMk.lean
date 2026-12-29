import Lines.RegionTree

/-! # Regions from lists of numbers -/

namespace Lines.LocK

/-- the region with the bounds `b` for the edges `E`; the list `E` contains one edge of each antipodal pair in the order of `b`, then the antipodes in the same order -/
def mkReg {N : ℕ} (E : List (Fin N × Fin N)) (b : List (ℤ × Option ℕ)) : List (Rg N) := (E.zip (b ++ b)).map fun x => ⟨x.1.1, x.1.2, x.2.1, x.2.2.isSome, x.2.2.getD 0⟩

end Lines.LocK
