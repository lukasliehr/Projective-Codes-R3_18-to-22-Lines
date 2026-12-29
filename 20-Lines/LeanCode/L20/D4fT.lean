import L20.D4fK0
import L20.D4fK
import Lines.FamRT
import Lines.FamRF

/-! # 20 lines, family 4f: a unit that was tested in a round holds for the whole family, because the dictionaries agree below its root star; Init only -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace L20.D4f
open Lines.Gen
attribute [local irreducible] FamD.UnR FamD.UnF FamD.dc
variable {r P k M len E : Nat} {cs : List Cut} {t : List Nat} {A : Ag}
theorem a0 : FamD.agree D4fr0.F F 55 = true := by decide +kernel
theorem tr0 (h : r ≤ 55) (u : D4fr0.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4fr0.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a0 h) u
theorem trF0 (q : Fast) (h : r ≤ 55) (u : D4fr0.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr0 h (q u)
end L20.D4f
#print axioms L20.D4f.tr0
