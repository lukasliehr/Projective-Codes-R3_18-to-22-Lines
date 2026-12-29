import L20.D4iK0
import L20.D4iK1
import L20.D4iK2
import L20.D4iK
import Lines.FamRT
import Lines.FamRF

/-! # 20 lines, family 4i: a unit that was tested in a round holds for the whole family, because the dictionaries agree below its root star; Init only -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace L20.D4i
open Lines.Gen
attribute [local irreducible] FamD.UnR FamD.UnF FamD.dc
variable {r P k M len E : Nat} {cs : List Cut} {t : List Nat} {A : Ag}
theorem a0 : FamD.agree D4ir0.F F 0 = true := by decide +kernel
theorem tr0 (h : r ≤ 0) (u : D4ir0.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4ir0.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a0 h) u
theorem trF0 (q : Fast) (h : r ≤ 0) (u : D4ir0.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr0 h (q u)
theorem a1 : FamD.agree D4ir1.F F 1 = true := by decide +kernel
theorem tr1 (h : r ≤ 1) (u : D4ir1.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4ir1.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a1 h) u
theorem trF1 (q : Fast) (h : r ≤ 1) (u : D4ir1.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr1 h (q u)
theorem a2 : FamD.agree D4ir2.F F 2 = true := by decide +kernel
theorem tr2 (h : r ≤ 2) (u : D4ir2.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4ir2.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a2 h) u
theorem trF2 (q : Fast) (h : r ≤ 2) (u : D4ir2.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr2 h (q u)
end L20.D4i
#print axioms L20.D4i.tr0
