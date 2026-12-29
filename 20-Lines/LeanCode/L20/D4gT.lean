import L20.D4gK0
import L20.D4gK1
import L20.D4gK2
import L20.D4gK3
import L20.D4gK
import Lines.FamRT
import Lines.FamRF

/-! # 20 lines, family 4g: a unit that was tested in a round holds for the whole family, because the dictionaries agree below its root star; Init only -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace L20.D4g
open Lines.Gen
attribute [local irreducible] FamD.UnR FamD.UnF FamD.dc
variable {r P k M len E : Nat} {cs : List Cut} {t : List Nat} {A : Ag}
theorem a0 : FamD.agree D4gr0.F F 53 = true := by decide +kernel
theorem tr0 (h : r ≤ 53) (u : D4gr0.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4gr0.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a0 h) u
theorem trF0 (q : Fast) (h : r ≤ 53) (u : D4gr0.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr0 h (q u)
theorem a1 : FamD.agree D4gr1.F F 53 = true := by decide +kernel
theorem tr1 (h : r ≤ 53) (u : D4gr1.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4gr1.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a1 h) u
theorem trF1 (q : Fast) (h : r ≤ 53) (u : D4gr1.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr1 h (q u)
theorem a2 : FamD.agree D4gr2.F F 53 = true := by decide +kernel
theorem tr2 (h : r ≤ 53) (u : D4gr2.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4gr2.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a2 h) u
theorem trF2 (q : Fast) (h : r ≤ 53) (u : D4gr2.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr2 h (q u)
theorem a3 : FamD.agree D4gr3.F F 53 = true := by decide +kernel
theorem tr3 (h : r ≤ 53) (u : D4gr3.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4gr3.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a3 h) u
theorem trF3 (q : Fast) (h : r ≤ 53) (u : D4gr3.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr3 h (q u)
end L20.D4g
#print axioms L20.D4g.tr0
