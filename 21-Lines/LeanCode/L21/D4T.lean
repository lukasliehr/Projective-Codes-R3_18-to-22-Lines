import L21.D4K0
import L21.D4K1
import L21.D4K2
import L21.D4K3
import L21.D4K4
import L21.D4K5
import L21.D4K6
import L21.D4B
import L21.D4K8
import L21.D4K9
import L21.D4K
import Lines.FamRT
import Lines.FamRF

/-! # 21 lines, family 4: a unit that was tested in a round holds for the whole family, because the dictionaries agree below its root star; Init only -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace L21.D4
open Lines.Gen
attribute [local irreducible] FamD.UnR FamD.UnF FamD.dc
variable {r P k M len E : Nat} {cs : List Cut} {t : List Nat} {A : Ag}
theorem a0 : FamD.agree D4r0.F F 154 = true := by decide +kernel
theorem tr0 (h : r ≤ 154) (u : D4r0.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4r0.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a0 h) u
theorem trF0 (q : Fast) (h : r ≤ 154) (u : D4r0.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr0 h (q u)
theorem a1 : FamD.agree D4r1.F F 177 = true := by decide +kernel
theorem tr1 (h : r ≤ 177) (u : D4r1.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4r1.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a1 h) u
theorem trF1 (q : Fast) (h : r ≤ 177) (u : D4r1.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr1 h (q u)
theorem a2 : FamD.agree D4r2.F F 184 = true := by decide +kernel
theorem tr2 (h : r ≤ 184) (u : D4r2.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4r2.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a2 h) u
theorem trF2 (q : Fast) (h : r ≤ 184) (u : D4r2.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr2 h (q u)
theorem a3 : FamD.agree D4r3.F F 187 = true := by decide +kernel
theorem tr3 (h : r ≤ 187) (u : D4r3.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4r3.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a3 h) u
theorem trF3 (q : Fast) (h : r ≤ 187) (u : D4r3.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr3 h (q u)
theorem a4 : FamD.agree D4r4.F F 188 = true := by decide +kernel
theorem tr4 (h : r ≤ 188) (u : D4r4.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4r4.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a4 h) u
theorem trF4 (q : Fast) (h : r ≤ 188) (u : D4r4.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr4 h (q u)
theorem a5 : FamD.agree D4r5.F F 194 = true := by decide +kernel
theorem tr5 (h : r ≤ 194) (u : D4r5.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4r5.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a5 h) u
theorem trF5 (q : Fast) (h : r ≤ 194) (u : D4r5.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr5 h (q u)
theorem a6 : FamD.agree D4r6.F F 194 = true := by decide +kernel
theorem tr6 (h : r ≤ 194) (u : D4r6.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4r6.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a6 h) u
theorem trF6 (q : Fast) (h : r ≤ 194) (u : D4r6.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr6 h (q u)
theorem a8 : FamD.agree D4r8.F F 194 = true := by decide +kernel
theorem tr8 (h : r ≤ 194) (u : D4r8.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4r8.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a8 h) u
theorem trF8 (q : Fast) (h : r ≤ 194) (u : D4r8.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr8 h (q u)
theorem a9 : FamD.agree D4r9.F F 194 = true := by decide +kernel
theorem tr9 (h : r ≤ 194) (u : D4r9.F.UnR r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := FamD.UnR_of (F := D4r9.F) (d := F.dict) (k := F.rk) (FamD.agree_ok a9 h) u
theorem trF9 (q : Fast) (h : r ≤ 194) (u : D4r9.F.UnF r P k M len E cs t A = true) : F.UnR r P k M len E cs t A = true := tr9 h (q u)
end L21.D4
#print axioms L21.D4.tr0
