import L20.LowK
import L20.LB32x32

/-! # 20 lines: the tests of the certificate `L20/LowK` in the kernel -/

set_option maxRecDepth 100000
-- one theorem after the other
set_option Elab.async false
noncomputable section
namespace L20.LowR
open Lines.Low3
theorem form_ok : form hub data = true := by decide +kernel
theorem labs : labOK data hdegs = true := by decide +kernel
theorem stars : data.lb.all (starOK hub lam m) = true := by decide +kernel
theorem t0 : tiles LB32x32.L data hub 0 = true := by decide +kernel
theorem t1 : tiles LB32x32.L data hub 1 = true := by decide +kernel
theorem t2 : tiles LB32x32.L data hub 2 = true := by decide +kernel
theorem t3 : tiles LB32x32.L data hub 3 = true := by decide +kernel
theorem t4 : tiles LB32x32.L data hub 4 = true := by decide +kernel
theorem t5 : tiles LB32x32.L data hub 5 = true := by decide +kernel
theorem t6 : tiles LB32x32.L data hub 6 = true := by decide +kernel
theorem t7 : tiles LB32x32.L data hub 7 = true := by decide +kernel
theorem t8 : tiles LB32x32.L data hub 8 = true := by decide +kernel
theorem ok (i : Nat) (h : i < data.lb.length) : tiles LB32x32.L data hub i = true :=
  match i, (show i < 9 from h) with
  | 0, _ => t0
  | 1, _ => t1
  | 2, _ => t2
  | 3, _ => t3
  | 4, _ => t4
  | 5, _ => t5
  | 6, _ => t6
  | 7, _ => t7
  | 8, _ => t8
  | i + 9, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 9 i))
end L20.LowR
end
