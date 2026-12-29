import L18.EssK
import L18.LB32x32

/-! # 18 lines: the tests of the certificate `L18/EssK` in the kernel -/

set_option maxRecDepth 100000
-- one theorem after the other
set_option Elab.async false
noncomputable section
namespace L18.EssR
open Lines.Low3 Lines.Ess3
theorem form_ok : form six data = true := by decide +kernel
theorem labs : labOK data degs = true := by decide +kernel
theorem stars : data.lb.all (starOK six lam m) = true := by decide +kernel
theorem t0 : tiles LB32x32.L data six 0 = true := by decide +kernel
theorem t1 : tiles LB32x32.L data six 1 = true := by decide +kernel
theorem t2 : tiles LB32x32.L data six 2 = true := by decide +kernel
theorem t3 : tiles LB32x32.L data six 3 = true := by decide +kernel
theorem t4 : tiles LB32x32.L data six 4 = true := by decide +kernel
theorem t5 : tiles LB32x32.L data six 5 = true := by decide +kernel
theorem t6 : tiles LB32x32.L data six 6 = true := by decide +kernel
theorem ok (i : Nat) (h : i < data.lb.length) : tiles LB32x32.L data six i = true :=
  match i, (show i < 7 from h) with
  | 0, _ => t0
  | 1, _ => t1
  | 2, _ => t2
  | 3, _ => t3
  | 4, _ => t4
  | 5, _ => t5
  | 6, _ => t6
  | i + 7, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 7 i))
end L18.EssR
end
