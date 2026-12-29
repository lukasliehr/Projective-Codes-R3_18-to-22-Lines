import Lines.ForbidK
import L18.LB16x16

/-! # Small forbidden maps for 18 lines: the numbers of the case, Init only -/

noncomputable section
namespace L18.Fb
def starFee (k : Nat) : Nat := bif Nat.beq k 3 then 5142124 else bif Nat.beq k 4 then 3223157 else bif Nat.beq k 5 then 1304682 else bif Nat.beq k 6 then 563352 else bif Nat.beq k 7 then 2465296 else bif Nat.beq k 8 then 4367241 else bif Nat.beq k 9 then 6269185 else bif Nat.beq k 10 then 8171129 else bif Nat.beq k 11 then 10073849 else 0
def pathFee (k : Nat) : Nat := bif Nat.beq k 3 then 5572749 else bif Nat.beq k 4 then 2695733 else bif Nat.beq k 5 then 457497 else 0
def pr : Rows.Sparse.Prices := ⟨12779000, 2650054, starFee, pathFee⟩
/-- the shared numbers of rows for 18 lines -/
def com (ds : List (Nat × Nat)) (e : Lines.Forbid.Com) : Bool := Lines.Forbid.comOK L18.LB16x16.L ds e
/-- the test of rows for 18 lines -/
def rows (ds : List (Nat × Nat)) (es : List Lines.Forbid.Com) (PT j : Nat) (Ws : List Nat) : Bool := Lines.Forbid.rowsOK L18.LB16x16.L pr 36017 144524 ds es PT j Ws
end L18.Fb
