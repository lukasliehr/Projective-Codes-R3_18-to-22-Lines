import Lines.ForbidK
import L20.LB16x16

/-! # Small forbidden maps for 20 lines: the numbers of the case, Init only -/

noncomputable section
namespace L20.Fb
def starFee (k : Nat) : Nat := bif Nat.beq k 3 then 5223464 else bif Nat.beq k 4 then 3291274 else bif Nat.beq k 5 then 1361305 else bif Nat.beq k 6 then 511933 else bif Nat.beq k 7 then 2423715 else bif Nat.beq k 8 then 4335497 else bif Nat.beq k 9 then 6247280 else bif Nat.beq k 10 then 8159062 else bif Nat.beq k 11 then 10071146 else 0
def pathFee (k : Nat) : Nat := bif Nat.beq k 3 then 6460306 else bif Nat.beq k 4 then 3388958 else bif Nat.beq k 5 then 1022525 else 0
def pr : Rows.Sparse.Prices := ⟨13891000, 2682886, starFee, pathFee⟩
/-- the shared numbers of rows for 20 lines -/
def com (ds : List (Nat × Nat)) (e : Lines.Forbid.Com) : Bool := Lines.Forbid.comOK L20.LB16x16.L ds e
/-- the test of rows for 20 lines -/
def rows (ds : List (Nat × Nat)) (es : List Lines.Forbid.Com) (PT j : Nat) (Ws : List Nat) : Bool := Lines.Forbid.rowsOK L20.LB16x16.L pr 35846 143794 ds es PT j Ws
end L20.Fb
