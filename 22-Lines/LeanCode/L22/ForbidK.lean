import Lines.ForbidK
import L22.LB16x16

/-! # Small forbidden maps for 22 lines: the numbers of the case, Init only -/

noncomputable section
namespace L22.Fb
def starFee (k : Nat) : Nat := bif Nat.beq k 3 then 5260268 else bif Nat.beq k 4 then 3323263 else bif Nat.beq k 5 then 1386899 else bif Nat.beq k 6 then 488247 else bif Nat.beq k 7 then 2404263 else bif Nat.beq k 8 then 4320278 else bif Nat.beq k 9 then 6236365 else bif Nat.beq k 10 then 8152843 else bif Nat.beq k 11 then 10069321 else 0
def pathFee (k : Nat) : Nat := bif Nat.beq k 3 then 6928766 else bif Nat.beq k 4 then 3754848 else bif Nat.beq k 5 then 1320752 else 0
def pr : Rows.Sparse.Prices := ⟨8889000, 2697848, starFee, pathFee⟩
/-- the shared numbers of rows for 22 lines -/
def com (ds : List (Nat × Nat)) (e : Lines.Forbid.Com) : Bool := Lines.Forbid.comOK L22.LB16x16.L ds e
/-- the test of rows for 22 lines -/
def rows (ds : List (Nat × Nat)) (es : List Lines.Forbid.Com) (PT j : Nat) (Ws : List Nat) : Bool := Lines.Forbid.rowsOK L22.LB16x16.L pr 35770 143466 ds es PT j Ws
end L22.Fb
