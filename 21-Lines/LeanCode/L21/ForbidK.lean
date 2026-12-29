import Lines.ForbidK
import L21.LB16x16

/-! # Small forbidden maps for 21 lines: the numbers of the case, Init only -/

noncomputable section
namespace L21.Fb
def starFee (k : Nat) : Nat := bif Nat.beq k 3 then 5245949 else bif Nat.beq k 4 then 3310428 else bif Nat.beq k 5 then 1377050 else bif Nat.beq k 6 then 497264 else bif Nat.beq k 7 then 2411374 else bif Nat.beq k 8 then 4325483 else bif Nat.beq k 9 then 6239811 else bif Nat.beq k 10 then 8154854 else bif Nat.beq k 11 then 10069897 else 0
def pathFee (k : Nat) : Nat := bif Nat.beq k 3 then 6743028 else bif Nat.beq k 4 then 3609778 else bif Nat.beq k 5 then 1202509 else 0
def pr : Rows.Sparse.Prices := ⟨12119000, 2692088, starFee, pathFee⟩
/-- the shared numbers of rows for 21 lines -/
def com (ds : List (Nat × Nat)) (e : Lines.Forbid.Com) : Bool := Lines.Forbid.comOK L21.LB16x16.L ds e
/-- the test of rows for 21 lines -/
def rows (ds : List (Nat × Nat)) (es : List Lines.Forbid.Com) (PT j : Nat) (Ws : List Nat) : Bool := Lines.Forbid.rowsOK L21.LB16x16.L pr 35800 143592 ds es PT j Ws
end L21.Fb
