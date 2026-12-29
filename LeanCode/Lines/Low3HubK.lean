module
public import Lines.Low3K

/-! # Codes of the edges at two antipodal vertices of degree 3: Init only

Classes: 0 the two vertices of degree 3, 1 their neighbours (6), 2 the tips behind the six rim edges, 3 all others. Codes (kind = code / 2): 0 edges at class 0; 2 rim edge, the tile on the left is at class 0,
3 the tile on the left is at the tip; 4 edge between class 1 and its tip, the tile at the rim is on the left, 5 on the right; 6 all other edges. -/

@[expose] public noncomputable section
namespace Lines.Low3

def hcod (a b : Nat) : List Nat :=
  bif Nat.beq a 0 then (bif Nat.beq b 1 then [0] else []) else bif Nat.beq b 0 then (bif Nat.beq a 1 then [0] else [])
  else bif Nat.beq a 1 then (bif Nat.beq b 1 then [2, 3] else bif Nat.beq b 2 then [4, 5, 6] else [6])
  else bif Nat.beq b 1 then (bif Nat.beq a 2 then [4, 5, 6] else [6]) else [6]
def hcnt (c : Nat) : List Nat := bif Nat.beq c 1 then [1, 2, 2] else bif Nat.beq c 2 then [0, 0, 2] else []
/-- the tiles: `0 + 0 + 2` at class 0, `3 + 4 + 4` behind a rim edge, all others with the codes 5 and 6 -/
def hub : Sys := ⟨hcod, [1, 0, 10, 100, 1000, 0, 0, 0], [0, 12, 2100], hcnt, fun k => Nat.beq k 0 || Nat.beq k 3⟩
def hdegs : List (Nat × Nat × Nat) := [(0, 3, 3), (1, 5, 11), (2, 3, 11), (3, 3, 11)]

end Lines.Low3
