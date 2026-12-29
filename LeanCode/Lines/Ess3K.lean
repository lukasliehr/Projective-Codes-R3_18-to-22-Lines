module
public import Lines.Low3K

/-! # Codes of the edges at a ring of six vertices: Init only

Classes of the vertices: 0 on the ring; 1, 2, 3 outside: corner of one, two, no tiles with two vertices on the ring.
Codes (kind = code / 2): 0, 1 edges of the ring, the outer corner of the tile on the left is in class 1, 2; from the ring to the outside, with the outer end `v`: 2, 3 (`v` in class 1), 4, 5 (`v` in class 2)
if exactly one of the two tiles has two vertices on the ring, even: the tile on the left; 6 if both tiles have; 8 if none has; 10 both ends outside. -/

@[expose] public noncomputable section
namespace Lines.Ess3

def rcod (a b : Nat) : List Nat :=
  bif Nat.beq a 0 then (bif Nat.beq b 0 then [0, 1] else bif Nat.beq b 1 then [2, 3, 8] else bif Nat.beq b 2 then [4, 5, 6] else [8])
  else bif Nat.beq b 0 then (bif Nat.beq a 1 then [2, 3, 8] else bif Nat.beq a 2 then [4, 5, 6] else [8]) else [10]
def rcnt (c : Nat) : List Nat := bif Nat.beq c 0 then [2] else bif Nat.beq c 1 then [0, 2] else bif Nat.beq c 2 then [0, 0, 2, 1] else []
def runs (k : Nat) : Bool := !(Nat.beq k 1 || Nat.beq k 2)
/-- the tiles: ring, ring, outside `0 + 2 + 2` or `1 + 4 + 6`; ring, outside, outside: two of the codes 3, 5, 8; all outside -/
def six : Lines.Low3.Sys := ⟨rcod, [1, 10, 100, 100000, 1000, 100000, 10000, 0, 100000, 0, 0], [0, 201, 11010, 200000], rcnt, runs⟩
/-- the degrees of all classes -/
def degs : List (Nat × Nat × Nat) := [(0, 3, 11), (1, 3, 11), (2, 3, 11), (3, 3, 11)]

end Lines.Ess3
