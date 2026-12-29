module
public import Lines.PriceK
public import Lines.SrchWordK

/-! # The stars of a line of degree `r` that fit a list of degrees, Init only

A star is a word of `r` letters, 4 bits each, the first letter is the highest. `R`: the stars in the order of their numbers, 40 bits each, 500 in one entry, `N` of them. `go` walks once through the words whose letters fit into one of
the lists `qs` (without the line of degree `r` itself), in the order of their numbers. A beginning of a word is given up if one of its ends is less than its beginning of the same length (`cutK`): then a rotation of
the word is smaller. A complete word is the next entry of `R`, or a rotation of the word or of its reflection is smaller. The lists that still fit are the bits of `A`; a letter `x.1` has the fields `x.2` of `L` bits:
the field `k` holds the lists with more than `k` lines of this degree. A result above `N`: a star is missing. `sameK`: the numbers `R` (one entry) are the words of a list. -/

@[expose] public noncomputable section
namespace Lines.Count.Neck
open Tammes.FaceK (force and2)
open Lines.Price (dgr cnt)
open Lines.Gen (less orB valK lenK allK)
set_option linter.unusedVariables false

/-- the lists with the property `f`, one bit for each -/
def bits (f : Nat → Bool) (qs : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun q _ ih => Nat.add (Bool.rec (motive := fun _ => Nat) 0 1 (f q)) (Nat.mul 2 ih)) qs
/-- `m` fields for the letter number `i` -/
def tab (r dg L : Nat) (qs : List Nat) (i m : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.lor ih (Nat.shiftLeft (bits (fun q => Nat.blt (Nat.add k (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq (dgr dg i) r))) (cnt q i)) qs) (Nat.mul L k))) m
def lets (r dg L : Nat) (qs : List Nat) (c : Nat) : List (Nat × Nat) → List (Nat × Nat) :=
  Nat.rec (motive := fun _ => List (Nat × Nat) → List (Nat × Nat)) (fun l => l) (fun i ih l => force (dgr dg i) fun a => force (tab r dg L qs i r) fun t => ih ((a, t) :: l)) c
def back (p : List (Nat × Nat)) : List (Nat × Nat) → List (Nat × Nat) :=
  List.rec (motive := fun _ => List (Nat × Nat) → List (Nat × Nat)) (fun s => s) (fun x _ ih s => ih (x :: s)) p
/-- an end of the word `w` is less than the beginning of the same length; `h`: the word without some last letters, `p`: 16 to the number of the other letters -/
def cutK (w n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false) (fun _ ih h p => force (Nat.div h 16) fun h => force (Nat.div p 16) fun p => orB (Nat.blt (Nat.mod w p) h) (ih h p)) n
/-- the star number `j` -/
def nth (l : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun x _ ih k => Nat.rec (motive := fun _ => Nat) x (fun k _ => ih k) k) l
def wd (R : List Nat) (j : Nat) : Nat := force (Nat.div j 500) fun k => Nat.mod (Nat.shiftRight (nth R k) (Nat.mul 40 (Nat.mod j 500))) 1099511627776
def leafN (N : Nat) (R : List Nat) (p r w v j : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (Nat.add N 1) j (less p w r w v)) (Nat.add j 1) (Nat.beq (wd R j) w)
/-- the words that begin with the word `w` (`P`: 16 to the number of the letters behind it) are not in the window from `lo` to `hi` -/
def outK (lo hi P w : Nat) : Bool := orB (Nat.ble hi (Nat.mul w P)) (Nat.ble (Nat.mul (Nat.add w 1) P) lo)
/-- the letters `l` for the next place, the number `m` of the word; `k`: the walk with the new letter -/
def row (L lo hi P m A w v q q' : Nat) (k : Nat → Nat → Nat → List (Nat × Nat) → Nat → Nat) (l : List (Nat × Nat)) : List (Nat × Nat) → Nat → Nat :=
  List.rec (motive := fun _ => List (Nat × Nat) → Nat → Nat) (fun _ j => j)
    (fun x l ih p j => force (Nat.land A x.2) fun B => Bool.rec (motive := fun _ => Nat)
      (force (Nat.add (Nat.mul 16 w) x.1) fun w' => Bool.rec (motive := fun _ => Nat)
        (force (Nat.add (Nat.mul x.1 q) v) fun v' => force (Nat.shiftRight x.2 L) fun t => force (k B w' v' (back p ((x.1, t) :: l)) j) fun j => ih (x :: p) j)
        (ih (x :: p) j) (orB (outK lo hi P w') (cutK w' m w' q')))
      (ih (x :: p) j) (Nat.beq B 0)) l
/-- `n` more letters after the word `w`; `v`: the reflected word, `q`: 16 to the number of its letters, `j`: the number of the next star -/
def go (L lo hi N : Nat) (R : List Nat) (p r n : Nat) : Nat → Nat → Nat → Nat → List (Nat × Nat) → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List (Nat × Nat) → Nat → Nat) (fun _ w v _ _ j => leafN N R p r w v j)
    (fun n ih A w v q l j => force (Nat.mul 16 q) fun q' => force (Nat.sub r n) fun m => force (Nat.pow 16 n) fun P => row L lo hi P m A w v q q' (fun B w v l j => ih B w v q' l j) l [] j) n
def lenN (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.add ih 1) l
def allN (l : List Nat) (f : Nat → Bool) : Bool := List.rec (motive := fun _ => Bool) true (fun q _ ih => and2 (f q) ih) l
/-- **The test**: every list has a line of degree `r` (letter number `i`), and every star of such a line, as a number from `lo` to `hi`, is one of the `N` stars `R` or not the least of its rotations and reflections; the first star of the window should have the number `j` -/
def neckOK (i r c dg : Nat) (qs R : List Nat) (N lo hi j : Nat) : Bool :=
  and2 (Nat.blt 0 r) (and2 (Nat.blt i c) (and2 (Nat.beq (dgr dg i) r) (and2 (allN qs fun q => Nat.blt 0 (cnt q i))
    (force (lenN qs) fun L => force (Nat.pow 16 (Nat.sub r 1)) fun p => Nat.ble (go L lo hi N R p r r (Nat.sub (Nat.shiftLeft 1 L) 1) 0 0 1 (lets r dg L qs c []) j) N))))
/-- the words `Ws` have `r` letters below 16, and their numbers are the lowest entries of `R`; what is left of `R` goes to `k` -/
def sameK (r : Nat) (Ws : List (List Nat)) (k : Nat → Bool) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) k (fun w _ ih R => and2 (Nat.beq (Nat.mod R 1099511627776) (valK w 0)) (and2 (Nat.beq (lenK w) r) (and2 (allK w fun a => Nat.blt a 16) (force (Nat.shiftRight R 40) ih)))) Ws
end Lines.Count.Neck
end
