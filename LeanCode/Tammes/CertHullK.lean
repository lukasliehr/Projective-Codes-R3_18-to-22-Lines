module

public import Tammes.CertKernel
public import Tammes.GenCheck

/-! # Certificates for the hulls of the search, Init only

`conv` turns a hull of the search (`Gen.hullAt`: bytes `8 a`, labels from 1) into the code of `CertKernel` (5 bits per label, labels from 0).
`allH`: every pair (number of the hull, certificate) of the list is accepted. -/

@[expose] public noncomputable section
namespace Tammes.CertK
open FaceK (force and2)
set_option linter.unusedVariables false

def conv (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih F =>
    Nat.add (Nat.add (Nat.sub (Nat.mod (Nat.shiftRight F 3) 32) 1)
      (Nat.add (Nat.mul 32 (Nat.sub (Nat.mod (Nat.shiftRight F 11) 32) 1)) (Nat.mul 1024 (Nat.sub (Nat.mod (Nat.shiftRight F 19) 32) 1))))
      (Nat.mul 32768 (ih (Nat.shiftRight F 24)))) n
/-- the code of the hull with the number `k` -/
def hcode (N HH k : Nat) : Nat := conv (Gen.fc N) (Gen.hullAt (Nat.mul 24 (Gen.fc N)) HH k)
/-- The code of the map is not evaluated in advance: the kernel hashes a literal by its lowest 64 bits, these are the first four faces and equal for many maps,
so literals in this place make the evaluation three times slower (collisions in its cache). -/
def allH (T : Tb) (N HH : Nat) (l : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => and2 (one T N (hcode N HH x.1) x.2) ih) l
/-- the numbers `k, …, k + n - 1` -/
def pairs (k : Nat) (l : List Nat) : List (Nat × Nat) :=
  List.rec (motive := fun _ => Nat → List (Nat × Nat)) (fun _ => []) (fun C _ ih k => (k, C) :: ih (Nat.succ k)) l k

end Tammes.CertK
