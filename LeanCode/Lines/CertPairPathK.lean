module

public import Lines.CertPairHeadK

/-! # Path rows of paired certificates: the test of the kernel, Init only

A path `a, b, .., d` of the triangulation that continues to the antipode of `a` has length at least `π`. So its `k` steps satisfy `Σ x ≥ (k c0 - k cos (π / k)) / (1 - c0)`. `pathQ` checks that
the entry `(K, β, m)` of the list `PT` (Lines/CertPairK.lean) is this inequality for a path given by its labels, for `k = 3, 4, 5`. -/

@[expose] public noncomputable section
namespace Lines.Pair
open Tammes.FaceK (force and2)

/-- the numbers of the edges along the path `a, l` -/
def stepE (n : Nat) (EL : List (Nat × Nat)) : Nat → List Nat → List Nat
  | _, [] => []
  | a, b :: l => eidQ n EL a b :: stepE n EL b l
/-- the steps of the path are edges -/
def stepD (n : Nat) (EL : List (Nat × Nat)) : Nat → List Nat → Bool
  | _, [] => true
  | a, b :: l => and2 (dartQ n EL a b) (stepD n EL b l)
def lastQ : Nat → List Nat → Nat
  | a, [] => a
  | _, b :: l => lastQ b l
/-- one lane for each edge of the list -/
def lanQ : List Nat → Nat
  | [] => 0
  | e :: l => Nat.add (Nat.pow 2 (Nat.mul 20 e)) (lanQ l)
/-- `10 ^ 6 k cos (π / k)`, rounded up; `0`: not used -/
def cosQ (k : Nat) : Nat :=
  Bool.rec (Bool.rec (Bool.rec 0 4045085 (Nat.beq k 5)) 2828428 (Nat.beq k 4)) 1500000 (Nat.beq k 3)
/-- the antipode of a label -/
def antQ (n x : Nat) : Nat := Bool.rec (Nat.sub x n) (Nat.add x n) (Nat.blt x n)
/-- the test of a path `a, l` with its end, `es` = the numbers of its edges -/
def pathT (n : Nat) (EL : List (Nat × Nat)) (cn cd a : Nat) (l es : List Nat) (k : Nat × Nat × Nat) : Bool :=
  and2 (and2 (Nat.blt a (Nat.mul 2 n)) (stepD n EL a l)) (and2 (and2 (Nat.beq k.1 (lanQ es)) (and2 (Nat.ble 1 k.2.2) (bits es 0 true).2))
    (and2 (Nat.blt 0 (cosQ l.length))
      (Nat.ble (Nat.add (Nat.mul (Nat.mul k.2.1 (Nat.sub cd cn)) 1000000) (Nat.mul (Nat.mul 1024 (cosQ l.length)) cd)) (Nat.mul (Nat.mul (Nat.mul 1024 l.length) cn) 1000000))))
/-- `c0 = cn / cd`, the path `p` (without its end, the antipode of the first label) proves the row `k` -/
def pathQ (n : Nat) (EL : List (Nat × Nat)) (cn cd : Nat) (p : List Nat) (k : Nat × Nat × Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a l _ => pathT n EL cn cd a (l ++ [antQ n a]) (stepE n EL a (l ++ [antQ n a])) k) p
/-- all rows of the list -/
def pathsQ (n : Nat) (EL : List (Nat × Nat)) (cn cd : Nat) : List (List Nat) → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | p :: L, k :: PT => and2 (pathQ n EL cn cd p k) (pathsQ n EL cn cd L PT)
/-- **A map with a tree of certificates that uses path rows**: `L` = the paths, `c0 = cn / cd`. -/
structure CertP (C : Cq) (T : Tammes.CertK.Row.T8) (cn cd : Nat) (Ex : List Nat) where
  PT : List (Nat × Nat × Nat)
  c : Cert C T PT Ex
  L : List (List Nat)
  q : pathsQ C.n c.M.EL cn cd L PT = true
end Lines.Pair
