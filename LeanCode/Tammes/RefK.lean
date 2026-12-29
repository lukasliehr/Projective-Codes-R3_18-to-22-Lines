/-! # Checker for the existence of a reference configuration (kernel part, `Init` only)

The points are given in a symmetric frame: every coordinate is `0` or `±` one of `m` variables (`co`: signed numbers of the variables, from 1; `0` for the
constant 0). The last variable is the inner product `c` of the contacts. `m` equations `eq`: `(i, i)` means "unit vector", `(i, j)` "inner product `c`".
`y / D`: the centre; `rn / D`: the radius; `B / S`: approximate inverse of the matrix `J / D` of the derivatives (`JT`: its transposed). All other norms and
contacts are the same polynomials as one of the equations. `M / d`: rotation to the frame of the table `T` (unit `10⁻¹²`). `K`: contacts, `Z`: pairs without
a statement. -/

namespace Tammes.RefK

structure Data where
  n : Nat
  m : Nat
  D : Nat
  S : Nat
  rn : Nat
  b : Nat
  y : List Int
  B : List (List Int)
  JT : List (List Int)
  co : List (List Int)
  eq : List (Nat × Nat)
  K : List (Nat × Nat)
  Z : List (Nat × Nat)
  d : Nat
  M : List (List Int)
  T : List (List Int)
  lo : Nat
  hi : Nat

def dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def sm (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sm f k + f k

def at2 (L : List (List Int)) (i c : Nat) : Int := (L.getD i []).getD c 0

/-- the value of the signed number `a` -/
def val (y : List Int) (a : Int) : Int := a.sign * y.getD (a.natAbs - 1) 0

/-- its derivative in the direction of the variable `k` -/
def un (k : Nat) (a : Int) : Int := if a.natAbs = k + 1 then a.sign else 0

/-- a product of two signed variables in normal form -/
def tm (a b : Int) : Int × Nat × Nat :=
  if a.sign * b.sign = 0 then (0, 0, 0) else (a.sign * b.sign, min (a.natAbs - 1) (b.natAbs - 1), max (a.natAbs - 1) (b.natAbs - 1))

namespace Data
variable (X : Data)

def pt (i c : Nat) : Int := val X.y (at2 X.co i c)
def gram (i j : Nat) : Int := X.pt i 0 * X.pt j 0 + X.pt i 1 * X.pt j 1 + X.pt i 2 * X.pt j 2
def yc : Int := X.y.getD (X.m - 1) 0
def dg (k i j c : Nat) : Int := X.pt i c * un k (at2 X.co j c) + un k (at2 X.co i c) * X.pt j c
def jac (k i j : Nat) : Int := X.dg k i j 0 + X.dg k i j 1 + X.dg k i j 2 - if i = j then 0 else if k = X.m - 1 then (X.D : Int) else 0
def res (i j : Nat) : Int := X.gram i j - if i = j then (X.D : Int) * X.D else X.yc * X.D
def tms (i j : Nat) : List (Int × Nat × Nat) :=
  [tm (at2 X.co i 0) (at2 X.co j 0), tm (at2 X.co i 1) (at2 X.co j 1), tm (at2 X.co i 2) (at2 X.co j 2)]
/-- the pair `(i, j)` has the same equation as one of the list -/
def same (i j : Nat) : Bool := (List.range X.m).any fun l =>
  let e := X.eq.getD l (0, 0)
  decide (i = j ↔ e.1 = e.2) && (X.tms i j).isPerm (X.tms e.1 e.2)

def ok1 : Bool := decide (0 < X.D) && decide (0 < X.S) && decide (0 < X.d) && decide (0 < X.m) && decide (X.rn ≤ X.D) && decide (24 * X.b * X.rn ≤ X.D) &&
  X.y.length == X.m && X.y.all (fun v => decide (v.natAbs ≤ 2 * X.D)) &&
  decide ((X.lo : Int) * X.D ≤ (X.yc - X.rn) * 10 ^ 15) && decide ((X.yc + X.rn) * 10 ^ 15 ≤ (X.hi : Int) * X.D)
def ok2 : Bool := (List.range X.m).all fun k => (List.range X.m).all fun l =>
  let e := X.eq.getD l (0, 0); decide (at2 X.JT k l = X.jac k e.1 e.2)
def ok3 : Bool := (List.range X.m).all fun h =>
  decide (4 * sm (fun k => ((if h = k then (X.S : Int) * X.D else 0) - dot (X.B.getD h []) (X.JT.getD k [])).natAbs) X.m ≤ (X.S : Int) * X.D)
def ok4 : Bool := (List.range X.m).all fun h => decide (sm (fun l => (at2 X.B h l).natAbs) X.m ≤ (X.b : Int) * X.S) &&
  decide (2 * (sm (fun l => at2 X.B h l * let e := X.eq.getD l (0, 0); X.res e.1 e.2) X.m).natAbs ≤ X.rn * X.S * X.D) &&
  decide ((X.B.getD h []).length ≤ X.m)
def ok5 : Bool := (List.range X.n).all (fun i => X.same i i) && X.K.all fun p => decide (p.1 ≠ p.2) && X.same p.1 p.2
def ok6 : Bool := (List.range X.n).all fun j => (List.range j).all fun i =>
  X.K.contains (i, j) || X.Z.contains (i, j) || decide (X.gram i j + 16 * X.rn * X.D < X.yc * X.D)
def ok7 : Bool := (List.range 3).all (fun a => (List.range 3).all fun b =>
    decide (at2 X.M 0 a * at2 X.M 0 b + at2 X.M 1 a * at2 X.M 1 b + at2 X.M 2 a * at2 X.M 2 b = if a = b then (X.d : Int) * X.d else 0) &&
    decide ((at2 X.M a b).natAbs ≤ X.d)) &&
  (List.range X.n).all fun i => (List.range 3).all fun a =>
    decide ((((at2 X.M a 0 * X.pt i 0 + at2 X.M a 1 * X.pt i 1 + at2 X.M a 2 * X.pt i 2) * 10 ^ 12 - at2 X.T i a * X.d * X.D).natAbs : Int)
      + 3 * X.rn * X.d * 10 ^ 12 < 10 * X.d * X.D)

def check : Bool := X.ok1 && X.ok2 && X.ok3 && X.ok4 && X.ok5 && X.ok6 && X.ok7

end Data
end Tammes.RefK
