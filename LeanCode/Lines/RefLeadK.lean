import Lines.RefPolyK

/-! # Checker for a reference with coordinates in a number field, polynomial with a leading coefficient (kernel part, `Init` only)

As `Lines/RefPolyK.lean`, but `c` is a root of `a c^m + L` with any natural number `a > 0`. The remainder is computed without fractions: `redA a L p` is the remainder of `a ^ length p * p`. -/

namespace Lines.RefPoly

/-- `a * c * s` for a list of `m` coefficients -/
def shiftA (a : Nat) (L s : List Int) : List Int := if s.length = L.length then add (smul a (0 :: s.dropLast)) (smul (-(s.getLastD 0)) L) else smul a (0 :: s)
/-- the remainder of `a ^ length p * p` -/
def redA (a : Nat) (L : List Int) : List Int → List Int
  | [] => L.map fun _ => 0
  | x :: p => add [(a : Int) ^ (p.length + 1) * x] (shiftA a L (redA a L p))

namespace Data
variable (X : Data)
/-- `E` times the inner product of `i` and `j`, minus `E q` -/
def difA (i j : Nat) (q : List Int) : List Int :=
  add (add (smul (X.mu.getD 0 0) (mul (X.pw 0) (mul (X.px i 0) (X.px j 0))))
    (add (smul (X.mu.getD 1 0) (mul (X.pw 1) (mul (X.px i 1) (X.px j 1)))) (smul (X.mu.getD 2 0) (mul (X.pw 2) (mul (X.px i 2) (X.px j 2))))))
    (smul (-(X.E : Int)) q)
def eqA (a i j : Nat) (q : List Int) : Bool := isZero (redA a X.L (X.difA i j q))
def ok2A (a n : Nat) : Bool := (List.range n).all (fun i => X.eqA a i i [1]) && X.K.all fun p => X.eqA a p.1 p.2.1 [0, p.2.2]
def checkA (a n : Nat) : Bool := X.ok1 && X.ok2A a n && X.ok3 n
end Data

end Lines.RefPoly
