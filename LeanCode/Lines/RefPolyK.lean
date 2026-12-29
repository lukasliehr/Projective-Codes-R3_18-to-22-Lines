/-! # Checker for a reference with coordinates in a number field (kernel part, `Init` only)

`c` is a root of the monic polynomial `c^m + L` (`L`: the lower coefficients, from the constant term) in the interval `[c0, c0 + 1] / D`. Coordinate `k` of point `i` is
`√(w k (c) / e k) * x i k (c) / d k` with integer polynomials `w`, `x`. -/

namespace Lines.RefPoly

structure Data where
  L : List Int
  c0 : Nat
  D : Nat
  w : List (List Int)
  e : List Nat
  d : List Nat
  x : List (List (List Int))
  /-- `mu k * e k * d k ^ 2 = E` -/
  E : Nat
  mu : List Nat
  /-- square roots of the weights, unit `1 / S`, rounded down -/
  S : Nat
  r : List Nat
  /-- contacts: lines `i`, `j` and the sign of the inner product -/
  K : List (Nat × Nat × Int)
  /-- the table, unit `10⁻¹²` -/
  T : List (List Int)

/-! ## polynomials: lists of coefficients from the constant term -/

def add : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: add as bs
def smul (t : Int) (a : List Int) : List Int := a.map (t * ·)
def mul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, b => add (smul a b) (0 :: mul as b)
/-- `c * s` for a list of `m` coefficients -/
def shift (L s : List Int) : List Int := if s.length = L.length then add (0 :: s.dropLast) (smul (-(s.getLastD 0)) L) else 0 :: s
/-- the remainder -/
def red (L : List Int) : List Int → List Int
  | [] => L.map fun _ => 0
  | a :: p => add [a] (shift L (red L p))
def isZero (p : List Int) : Bool := p.all (· == 0)

/-! ## bounds: a value lies in `[lo, hi] / S` -/

/-- floor and ceiling of `a / b` -/
def fl (a : Int) (b : Nat) : Int := a / (b : Int)
def ce (a : Int) (b : Nat) : Int := -((-a) / (b : Int))
/-- the range of `p (c)`, by Horner's scheme, `c0 / D ≤ c ≤ (c0 + 1) / D` -/
def rng (c0 D S : Nat) : List Int → Int × Int
  | [] => (0, 0)
  | a :: p => match rng c0 D S p with
    | (l, h) => (a * S + fl (if 0 ≤ l then l * c0 else l * (c0 + 1)) D, a * S + ce (if 0 ≤ h then h * (c0 + 1) else h * c0) D)

namespace Data
variable (X : Data)

def pw (k : Nat) : List Int := X.w.getD k []
def px (i k : Nat) : List Int := (X.x.getD i []).getD k []
def rg (p : List Int) : Int × Int := rng X.c0 X.D X.S p

/-- `E` times the inner product of `i` and `j` -/
def ip (i j : Nat) : List Int :=
  add (smul (X.mu.getD 0 0) (mul (X.pw 0) (red X.L (mul (X.px i 0) (X.px j 0)))))
    (add (smul (X.mu.getD 1 0) (mul (X.pw 1) (red X.L (mul (X.px i 1) (X.px j 1))))) (smul (X.mu.getD 2 0) (mul (X.pw 2) (red X.L (mul (X.px i 2) (X.px j 2))))))
/-- the inner product is the value of `q` -/
def eqOk (i j : Nat) (q : List Int) : Bool := isZero (red X.L (add (X.ip i j) (smul (-(X.E : Int)) q)))

def ok1 : Bool := decide (0 < X.E) && decide (0 < X.D) && decide (0 < X.S) &&
  (List.range 3).all fun k => decide (X.mu.getD k 0 * X.e.getD k 0 * X.d.getD k 0 ^ 2 = X.E) && match X.rg (X.pw k) with
    | (l, h) => decide (((X.r.getD k 0 : Int) ^ 2) * X.e.getD k 0 ≤ l * X.S) && decide (h * X.S ≤ ((X.r.getD k 0 : Int) + 1) ^ 2 * X.e.getD k 0)
def ok2 (n : Nat) : Bool := (List.range n).all (fun i => X.eqOk i i [1]) && X.K.all fun p => X.eqOk p.1 p.2.1 [0, p.2.2]
/-- `10¹² S² d` times the coordinate lies within `10 S² d` of the table -/
def ok3 (n : Nat) : Bool := (List.range n).all fun i => (List.range 3).all fun k => match X.rg (X.px i k) with
  | (l, h) =>
    let r : Int := X.r.getD k 0
    let t : Int := (X.T.getD i []).getD k 0 * (X.S * X.S * X.d.getD k 0)
    let u : Int := 10 * (X.S * X.S * X.d.getD k 0)
    decide (t - u ≤ (if 0 ≤ l then l * r else l * (r + 1)) * 10 ^ 12) && decide ((if 0 ≤ h then h * (r + 1) else h * r) * 10 ^ 12 ≤ t + u)
def check (n : Nat) : Bool := X.ok1 && X.ok2 n && X.ok3 n
end Data

end Lines.RefPoly
