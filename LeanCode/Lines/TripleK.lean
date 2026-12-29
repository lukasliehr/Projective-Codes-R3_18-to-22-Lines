module

public import Tammes.FaceTabK

/-! # Three-point bound for lines: the check of a certificate, Init only

A certificate consists of polynomials with integer coefficients: `W`: pairs `(h, p)` of a frequency `h` and the coefficients of `p (u) = p₀ u ^ r + p₁ u ^ (r + 2) + …`, `r = h mod 2`; `Q`: blocks
with a multiplier `g` (0: `1`, 1: `A - B u ^ 2`, 2: `1 + 2 u v t - u ^ 2 - v ^ 2 - t ^ 2`), a basis of polynomials in `u, v, t` and rows of coefficients. `Lines/Triple.lean` explains which
polynomial `F (u, v, t)` belongs to it. A polynomial is stored as its value at `u = 2 ^ w`, `v = 2 ^ (w M)`, `t = 2 ^ (w M ^ 2)`, `M = 2 d + 1`: the coefficients are the digits to the base `2 ^ w`
(`cof`), if they are small (`nrm`). `check`: up to permutations of the variables, the sum of the absolute values of all coefficients of `F` except the constant one is smaller than minus the constant
one. -/

@[expose] public noncomputable section
namespace Lines.TriK
open Tammes.FaceK (force forceI and2)
set_option linter.unusedVariables false

/-- the term `c u ^ a v ^ b t ^ e` -/
structure Tm where
  c : Int
  a : Nat
  b : Nat
  e : Nat
abbrev Poly := List Tm
structure Blk where
  g : Nat
  bas : List Poly
  rows : List (List Int)
/-- `m`: number of lines minus 2; `A / B`: bound for the squares of the inner products -/
structure Cert where
  m : Nat
  A : Nat
  B : Nat
  d : Nat
  w : Nat
  W : List (Nat × List Int)
  Q : List Blk

/-! ### Values -/
def pw (k : Nat) : Int := Int.ofNat (Nat.pow 2 k)
def tmK (w M : Nat) (t : Tm) : Int := Int.mul t.c (pw (Nat.mul w (Nat.add t.a (Nat.mul M (Nat.add t.b (Nat.mul M t.e))))))
def polyK (w M : Nat) : Poly → Int
  | [] => 0
  | t :: p => Int.add (tmK w M t) (polyK w M p)
/-- `p₀ x ^ k + p₁ x ^ (k + 2) + …`, `x = 2 ^ s` -/
def uniK (s : Nat) : Nat → List Int → Int
  | _, [] => 0
  | k, c :: cs => Int.add (Int.mul c (pw (Nat.mul s k))) (uniK s (Nat.add k 2) cs)
def powK (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => Int.mul (powK x n) x
/-- `q (n + 1) = 2 a q n - b q (n - 1)` -/
def qhK (a b : Int) : Nat → Int → Int → Int
  | 0, q0, _ => q0
  | n + 1, q0, q1 => forceI (Int.sub (Int.mul 2 (Int.mul a q1)) (Int.mul b q0)) fun q2 => qhK a b n q1 q2
/-- the polynomial of the pair `(h, cs)` -/
def EK (m w M : Nat) (h : Nat) (cs : List Int) : Int :=
  forceI (uniK w (Nat.mod h 2) cs) fun p => forceI (uniK (Nat.mul w M) (Nat.mod h 2) cs) fun q => forceI (pw w) fun x => forceI (pw (Nat.mul w M)) fun y =>
    forceI (Int.sub (pw (Nat.mul w (Nat.mul M M))) (Int.mul x y)) fun a => forceI (Int.sub 1 (Int.mul x x)) fun e => forceI (Int.mul e (Int.sub 1 (Int.mul y y))) fun b =>
      Int.add (Int.mul (Int.mul p p) (powK e h)) (Int.mul (Int.ofNat m) (Int.mul (Int.mul p q) (qhK a b h 1 a)))
def WK (m w M : Nat) : List (Nat × List Int) → Int → Int
  | [], s => s
  | c :: l, s => forceI (Int.add s (EK m w M c.1 c.2)) fun s => WK m w M l s
def gK (A B w M g : Nat) : Int :=
  match g with
  | 0 => 1
  | 1 => Int.sub (Int.ofNat A) (Int.mul (Int.ofNat B) (Int.mul (pw w) (pw w)))
  | _ => forceI (pw w) fun x => forceI (pw (Nat.mul w M)) fun y => forceI (pw (Nat.mul w (Nat.mul M M))) fun z =>
    Int.sub (Int.sub (Int.sub (Int.add 1 (Int.mul 2 (Int.mul x (Int.mul y z)))) (Int.mul x x)) (Int.mul y y)) (Int.mul z z)
def linK : List Int → List Int → Int
  | c :: cs, b :: bs => Int.add (Int.mul c b) (linK cs bs)
  | _, _ => 0
def rowsK (bs : List Int) : List (List Int) → Int → Int
  | [], s => s
  | r :: l, s => forceI (linK r bs) fun q => forceI (Int.add s (Int.mul q q)) fun s => rowsK bs l s
/-- the values of the basis, then `k` -/
def basK (w M : Nat) : List Poly → (List Int → Int) → Int
  | [], k => k []
  | p :: l, k => forceI (polyK w M p) fun x => basK w M l fun xs => k (x :: xs)
def QK (A B w M : Nat) : List Blk → Int → Int
  | [], s => s
  | b :: l, s => forceI (basK w M b.bas fun bs => rowsK bs b.rows 0) fun q => forceI (Int.add s (Int.mul (gK A B w M b.g) q)) fun s => QK A B w M l s

/-! ### Bounds for the sums of the absolute values of the coefficients -/
def absL : List Int → Nat
  | [] => 0
  | c :: cs => Nat.add (Int.natAbs c) (absL cs)
def nrmP : Poly → Nat
  | [] => 0
  | t :: p => Nat.add (Int.natAbs t.c) (nrmP p)
def nqh : Nat → Nat → Nat → Nat
  | 0, q0, _ => q0
  | n + 1, q0, q1 => force (Nat.add (Nat.mul 2 (Nat.mul 2 q1)) (Nat.mul 4 q0)) fun q2 => nqh n q1 q2
def nE (m h : Nat) (cs : List Int) : Nat := force (absL cs) fun s => Nat.add (Nat.mul (Nat.mul s s) (Nat.pow 2 h)) (Nat.mul m (Nat.mul (Nat.mul s s) (nqh h 1 2)))
def nW (m : Nat) : List (Nat × List Int) → Nat → Nat
  | [], s => s
  | c :: l, s => force (Nat.add s (nE m c.1 c.2)) fun s => nW m l s
def nrows : List (List Int) → Nat → Nat
  | [], s => s
  | r :: l, s => force (Nat.mul 8 (absL r)) fun q => force (Nat.add s (Nat.mul q q)) fun s => nrows l s
def ng (A B g : Nat) : Nat := match g with | 0 => 1 | 1 => Nat.add A B | _ => 6
def nQ (A B : Nat) : List Blk → Nat → Nat
  | [], s => s
  | b :: l, s => force (Nat.add s (Nat.mul (ng A B b.g) (nrows b.rows 0))) fun s => nQ A B l s

/-! ### Degrees -/
def degW (d : Nat) : List (Nat × List Int) → Bool
  | [] => true
  | c :: l => and2 (Nat.ble (Nat.add c.1 (Nat.add (Nat.mod c.1 2) (Nat.mul 2 c.2.length))) (Nat.add d 2)) (degW d l)
def degP (k : Nat) : Poly → Bool
  | [] => true
  | t :: p => and2 (Nat.ble t.a k) (and2 (Nat.ble t.b k) (and2 (Nat.ble t.e k) (degP k p)))
/-- the exponents are at most `k`, the sums of the absolute values of the coefficients at most 8 -/
def degB (k : Nat) : List Poly → Bool
  | [] => true
  | p :: l => and2 (and2 (degP k p) (Nat.ble (nrmP p) 8)) (degB k l)
def degQ (d : Nat) : List Blk → Bool
  | [] => true
  | b :: l => and2 (match b.g with | 0 => degB d b.bas | _ => and2 (Nat.ble 1 d) (degB (Nat.sub d 1) b.bas)) (degQ d l)

/-! ### The digits -/
/-- the coefficient of `u ^ a v ^ b t ^ e`; `N`: the polynomial plus `2 ^ (w - 1)` for all digits -/
def cof (w M N a b e : Nat) : Int := Int.subNatNat (Nat.land (Nat.shiftRight N (Nat.mul w (Nat.add a (Nat.mul M (Nat.add b (Nat.mul M e)))))) (Nat.sub (Nat.pow 2 w) 1)) (Nat.pow 2 (Nat.sub w 1))
/-- the sum of the coefficients over all permutations of the exponents -/
def six (w M N a b e : Nat) : Int :=
  Int.add (Int.add (Int.add (cof w M N a b e) (cof w M N a e b)) (Int.add (cof w M N b a e) (cof w M N b e a))) (Int.add (cof w M N e a b) (cof w M N e b a))
/-- `s + f 0 + … + f (n - 1)` -/
def sm (f : Nat → Nat → Nat) (n s : Nat) : Nat := Nat.rec (motive := fun _ => Nat) s (fun i r => force r fun r => f i r) n
/-- all digits with the last exponent `e`, a number of `M ^ 2` digits -/
def slc (w M N e : Nat) : Nat := Nat.mod (Nat.shiftRight N (Nat.mul w (Nat.mul M (Nat.mul M e)))) (Nat.pow 2 (Nat.mul w (Nat.mul M M)))
/-- a digit of such a number `S` -/
def dg (w M S a b : Nat) : Int := Int.subNatNat (Nat.land (Nat.shiftRight S (Nat.mul w (Nat.add a (Nat.mul M b)))) (Nat.sub (Nat.pow 2 w) 1)) (Nat.pow 2 (Nat.sub w 1))
/-- `six` from the numbers `A, B, E` for `a, b, e` -/
def sixS (w M A B E a b e : Nat) : Int := Int.add (Int.add (Int.add (dg w M E a b) (dg w M B a e)) (Int.add (dg w M E b a) (dg w M A b e))) (Int.add (dg w M B e a) (dg w M A e b))
/-- the sum over `a >= b >= e`, `a > 0`; the big number is cut into the pieces `slc` first -/
def rest (w M N : Nat) : Nat :=
  sm (fun a s => force (slc w M N (Nat.succ a)) fun A => sm (fun b s => force (slc w M N b) fun B => sm (fun e s => force (slc w M N e) fun E =>
    Nat.add s (Int.natAbs (sixS w M A B E (Nat.succ a) b e))) (Nat.succ b) s) (Nat.succ (Nat.succ a)) s) (Nat.pred M) 0
def ones (w k : Nat) : Nat := Nat.mul (Nat.pow 2 (Nat.sub w 1)) (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w k)) 1) (Nat.sub (Nat.pow 2 w) 1))
def value (C : Cert) : Int := QK C.A C.B C.w (Nat.succ (Nat.mul 2 C.d)) C.Q (WK C.m C.w (Nat.succ (Nat.mul 2 C.d)) C.W 0)
def nrm (C : Cert) : Nat := nQ C.A C.B C.Q (nW C.m C.W 0)
def small (w M N : Nat) : Bool := force (rest w M N) fun r => Int.rec (motive := fun _ => Bool) (fun _ => false) (fun k => Nat.ble r k) (cof w M N 0 0 0)
/-- **the check** -/
def check (C : Cert) : Bool :=
  and2 (Nat.ble 1 C.w) (and2 (Nat.blt (nrm C) (Nat.pow 2 (Nat.sub C.w 1))) (and2 (and2 (degW C.d C.W) (degQ C.d C.Q))
    (force (Nat.succ (Nat.mul 2 C.d)) fun M => forceI (value C) fun v => force (Int.toNat (Int.add v (Int.ofNat (ones C.w (Nat.mul M (Nat.mul M M)))))) fun N => small C.w M N)))

/-! ### Packed data -/
/-- `g`: multiplier; `bas`: one number for each polynomial of the basis, 32 bits a term: `c + 128`, `a`, `b`, `e` with 8 bits each; `rows`: one number for each row, `bits` bits a coefficient, `2 ^ (bits - 1) +` value -/
structure BlkN where
  g : Nat
  bas : List Nat
  rows : List Nat
/-- `W`: frequency, number of coefficients, coefficients as in a row -/
structure CertN where
  m : Nat
  A : Nat
  B : Nat
  d : Nat
  w : Nat
  bits : Nat
  W : List (Nat × Nat × Nat)
  Q : List BlkN
def polyN : Nat → Nat → Poly
  | 0, _ => []
  | f + 1, x => Bool.rec (motive := fun _ => Poly) (⟨Int.subNatNat (Nat.mod x 256) 128, Nat.mod (Nat.shiftRight x 8) 256, Nat.mod (Nat.shiftRight x 16) 256, Nat.mod (Nat.shiftRight x 24) 256⟩ ::
    force (Nat.shiftRight x 32) fun x => polyN f x) [] (Nat.beq x 0)
def rowN (bits x : Nat) : Nat → Nat → List Int
  | 0, _ => []
  | k + 1, i => Int.subNatNat (Nat.mod (Nat.shiftRight x (Nat.mul bits i)) (Nat.pow 2 bits)) (Nat.pow 2 (Nat.sub bits 1)) :: force (Nat.succ i) fun i => rowN bits x k i
def CertN.dec (C : CertN) : Cert where
  m := C.m
  A := C.A
  B := C.B
  d := C.d
  w := C.w
  W := C.W.map fun t => (t.1, rowN C.bits t.2.2 t.2.1 0)
  Q := C.Q.map fun b => ⟨b.g, b.bas.map (polyN 6), force b.bas.length fun n => b.rows.map fun x => rowN C.bits x n 0⟩

end Lines.TriK
