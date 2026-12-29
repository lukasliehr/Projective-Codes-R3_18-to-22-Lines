import Lines.TriCorner

/-! # One triangle and one row: the numbers of the program (interface between the lanes and the mathematics of a triangle) -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Real Set

/-- the numbers of one corner, as in `CornOk` -/
structure Corn where
  s : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  a1 : ℕ
  b1 : ℕ
  c1 : ℕ
  a2 : ℕ
  b2 : ℕ
  c2 : ℕ
  a3 : ℕ
  b3 : ℕ
  c3 : ℕ
def Corn.Ok (p q r : ℝ) (C : Corn) : Prop := CornOk p q r C.s C.a C.b C.c C.a1 C.b1 C.c1 C.a2 C.b2 C.c2 C.a3 C.b3 C.c3

/-- the end of an interval: `true`: the upper one -/
def en (i : Bool) (x0 x1 : ℕ) : ℕ := cond i x1 x0
/-- an end is allowed -/
def IvOk (x0 x1 : ℕ) : Prop := 536870912 ≤ x0 ∧ x0 ≤ x1 ∧ x1 ≤ 939524096

/-- `lin3` in one lane; `Wa Wb Wc`: weight plus 8192 -/
def lin1 (Wa Wb Wc a b c : ℕ) : ℕ := a * Wa + b * Wb + c * Wc + (1152921504606846976 - 8192 * (a + b + c))
/-- absolute value of a weight -/
def abs1 (W : ℕ) : ℕ := max W 8192 - min W 8192

/-- the numbers `i^3 / 2^64 + 1`, `tmx`, `sg`, `ka`, `kb`, `kc` of the program -/
def s3N (sm : ℕ) : ℕ := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul (Nat.add (Nat.div 4951760157141521099596496896 sm) 2) (Nat.add (Nat.div 4951760157141521099596496896 sm) 2)) (Nat.add (Nat.div 4951760157141521099596496896 sm) 2)) 64) 1
/-- `t` bounds `|x - y z|` (units `2^-32`) at the corners -/
def TmOk (t x0 x1 p0 p1 : ℕ) : Prop := (1073741824 * x1 - p0) / 268435456 + 1 ≤ t ∧ (p1 - 1073741824 * x0) / 268435456 + 1 ≤ t
def sgN (s3 x0 x1 : ℕ) : ℕ := 36028797018963968 * ((x1 - x0) * (x1 - x0)) * s3 / ((1152921504606846976 - x1 * x1) * (1152921504606846976 - x1 * x1)) + 1
def kaN (x0 x1 : ℕ) : ℕ := 32 + 33 * ((x1 - x0) * (x1 - x0)) / 21474836480
def uN (x1 : ℕ) : ℕ := 6 * (1 + (1152921504606846976 + x1 * x1) >>> 28)
def kbN (x0 x1 y0 y1 z0 z1 ty tz : ℕ) : ℕ := 32 + (83010348331692982272 * ((x1 - x0) * (x1 - x0)) + (uN x1 * ((y1 - y0) * (y1 - y0) * ty) + 48 * x1 * ((z1 - z0) * (z1 - z0) * tz))) >>> 95
def kcN (x0 x1 y0 y1 z0 z1 ty tz : ℕ) : ℕ := 32 + (83010348331692982272 * ((x1 - x0) * (x1 - x0)) + (48 * x1 * ((y1 - y0) * (y1 - y0) * ty) + uN x1 * ((z1 - z0) * (z1 - z0) * tz))) >>> 95
/-- `corr` in one lane: `A B C`: the absolute values of the weights, `M`: bound of `lin1` at the corners -/
def corr1 (A B C M Zr s3 x0 x1 y0 y1 z0 z1 ty tz : ℕ) : ℕ :=
  sgN s3 x0 x1 * (max (M + (kaN x0 x1 * A + kbN x0 x1 y0 y1 z0 z1 ty tz * B + kcN x0 x1 y0 y1 z0 z1 ty tz * C)) Zr - Zr)
/-- the value zero in one lane -/
def zr1 (Wa Wb Wc : ℕ) : ℕ := 4294967296 * (Wa + Wb + Wc) + (1152921504606846976 - 3 * 8192 * 4294967296)

/-- **What the lanes give for one triangle and one row** (it follows from the program): the 8 corners, the least square root `sm`, `|t|`, bounds `Ma Mb Mc` of the polynomials -/
structure TriNum (x0 x1 y0 y1 z0 z1 Wa Wb Wc : ℕ) (C : Bool → Bool → Bool → Corn) (sm tx ty tz Ma Mb Mc : ℕ) : Prop where
  ix : IvOk x0 x1
  iy : IvOk y0 y1
  iz : IvOk z0 z1
  wa : Wa < 16384
  wb : Wb < 16384
  wc : Wc < 16384
  corn : ∀ i j k, (C i j k).Ok (en i x0 x1 / 1073741824) (en j y0 y1 / 1073741824) (en k z0 z1 / 1073741824)
  sm0 : 0 < sm
  sm1 : sm ≤ 1152921504606846976
  sms : ∀ i j k, sm ≤ (C i j k).s
  tx : TmOk tx x0 x1 (y0 * z0) (y1 * z1)
  ty : TmOk ty y0 y1 (x0 * z0) (x1 * z1)
  tz : TmOk tz z0 z1 (x0 * y0) (x1 * y1)
  Ma : ∀ i j k, lin1 Wa Wb Wc (C i j k).a1 (C i j k).b1 (C i j k).c1 ≤ Ma
  Mb : ∀ i j k, lin1 Wa Wb Wc (C i j k).a2 (C i j k).b2 (C i j k).c2 ≤ Mb
  Mc : ∀ i j k, lin1 Wa Wb Wc (C i j k).a3 (C i j k).b3 (C i j k).c3 ≤ Mc

/-- the three corrections together, units `2^-62` -/
def corrT (x0 x1 y0 y1 z0 z1 Wa Wb Wc sm tx ty tz Ma Mb Mc : ℕ) : ℕ :=
  corr1 (abs1 Wa) (abs1 Wb) (abs1 Wc) Ma (zr1 Wa Wb Wc) (s3N sm) x0 x1 y0 y1 z0 z1 ty tz +
  corr1 (abs1 Wb) (abs1 Wc) (abs1 Wa) Mb (zr1 Wa Wb Wc) (s3N sm) y0 y1 z0 z1 x0 x1 tz tx +
  corr1 (abs1 Wc) (abs1 Wa) (abs1 Wb) Mc (zr1 Wa Wb Wc) (s3N sm) z0 z1 x0 x1 y0 y1 tx ty

/-- **What follows from it** (`TriNum.face`): bounds `M1 M2 M3` of the second derivatives; the linear part and the values at the corners are treated with the lanes -/
def FaceNum (x0 x1 y0 y1 z0 z1 Wa Wb Wc sm tx ty tz Ma Mb Mc : ℕ) : Prop :=
  ∀ (f : Fc) (w lo hi h : ℕ → ℝ), w f.a = (Wa : ℝ) - 8192 → w f.b = (Wb : ℝ) - 8192 → w f.c = (Wc : ℝ) - 8192 →
    lo f.e1 = x0 / 1073741824 → hi f.e1 = x1 / 1073741824 → lo f.e2 = y0 / 1073741824 → hi f.e2 = y1 / 1073741824 → lo f.e3 = z0 / 1073741824 → hi f.e3 = z1 / 1073741824 →
    h f.e1 = (hi f.e1 - lo f.e1) / 2 → h f.e2 = (hi f.e2 - lo f.e2) / 2 → h f.e3 = (hi f.e3 - lo f.e3) / 2 →
    ∃ M1 M2 M3 : ℝ, (h f.e1 ^ 2 * M1 + h f.e2 ^ 2 * M2 + h f.e3 ^ 2 * M3) / 2 * 4611686018427387904 ≤ corrT x0 x1 y0 y1 z0 z1 Wa Wb Wc sm tx ty tz Ma Mb Mc ∧
      ∀ k1 k2 k3 m : ℝ, (∀ p, p = lo f.e1 ∨ p = hi f.e1 → ∀ q, q = lo f.e2 ∨ q = hi f.e2 → ∀ r, r = lo f.e3 ∨ r = hi f.e3 → m ≤ gF w f ⟨k1, k2, k3, M1, M2, M3, m⟩ p q r) →
        FaceOk w lo hi h f ⟨k1, k2, k3, M1, M2, M3, m⟩

end Lines.TriS
