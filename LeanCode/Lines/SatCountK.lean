module
public import Lines.PriceK
public import Tammes.FaceTabK

/-! # Counting the stars of a degree, the test, Init only

Every line of degree `r` has a star (the word of the degrees around it). If only certain stars are allowed, the numbers of the stars, of the edges and of the triangles of every kind, and the total length of the edges
contradict each other for a list of degrees. The multipliers of the contradiction are weights: for the centres (`al`), the spokes (`sp`), the corners (`co`), the sides of the triangles (`si`), the degrees (`de`): numbers
with the zero at `B`; and numbers `≥ 0` for pairs of lines that are joined at most once (`sm`), the largest length of an edge (`ca`), the prices of the stars (`fe`), the budget (`bu`).
The test looks at every kind of edge, triangle and star that fits the list `q` of the degrees; the stars in `S` are not looked at, and stars with `X` (they do not occur). -/

@[expose] public noncomputable section
namespace Lines.Count
open Tammes.FaceK (force)
open Lines.Price (cnt dgr)

/-- the weights for one list of degrees -/
structure Du where
  B : Nat
  al : Nat
  bu : Nat
  sp : List (Nat × Nat)
  co : List (Nat × Nat)
  si : List (Nat × Nat)
  de : List (Nat × Nat)
  sm : List (Nat × Nat)
  ca : List (Nat × Nat)
  fe : List (Nat × Nat)

/-- the numbers of the case: largest length, budget, price of a star -/
structure Fee where
  cap : Nat
  bud : Nat
  star : Nat → Nat

/-- the entry with the key `k`, `z` if there is none -/
def look (z : Nat) (t : List (Nat × Nat)) (k : Nat) : Nat := List.rec (motive := fun _ => Nat) z (fun p _ ih => Bool.rec (motive := fun _ => Nat) ih p.2 (Nat.beq p.1 k)) t
def k2 (a b : Nat) : Nat := Nat.add (Nat.mul 16 a) b
def k3 (a b c : Nat) : Nat := Nat.add (Nat.mul 16 (k2 a b)) c
/-- `x` if `a = b` -/
def iff (a b x : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 0 x (Nat.beq a b)
/-- `x` if `a ≤ 5` -/
def low (a x : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 0 x (Nat.ble a 5)
/-- `x` if `a ≥ 6` -/
def high (a x : Nat) : Nat := Bool.rec (motive := fun _ => Nat) x 0 (Nat.ble a 5)

/-- an edge between lines of the degrees `a`, `b` -/
def edgeOK (D : Du) (r a b : Nat) : Bool :=
  Nat.ble (2 * look D.B D.si (k2 a b) + iff a r (look D.B D.sp b) + iff b r (look D.B D.sp a)) (look 0 D.sm (k2 a b) + look D.B D.de a + look D.B D.de b + iff a r D.B + iff b r D.B)
/-- a triangle with the degrees `a`, `b`, `c`, in this order -/
def faceOK (D : Du) (cap r a b c : Nat) : Bool :=
  Nat.ble (iff a r (look D.B D.co (k2 c b)) + iff b r (look D.B D.co (k2 a c)) + iff c r (look D.B D.co (k2 b a)) + 3 * D.B + cap * (look 0 D.ca (k3 a b c) + look 0 D.ca (k3 b c a) + look 0 D.ca (k3 c a b)))
    (look D.B D.si (k2 a b) + look D.B D.si (k2 b c) + look D.B D.si (k2 c a) + iff a r D.B + iff b r D.B + iff c r D.B)
/-- the side `a b` of a triangle, opposite `c` -/
def lenOK (D : Du) (a b c : Nat) : Bool := Nat.ble (low c (look 0 D.fe c) + high a (look 0 D.fe a) + high b (look 0 D.fe b)) (look 0 D.ca (k3 a b c) + D.bu)

/-- the stars with `k` more letters that fit the numbers `q`: `f` first letter, `p` last letter, `v` the word to the base 16, `s` the weight -/
def walk (D : Du) (X : Nat → Bool) (S f t : Nat) (J : List (Nat × Nat)) (k : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun p v s _ => Nat.ble t (Nat.add s (look D.B D.co (k2 p f))) || (Nat.beq (Nat.mod (Nat.shiftRight S v) 2) 1 || X v))
    (fun _ ih p v s q => J.all fun j => Nat.beq (cnt q j.1) 0 ||
      force (Nat.add (Nat.mul 16 v) j.2) fun v' => force (Nat.add s (Nat.add (look D.B D.sp j.2) (look D.B D.co (k2 p j.2)))) fun s' => force (Nat.sub q (Nat.pow 256 j.1)) fun q' => ih j.2 v' s' q') k
/-- all stars of degree `r` that fit the numbers `q` -/
def starsOK (D : Du) (X : Nat → Bool) (S r : Nat) (J : List (Nat × Nat)) (q : Nat) : Bool :=
  J.all fun j => Nat.beq (cnt q j.1) 0 || walk D X S j.2 ((2 * r + 1) * D.B) J (r - 1) j.2 j.2 (D.al + look D.B D.sp j.2) (q - 256 ^ j.1)

/-- twice what a line of degree `a` brings, and what it costs -/
def gain (D : Du) (r q : Nat) (J : List (Nat × Nat)) (a : Nat) : Nat :=
  iff a r (2 * D.al) + J.foldr (fun j s => look 0 D.sm (k2 a j.2) * (cnt q j.1 - iff j.2 a 1) + s) 0 + 2 * a * look D.B D.de a
def cost (E : Fee) (D : Du) (r a : Nat) : Nat := iff a r (2 * D.B) + 2 * a * D.B + (low a 2 + high a 4) * look 0 D.fe a * E.star a
def rhsOK (E : Fee) (D : Du) (r : Nat) (J : List (Nat × Nat)) (q : Nat) : Bool :=
  Nat.blt (4 * D.bu * E.bud + J.foldr (fun j s => cnt q j.1 * gain D r q J j.2 + s) 0) (J.foldr (fun j s => cnt q j.1 * cost E D r j.2 + s) 0)

/-- the whole test for the list `q` -/
def listOK (E : Fee) (X : Nat → Bool) (S r : Nat) (J : List (Nat × Nat)) (q : Nat) (D : Du) : Bool :=
  rhsOK E D r J q && (
  (J.all fun a => Nat.beq (cnt q a.1) 0 || J.all fun b => Nat.beq (cnt q b.1) 0 || (edgeOK D r a.2 b.2 &&
    J.all fun c => Nat.beq (cnt (q - 256 ^ a.1) b.1) 0 || (Nat.beq (cnt (q - 256 ^ a.1 - 256 ^ b.1) c.1) 0 || (faceOK D E.cap r a.2 b.2 c.2 && lenOK D a.2 b.2 c.2)))) &&
  starsOK D X S r J q)
end Lines.Count
end
