module
public import Init

/-! # The search over triangulations of the projective plane: the functions that the kernel evaluates

`n` lines, `N = 2 n` points of the sphere, a triangulation invariant under the antipodal map. Labels of the points are the numbers `2 … 2 n + 1`; `x` and `x' = x ^^^ 1` are antipodal, `0` means
"nothing". A state is a part of the triangulation, closed under the antipodal map, stored in four numbers that change only by bitwise "or", and the sum `s` of the prices of the finished stars:
* `K`: bit `64 x + y` and bit `4096 + 64 y + x`: the face left of the dart `x → y` is known;
* `H`: field of 8 bits at `512 y + 8 x`: the third vertex of this face, that is the neighbour of `y` that follows `x`;
* `Z`: bit `64 j + x`: the vertex `x` has fewer than `j` further neighbours;
* `G`: four bits at `4 x`: the degree of `x`, if it is fixed; bit `256 + x`: `x` is a label; bit `320 + x`: the star of `x` is paid; bit `384 + 32 d + j`: fewer than `j` further pairs of
  vertices of degree `d` are left.
There is no rule about holes: the candidates for the third vertex at an open dart `a → b` are all labels that pass the tests of `S`, and one new label. A token of the search names the dart and the
candidates; the kernel compares them with `S`. Tokens have 64 bits: kind (3 bits), then
* 0: `a` (6), `b` (6), new label (6), at most seven candidates (6 each); 6: the same with ten more candidates in the next 64 bits, whose kind is 7: nothing to do; 1: `x`: all degrees of `x`; 2: `v`, `u`: the star of `v` is closed, so its degree is known;
* 3: `v`, `u`, `i`: the price of the closed star of `v`, entry `i` of the dictionary; 4: `i`: a state that the test `ok i` excludes; 5: a closed surface with too few vertices. -/

@[expose] public noncomputable section
namespace Lines.Gen
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft
local infixl:60 " &' " => Nat.land
local infixl:55 " |' " => Nat.lor

/-- the states that are not finished -/
inductive Ag where
  | nil : Ag
  | cons (K H Z G s : Nat) (r : Ag) : Ag

local notation "sel(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Ag) e t b
local notation "seln(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Nat) e t b

/-- bit `p` of `w` -/
def bit (w p : Nat) : Nat := Nat.land (Nat.shiftRight w p) 1
/-- the antipode of a label -/
def anti (x : Nat) : Nat := Nat.xor x 1
/-- `x` without `y` -/
def sub (x y : Nat) : Nat := Nat.xor x (Nat.land x y)

/-- the degree of `x`, 0 if it is not known -/
def dig (G x : Nat) : Nat := G >>' Nat.mul 4 x &' 15

/-! ## A new face -/

/-- the dart `x → y` -/
def dp (x y : Nat) : Nat := 1 <<' (Nat.mul 64 x +' y) |' 1 <<' (4096 +' (Nat.mul 64 y +' x))
/-- `z` follows `x` at `y` -/
def hp (x y z : Nat) : Nat := z <<' (Nat.mul 512 y +' Nat.mul 8 x)
def pat3 (a b c : Nat) : Nat := dp a b |' (dp b c |' dp c a)
def hat3 (a b c : Nat) : Nat := hp a b c |' (hp b c a |' hp c a b)
/-- the bits `64 j + x`, `64 j + x'` for `j = 0 … 18`, `x = 0` -/
def MZ : Nat := 0x3000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003
/-- `x` and `x'` get `t` more neighbours -/
def dec (Z x t : Nat) : Nat := Z |' ((Z &' (MZ <<' (x &' 62))) >>' Nat.mul 64 t)
/-- the face `a b c` and its antipode; `t₁`, `t₂`, `t₃` are 1 if the edges `a b`, `b c`, `c a` are new, else 0 -/
def add (K H Z G s a b c t1 t2 t3 : Nat) (r : Ag) : Ag :=
  Ag.cons (K |' (pat3 a b c |' pat3 (anti b) (anti a) (anti c))) (H |' (hat3 a b c |' hat3 (anti b) (anti a) (anti c)))
    (dec (dec (dec Z a (t1 +' t3)) b (t1 +' t2)) c (t2 +' t3)) G s r

/-! ## The third vertex at an open dart -/

/-- neighbours `c` of `a` with an open dart `c → a` -/
def nearA (K al a : Nat) : Nat := sub (al &' (K >>' Nat.mul 64 a)) (K >>' (4096 +' Nat.mul 64 a))
/-- neighbours `c` of `b` with an open dart `b → c` -/
def nearB (K al b : Nat) : Nat := sub (al &' (K >>' (4096 +' Nat.mul 64 b))) (K >>' Nat.mul 64 b)
def around (K a : Nat) : Nat := K >>' Nat.mul 64 a |' K >>' (4096 +' Nat.mul 64 a)
/-- if only one open place is left at `a` and `a` needs more neighbours, the star of `a` cannot be closed: `x`, or 0 in this case -/
def last (Z G a x : Nat) : Nat :=
  seln(Nat.beq (dig G a) 0, x, seln(Nat.beq (bit Z (64 +' a)) 0, seln(Nat.beq (x &' (x -' 1)) 0, 0, x), x))
/-- labels that can become neighbours of `a` -/
def far (K Z al a : Nat) : Nat :=
  seln(Nat.beq (bit Z (64 +' a)) 0, sub al (around K a |' (around K (anti a) |' 3 <<' (a &' 62))), 0)
/-- the candidates, from the four sets -/
def cand (Z na nb fa fb : Nat) : Nat :=
  na &' nb |' (sub (na &' fb |' fa &' nb) (Z >>' 64) |' sub (fa &' fb) (Z >>' 128))
/-- the candidates of the token one after the other; `e`: what follows if they are exactly the elements of `S`, `f`: what follows otherwise -/
def kids (kid : Nat → Ag → Ag) (e f : Ag) (n : Nat) : Nat → Nat → Ag :=
  Nat.rec (motive := fun _ => Nat → Nat → Ag) (fun _ _ => f)
    (fun _ ih q S => sel(Nat.beq q 0, sel(Nat.beq S 0, e, f), (fun c => kid c (ih (q >>' 6) (Nat.xor S (1 <<' c)))) (q &' 63))) n
/-- a new label `c`, if there is one left (`full` = all labels) and if `a` and `b` can have one more neighbour -/
def fresh (full K H Z G s al a b c fa fb : Nat) (r f : Ag) : Ag :=
  sel(Nat.beq (bit Z (64 +' a)) 0, sel(Nat.beq (bit Z (64 +' b)) 0, sel(Nat.beq al full, r,
    sel(Nat.beq (al &' 3 <<' (c &' 62)) 0, sel(Nat.beq (3 <<' (c &' 62) &' full) 0, f, add K H Z (G |' 3 <<' (256 +' (c &' 62))) s a b (c &' 62) 0 1 1 r), f)), r), r)
/-- the neighbours of `a'` and `b'`; a new neighbour `c` of `a` or `b` that is adjacent to one of them gives a path of three edges between antipodes (rule `p3 = 1`) -/
def opp (p3 K al a b : Nat) : Nat := seln(Nat.beq p3 0, 0, al &' (around K (anti a) |' around K (anti b)))
def face2 (p3 full K H Z G s al a b c q : Nat) (na nb fa fb : Nat) (r f : Ag) : Ag :=
  kids (fun c r => sel(Nat.beq (around K c &' opp p3 K al a b) 0, add K H Z G s a b c 0 (Nat.xor 1 (bit nb c)) (Nat.xor 1 (bit na c)) r, r)) (fresh full K H Z G s al a b c fa fb r f) f 18 q (cand Z (last Z G a na) (last Z G b nb) fa fb)
def face1 (p3 full K H Z G s al a b c q : Nat) (r f : Ag) : Ag :=
  sel(Nat.beq (bit K (Nat.mul 64 a +' b)) 0, sel(Nat.beq (bit K (Nat.mul 64 b +' a)) 0, f,
    face2 p3 full K H Z G s al a b c q (nearA K al a) (nearB K al b) (far K Z al a) (far K Z al b) r f), f)
def lab (G : Nat) : Nat := G >>' 256 &' 18446744073709551615
def face (p3 full S q K H Z G s : Nat) (r : Ag) : Ag :=
  face1 p3 full K H Z G s (lab G) (S >>' 3 &' 63) (S >>' 9 &' 63) (S >>' 15 &' 63) q r (Ag.cons K H Z G s r)

/-! ## Degrees -/

/-- `x` and `x'` have the degree `d`; `D` is the largest degree -/
def setG (G x d : Nat) : Nat := G |' (Nat.mul 17 d <<' Nat.mul 4 (x &' 62) |' (G &' 4294967294 <<' (384 +' Nat.mul 32 d)) >>' 1)
def split1 (D K H Z G s x d : Nat) (r : Ag) : Ag :=
  sel(Nat.beq (bit G (385 +' Nat.mul 32 d)) 0,
    (fun Z => sel(Nat.beq (bit Z x) 0, Ag.cons K H Z (setG G x d) s r, r)) (dec Z x (D -' d)), r)
def splits (D K H Z G s x : Nat) (ds : List Nat) (r : Ag) : Ag := List.rec (motive := fun _ => Ag) r (fun d _ ih => split1 D K H Z G s x d ih) ds
def split (D : Nat) (ds : List Nat) (x K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq (dig G x) 0, sel(Nat.beq (bit G (256 +' x)) 0, Ag.cons K H Z G s r, splits D K H Z G s x ds r), Ag.cons K H Z G s r)

/-- the number of steps from `x` around a vertex until `u` comes (`R` = the row of the vertex), 0 if it does not come within `n` steps -/
def turns (R u : Nat) (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ ih x k => seln(Nat.beq x 0, 0, seln(Nat.beq x u, k, ih (R >>' Nat.mul 8 x &' 255) (k +' 1)))) n
def clo1 (D v k K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq k 0, Ag.cons K H Z G s r, sel(Nat.beq (dig G v) 0, split1 D K H Z G s v k r, sel(Nat.beq (dig G v) k, Ag.cons K H Z G s r, r)))
def clo (D v u K H Z G s : Nat) (r : Ag) : Ag :=
  clo1 D v ((fun R => turns R u 12 (R >>' Nat.mul 8 u &' 255) 1) (H >>' Nat.mul 512 v)) K H Z G s r

/-! ## Prices -/

/-- the degrees of the `n` neighbours from `x` on, as digits of a number to the base 16, behind the number `k` -/
def word (R G : Nat) (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ k => k) (fun _ ih x k => ih (R >>' Nat.mul 8 x &' 255) (Nat.mul 16 k +' dig G x)) n
/-- `e = key + 2 ^ 40 * price` -/
def pay2 (B v p K H Z G s : Nat) (r : Ag) : Ag := (fun s => sel(Nat.ble s B, Ag.cons K H Z (G |' 3 <<' (320 +' (v &' 62))) s r, r)) (s +' p)
def pay1 (rd p0 B v u e K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq (bit G (320 +' v)) 0, sel(Nat.beq (e &' 1099511627775) (word (H >>' Nat.mul 512 v) G (dig G v) u (dig G v)),
    pay2 B v (e >>' 40 -' seln(Nat.beq (dig G v) rd, p0, 0)) K H Z G s r, Ag.cons K H Z G s r), Ag.cons K H Z G s r)
def pay (rd p0 dict B S K H Z G s : Nat) (r : Ag) : Ag :=
  pay1 rd p0 B (S >>' 3 &' 63) (S >>' 9 &' 63) (dict >>' Nat.mul 64 (S >>' 15 &' 65535) &' 18446744073709551615) K H Z G s r

/-! ## The loop -/

/-- all known darts have known reverses, but there are fewer than `n` pairs of labels (`few` = `2 ^ (2 n)`) -/
def void (few K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq (K >>' 4096) (Nat.mod K (1 <<' 4096)), sel(Nat.blt (lab G) few, sel(Nat.beq K 0, Ag.cons K H Z G s r, r), Ag.cons K H Z G s r), Ag.cons K H Z G s r)

/-- the numbers of a class: all labels, `2 ^ (2 n)`, largest degree, budget for `n` stars, the degrees, the dictionary; `p3 = 1`: no path of three edges between antipodes;
`rd`, `p0`: the prices of the vertices of degree `rd` are counted without the common part `p0` (the root is the cheapest of them) -/
structure Cls where
  full : Nat
  few : Nat
  D : Nat
  B : Nat
  ds : List Nat
  dict : Nat
  p3 : Nat
  rd : Nat
  p0 : Nat

def step3 (C : Cls) (S k K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq k 5, void C.few K H Z G s r,
    sel(Nat.beq k 6, face C.p3 C.full S (S >>' 21 &' 4398046511103 |' S >>' 67 <<' 42) K H Z G s r, Ag.cons K H Z G s r))
def step2 (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (S k K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq k 3, pay C.rd C.p0 C.dict C.B S K H Z G s r,
    sel(Nat.beq k 4, sel(ok (S >>' 3 &' 2305843009213693951) K H Z G s, r, Ag.cons K H Z G s r), step3 C S k K H Z G s r))
def step1 (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (S k K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq k 1, split C.D C.ds (S >>' 3 &' 63) K H Z G s r, sel(Nat.beq k 2, clo C.D (S >>' 3 &' 63) (S >>' 9 &' 63) K H Z G s r, step2 C ok S k K H Z G s r))
def step (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (S K H Z G s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq (S &' 7) 0, face C.p3 C.full S (S >>' 21 &' 4398046511103) K H Z G s r, step1 C ok S (S &' 7) K H Z G s r)
/-- `f` tokens -/
def go (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (f : Nat) : Nat → Ag → Ag :=
  Nat.rec (motive := fun _ => Nat → Ag → Ag) (fun _ A => A) (fun _ ih S A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun K H Z G s r _ => ih (S >>' 64) (step C ok (S &' 340282366920938463463374607431768211455) K H Z G s r)) A) f
def runs (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (L : List Nat) : Ag → Ag :=
  List.rec (motive := fun _ => Ag → Ag) (fun A => A) (fun S _ ih A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun K H Z G s r _ => ih (go C ok 50 S (Ag.cons K H Z G s r))) A) L
def isNil (A : Ag) : Bool := Ag.rec (motive := fun _ => Bool) true (fun _ _ _ _ _ _ _ => false) A

/-- a unit: the tokens `L` empty the agenda that starts with `A` -/
def unit (C : Cls) (ok : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (L : List Nat) (A : Ag) : Bool := isNil (runs C ok L A)

/-! ## The first state: a vertex of degree `d` with its neighbours -/

/-- `x` gets the degree `d`; `d = 0`: the degree stays open -/
def setA (D x d : Nat) (A : Ag) : Ag := sel(Nat.beq d 0, A, Ag.rec (motive := fun _ => Ag) Ag.nil (fun K H Z G s r _ => sel(Nat.beq (dig G x) 0, split1 D K H Z G s x d r, Ag.cons K H Z G s r)) A)
def sets (D : Nat) (W : List Nat) : Nat → Ag → Ag :=
  List.rec (motive := fun _ => Nat → Ag → Ag) (fun _ A => A) (fun d _ ih x A => ih (x +' 2) (setA D x d A)) W
/-- the face `a b c`, if it is not known -/
def addC (a b c : Nat) (A : Ag) : Ag := Ag.rec (motive := fun _ => Ag) Ag.nil (fun K H Z G s r _ =>
  sel(Nat.beq (bit K (Nat.mul 64 a +' b)) 0, add K H Z G s a b c (Nat.xor 1 (bit (around K a) b)) (Nat.xor 1 (bit (around K b) c)) (Nat.xor 1 (bit (around K c) a)) r, Ag.cons K H Z G s r)) A
/-- the faces `2, x + 2, x`, `n` times, then the face `2, 4, x` -/
def fan (n : Nat) : Nat → Ag → Ag :=
  Nat.rec (motive := fun _ => Nat → Ag → Ag) (fun x A => addC 2 4 x A) (fun _ ih x A => ih (x +' 2) (addC 2 (x +' 2) x A)) n
/-- the labels `2 … 2 d + 3` -/
def start (d Z G : Nat) : Ag := Ag.cons 0 0 Z (G |' (1 <<' (Nat.mul 2 d +' 4) -' 4) <<' 256) 0 Ag.nil
/-- the vertex `2` with the neighbours `4, 6, …`, whose degrees are the letters of `W`; `Z`, `G`: rooms and numbers of the degrees at the start -/
def root (D Z G : Nat) (W : List Nat) : Ag :=
  (fun d => fan (d -' 1) 4 (sets D W 4 (setA D 2 d (start d Z G)))) (List.length W)

end Lines.Gen
