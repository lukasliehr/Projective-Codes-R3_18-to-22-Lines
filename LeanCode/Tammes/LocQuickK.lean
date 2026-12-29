import Tammes.LocFastK

/-! # The check of the contraction passes, in small functions (Init only)

The same numbers as in Tammes/LocFastK.lean, but no nested `fun`: every step of the kernel that puts a value into a function copies the rest of its body, so a long body with many steps costs
the square of its length. Here every value is an argument of a small function, common parts of an expression are arguments that occur several times (the kernel evaluates them once and keeps the result). -/

noncomputable section
namespace Tammes.Loc.K.Ps

/-- evaluate and go on -/
def fv (e : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun n _ => f n) (Nat.add e 1)

/-! ## smaller and larger lanes -/
/-- `X - Y` in the lanes with `X >= Y`, else 0 -/
def mE (H X Y : Nat) : Nat :=
  Nat.land (Nat.sub (Nat.add X H) Y) (Nat.sub (Nat.land (Nat.sub (Nat.add X H) Y) H) (Nat.shiftRight (Nat.land (Nat.sub (Nat.add X H) Y) H) 159))
def mi (H X Y : Nat) : Nat := Nat.sub X (mE H X Y)
def ma (H X Y : Nat) : Nat := Nat.add Y (mE H X Y)

/-! ## the determinant -/
def twL (o : Bool) (a b : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.sub a (Nat.sub a b)) a o
def twH (o : Bool) (a b : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.add b (Nat.sub a b)) a o
def dL3 (oz : Bool) (zu zv x y : Nat) : Nat := twL oz (dN x y zu) (dN x y zv)
def dL2 (oy oz : Bool) (yu yv zu zv x : Nat) : Nat := twL oy (dL3 oz zu zv x yu) (dL3 oz zu zv x yv)
def dH3 (oz : Bool) (zu zv x y : Nat) : Nat := twH oz (dN x y zu) (dN x y zv)
def dH2 (oy oz : Bool) (yu yv zu zv x : Nat) : Nat := twH oy (dH3 oz zu zv x yu) (dH3 oz zu zv x yv)
/-- decreasing in `a`, increasing in `a` -/
def dc (a1 b2 c2 : Nat) : Bool := Nat.ble (Nat.mul b2 c2) (Nat.mul 4294967296 a1)
def ic (a2 b1 c1 : Nat) : Bool := Nat.ble (Nat.mul 4294967296 a2) (Nat.mul b1 c1)
def orB (p q : Bool) : Bool := Bool.rec (motive := fun _ => Bool) q true p
def iN (p : Bool) (a b : Nat) : Nat := Bool.rec (motive := fun _ => Nat) b a p
def qN (o : Bool) (a1 a2 : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.mul (Nat.sub a2 a1) (Nat.sub a2 a1)) 0 o

def he (d r : Nat) : Nat := Nat.div (Nat.add r (Nat.div 340282366920938463463374607431768211456 (Nat.mul d r))) 2
def hen (d n r : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun r => r) (fun _ ih r => ih (he d r)) n r

def dz5 (dl dh r1 r2 r : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  nd (Nat.blt 0 r1) <| nd (Nat.ble (Nat.add (he dl r1) 1) 68719476736) <|
  nd (Nat.ble (Nat.shiftRight (Nat.mul r2 (Nat.sub 1020847100762815390390123822295304634368 (Nat.mul dh (Nat.mul r2 r2)))) 129) 68719476736) <|
  k (Nat.shiftRight (Nat.mul r2 (Nat.sub 1020847100762815390390123822295304634368 (Nat.mul dh (Nat.mul r2 r2)))) 129) (Nat.add (he dl r1) 1) r
def dz4 (dl dh : Nat) (k : Nat → Nat → Nat → Bool) (r : Nat) : Bool := dz5 dl dh (he dl r) (he dh r) r k
def dz3 (s r dl dh : Nat) (k : Nat → Nat → Nat → Bool) : Bool := nd (Nat.blt 0 dl) <| fv (hen (Nat.shiftRight (Nat.add dl dh) 1) s r) (dz4 dl dh k)
def dz2 (s r : Nat) (ox oy oz : Bool) (xu xv qx yu yv qy zu zv qz : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  dz3 s r (Nat.shiftRight (twL ox (dL2 oy oz yu yv zu zv xu) (dL2 oy oz yu yv zu zv xv)) 32)
    (Nat.add (Nat.shiftRight (Nat.add (Nat.mul 4 (twH ox (dH2 oy oz yv yu zv zu xv) (dH2 oy oz yv yu zv zu xu))) (Nat.mul 4294967296 (Nat.add (Nat.add qx qy) qz))) 34) 1) k
def dz1 (x1 x2 y1 y2 z1 z2 s r : Nat) (px py pz ox oy oz : Bool) (k : Nat → Nat → Nat → Bool) : Bool :=
  dz2 s r ox oy oz (iN px x2 x1) (iN px x1 x2) (qN ox x1 x2) (iN py y2 y1) (iN py y1 y2) (qN oy y1 y2) (iN pz z2 z1) (iN pz z1 z2) (qN oz z1 z2) k
def dz0 (x1 x2 y1 y2 z1 z2 s r : Nat) (px py pz : Bool) (k : Nat → Nat → Nat → Bool) : Bool :=
  dz1 x1 x2 y1 y2 z1 z2 s r px py pz (orB px (ic x2 y1 z1)) (orB py (ic y2 x1 z1)) (orB pz (ic z2 x1 y1)) k
/-- bounds of `1/√D`, as `dF` -/
def dQ (x1 x2 y1 y2 z1 z2 s r : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  nd (Nat.blt x2 4294967296) <| nd (Nat.blt y2 4294967296) <| nd (Nat.blt z2 4294967296) <|
  dz0 x1 x2 y1 y2 z1 z2 s r (dc x1 y2 z2) (dc y1 x2 z2) (dc z1 x2 y2) k

/-! ## the lanes -/
def cz6 (hi r : Nat) (k : Nat → Nat → Nat → Bool) (lo : Nat) : Bool := fv hi fun hi => k lo hi r

/-! A corner on one piece as one expression with common parts (the structured form is in Tammes/LocQuick.lean).

`putx x := v` puts `v` in the place of `x` (no `let`, no `fun`): the kernel copies the expression once, with its common parts, instead of once for each value. -/
macro "putx " x:ident " := " v:term : tactic => `(tactic| (refine (?_ : Nat → Bool) $v; intro $x:ident))
macro "minmaxx " a:ident b:ident " := " H:ident ", " X:term ", " Y:term : tactic =>
  `(tactic| (putx d := Nat.sub (Nat.add $X $H) $Y; putx c := Nat.land d $H; putx e := Nat.land d (Nat.sub c (Nat.shiftRight c 159)); putx $a := Nat.sub $X e; putx $b := Nat.add $Y e))

def cy0 (H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 : Nat) (k : Nat → Nat → Nat → Bool) (sl sh r : Nat) : Bool := by
  putx dy := Nat.sub y2 y1
  putx dz := Nat.sub z2 z1
  putx s := Nat.add y2 z2
  putx n1 := Nat.sub 18446744073709551616 (Nat.mul x1 x1)
  putx k1 := Nat.div 1267650600228229401496703205376 n1
  putx s1 := Nat.div (Nat.mul (Nat.add x1 x1) 147573952589676412928) n1
  putx n2 := Nat.sub 18446744073709551616 (Nat.mul x1 x2)
  putx k2 := Nat.div 1267650600228229401496703205376 n2
  putx s2 := Nat.div (Nat.mul (Nat.add x1 x2) 147573952589676412928) n2
  putx n3 := Nat.sub 18446744073709551616 (Nat.mul x2 x2)
  putx k3 := Nat.div 1267650600228229401496703205376 n3
  putx s3 := Nat.div (Nat.mul (Nat.add x2 x2) 147573952589676412928) n3
  putx o1 := Nat.mul h (Nat.sub (Nat.mul 3 k1) s1)
  putx o2 := Nat.mul h (Nat.sub (Nat.mul 3 k2) s2)
  putx o3 := Nat.mul h (Nat.sub (Nat.mul 3 k3) s3)
  putx t1 := Nat.mul (Nat.mul h2 k1) one
  putx t2 := Nat.mul (Nat.mul h2 k2) one
  putx t3 := Nat.mul (Nat.mul h2 k3) one
  putx A1 := Nat.sub (Nat.add (Nat.mul k1 Wb) t1) (Nat.mul s1 Wc)
  putx B1 := Nat.sub (Nat.add (Nat.mul k1 Wc) t1) (Nat.mul s1 Wb)
  putx A2 := Nat.sub (Nat.add (Nat.mul k2 Wb) t2) (Nat.mul s2 Wc)
  putx B2 := Nat.sub (Nat.add (Nat.mul k2 Wc) t2) (Nat.mul s2 Wb)
  putx A3 := Nat.sub (Nat.add (Nat.mul k3 Wb) t3) (Nat.mul s3 Wc)
  putx B3 := Nat.sub (Nat.add (Nat.mul k3 Wc) t3) (Nat.mul s3 Wb)
  minmaxx a1 a1' := H, (Nat.add (Nat.mul y1 A1) (Nat.mul (Nat.mul o1 dy) one)), (Nat.mul y2 A1)
  minmaxx b1 b1' := H, (Nat.add (Nat.mul z1 B1) (Nat.mul (Nat.mul o1 dz) one)), (Nat.mul z2 B1)
  minmaxx a2 a2' := H, (Nat.add (Nat.mul y1 A2) (Nat.mul (Nat.mul o2 dy) one)), (Nat.mul y2 A2)
  minmaxx b2 b2' := H, (Nat.add (Nat.mul z1 B2) (Nat.mul (Nat.mul o2 dz) one)), (Nat.mul z2 B2)
  minmaxx a3 a3' := H, (Nat.add (Nat.mul y1 A3) (Nat.mul (Nat.mul o3 dy) one)), (Nat.mul y2 A3)
  minmaxx b3 b3' := H, (Nat.add (Nat.mul z1 B3) (Nat.mul (Nat.mul o3 dz) one)), (Nat.mul z2 B3)
  putx e1 := Nat.mul (Nat.sub 316912650057057350374175801344 (Nat.mul o1 s)) one
  putx e2 := Nat.mul (Nat.sub 316912650057057350374175801344 (Nat.mul o2 s)) one
  putx e3 := Nat.mul (Nat.sub 316912650057057350374175801344 (Nat.mul o3 s)) one
  minmaxx l4 _u4 := H, (Nat.add (Nat.add a1 b1) e1), (Nat.add (Nat.add a2 b2) e2)
  minmaxx l5 _u5 := H, l4, (Nat.add (Nat.add a3 b3) e3)
  minmaxx _l6 h4 := H, (Nat.add (Nat.add a1' b1') e1), (Nat.add (Nat.add a2' b2') e2)
  minmaxx _l7 h5 := H, h4, (Nat.add (Nat.add a3' b3') e3)
  putx lo := Nat.land (Nat.shiftRight (Nat.sub (Nat.add l5 cl) WA) 36) M
  putx hi := Nat.land (Nat.shiftRight (Nat.sub (Nat.add h5 ch) WA) 36) M
  putx c1 := Nat.mul (Nat.sub 1267650600228229401496703205376 (Nat.mul 4611686018427387904 sl)) one
  putx c2 := Nat.mul (Nat.sub 1267650600228229401496703205376 (Nat.mul 4611686018427387904 sh)) one
  minmaxx l8 _u8 := H, (Nat.add (Nat.mul sl lo) c1), (Nat.add (Nat.mul sh lo) c2)
  minmaxx _l9 h9 := H, (Nat.add (Nat.mul sl hi) c1), (Nat.add (Nat.mul sh hi) c2)
  exact nd (Nat.ble k1 549755813888) <| nd (Nat.ble k2 549755813888) <| nd (Nat.ble k3 549755813888) <| fv l8 (cz6 h9 r k)
/-- a corner on one piece, as `cellF` -/
def cellR (H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 s r : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  dQ x1 x2 y1 y2 z1 z2 s r (cy0 H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 k)

/-! ## pieces, corners, edges, passes: as in Tammes/LocFastK.lean -/
def pq2 (ih : Nat → Nat → Nat → Nat → Bool) (U hi r L : Nat) : Bool := fv (Nat.add U hi) (ih 2 r L)
def pq1 (ih : Nat → Nat → Nat → Nat → Bool) (L U lo hi r : Nat) : Bool := fv (Nat.add L lo) (pq2 ih U hi r)
def piecesQ (H one M h h2 cl ch Wb Wc WA : Nat) (a1 a2 b1 b2 c1 c2 : Nat → Nat) (j s r L U : Nat) (k : Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ _ L U => k L U)
    (fun j ih s r L U => cellR H one M h h2 cl ch Wb Wc WA (a1 j) (a2 j) (b1 j) (b2 j) (c1 j) (c2 j) s r (pq1 ih L U)) j s r L U

/-! the ends of the interval of an edge on the piece `j` -/
def atA (n a p j : Nat) : Nat := Nat.div (Nat.add p (Nat.mul j a)) n
def atB (n b p j : Nat) : Nat := Nat.div (Nat.sub p (Nat.mul j b)) n
def atC (v _j : Nat) : Nat := v
def gA (g : (Nat → Nat) → Bool) (n a p : Nat) : Bool := g (atA n a p)
def gB (g : (Nat → Nat) → Bool) (n b p : Nat) : Bool := g (atB n b p)
def gC (g : (Nat → Nat) → Bool) (v : Nat) : Bool := g (atC v)
/-- the edge moves on this part: lower, upper end -/
def mvL (n x : Nat) (d : Int) (g : (Nat → Nat) → Bool) : Bool := Int.rec (motive := fun _ => Bool) (fun a => fv (Nat.mul n x) (gA g n a))
  (fun b => nd (Nat.ble (Nat.mul (Nat.add n 1) (Nat.add b 1)) (Nat.mul n x)) (fv (Nat.sub (Nat.mul n x) (Nat.add b 1)) (gB g n (Nat.add b 1)))) d
def mvH (n x : Nat) (d : Int) (g : (Nat → Nat) → Bool) : Bool := Int.rec (motive := fun _ => Bool) (fun a => fv (Nat.add (Nat.mul n x) (Nat.add a (Nat.sub n 1))) (gA g n a))
  (fun b => nd (Nat.ble (Nat.mul n (Nat.add b 1)) (Nat.mul n x)) (fv (Nat.add (Nat.mul n x) (Nat.sub n 1)) (gB g n (Nat.add b 1)))) d
/-- it has moved before -/
def adN (x : Nat) (d : Int) (g : (Nat → Nat) → Bool) : Bool := Int.rec (motive := fun _ => Bool) (fun a => fv (Nat.add x a) (gC g))
  (fun b => nd (Nat.ble (Nat.add b 1) x) (fv (Nat.sub x (Nat.add b 1)) (gC g))) d
def enMvL (n x2 : Nat) (d2 : Int) (f : (Nat → Nat) → (Nat → Nat) → Bool) (a : Nat → Nat) : Bool := mvH n x2 d2 (f a)
def enAdL (x2 : Nat) (d2 : Int) (f : (Nat → Nat) → (Nat → Nat) → Bool) (a : Nat → Nat) : Bool := adN x2 d2 (f a)
def enMv (n x1 x2 : Nat) (d : Iv) (f : (Nat → Nat) → (Nat → Nat) → Bool) : Bool := Iv.rec (motive := fun _ => Bool) (fun d1 d2 => mvL n x1 d1 (enMvL n x2 d2 f)) d
def enAd (x1 x2 : Nat) (d : Iv) (f : (Nat → Nat) → (Nat → Nat) → Bool) : Bool := Iv.rec (motive := fun _ => Bool) (fun d1 d2 => adN x1 d1 (enAdL x2 d2 f)) d
def enN (k ku : Bool) (d : Iv) (n : Nat) (f : (Nat → Nat) → (Nat → Nat) → Bool) (x1 x2 : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (enMv n x1 x2 d f) (f (atC x1) (atC x2)) ku) (Bool.rec (motive := fun _ => Bool) (enAd x1 x2 d f) (enMv n x1 x2 d f) ku) k
/-- both ends, as `ends2` -/
def endsQ (k ku : Bool) (x d : Iv) (n : Nat) (f : (Nat → Nat) → (Nat → Nat) → Bool) : Bool :=
  Iv.rec (motive := fun _ => Bool) (fun x1 x2 => Int.rec (motive := fun _ => Bool) (fun x1 => Int.rec (motive := fun _ => Bool) (fun x2 => enN k ku d n f x1 x2) (fun _ => false) x2) (fun _ => false) x1) x

def nthN (l : List Nat) (i : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun x _ ih i => Nat.rec (motive := fun _ => Nat) x (fun i _ => ih i) i) l i
def nthI (l : List Iv) (i : Nat) : Iv :=
  List.rec (motive := fun _ => Nat → Iv) (fun _ => ⟨0, 0⟩) (fun x _ ih i => Nat.rec (motive := fun _ => Iv) x (fun i _ => ih i) i) l i

def kq4 (H one M h h2 cl ch Wb Wc n L U : Nat) (k : Nat → Nat → Bool) (a1 a2 b1 b2 : Nat → Nat) (WA : Nat) (c1 c2 : Nat → Nat) : Bool :=
  piecesQ H one M h h2 cl ch Wb Wc WA a1 a2 b1 b2 c1 c2 n 6 8589934592 L U k
def kq3 (H one M h h2 cl ch Wb Wc WA : Nat) (kx kz : Bool) (z dz : Iv) (n L U : Nat) (k : Nat → Nat → Bool) (a1 a2 b1 b2 : Nat → Nat) : Bool :=
  endsQ kx kz z dz n (kq4 H one M h h2 cl ch Wb Wc n L U k a1 a2 b1 b2 WA)
def kq2 (H one M h h2 cl ch Wb Wc WA : Nat) (kx ky kz : Bool) (y z dy dz : Iv) (n L U : Nat) (k : Nat → Nat → Bool) (a1 a2 : Nat → Nat) : Bool :=
  endsQ kx ky y dy n (kq3 H one M h h2 cl ch Wb Wc WA kx kz z dz n L U k a1 a2)
def kq1 (H one M h h2 cl ch Wb Wc : Nat) (kx ky kz : Bool) (x y z dx dy dz : Iv) (n L U : Nat) (k : Nat → Nat → Bool) (WA : Nat) : Bool :=
  endsQ kx kx x dx n (kq2 H one M h h2 cl ch Wb Wc WA kx ky kz y z dy dz n L U k)
def kq0 (H one M h h2 cl ch : Nat) (cs : List Nat) (st : List Iv) (n L U : Nat) (k : Nat → Nat → Bool) (ix iy iz : Nat) (t : Cor) : Bool :=
  Cor.rec (motive := fun _ => Bool) (fun a b c x y z _ _ _ kx ky kz =>
    fv (Nat.mul 295147905179352825856 (nthN cs a)) (kq1 H one M h h2 cl ch (nthN cs b) (nthN cs c) kx ky kz x y z (nthI st ix) (nthI st iy) (nthI st iz) n L U k)) t
/-- a corner, as `corF` -/
def corQ (H one M h h2 cl ch : Nat) (cs : List Nat) (t : Tm) (st : List Iv) (n L U : Nat) (k : Nat → Nat → Bool) : Bool :=
  Tm.rec (motive := fun _ => Bool) (fun t ix iy iz => kq0 H one M h h2 cl ch cs st n L U k ix iy iz t) t

/-- the ends of the product with a number of any sign, as `endL` -/
def eX (one b JL JU : Nat) (e : Int) : Nat := Int.rec (motive := fun _ => Nat)
  (fun n => Nat.add (Nat.mul n JL) (Nat.mul (Nat.sub 1393796574908163946345982392040522594123776 (Nat.mul n b)) one))
  (fun n => Nat.sub (Nat.mul (Nat.add 1393796574908163946345982392040522594123776 (Nat.mul (Nat.add n 1) b)) one) (Nat.mul (Nat.add n 1) JU)) e
def eO (e : Int) : Bool := Int.rec (motive := fun _ => Bool) (fun n => Nat.ble n 4294967296) (fun n => Nat.ble n 4294967295) e
def kR (k : List Rec → Nat → Nat → Bool) (r : Rec) (R : List Rec) (L U : Nat) : Bool := k (r :: R) L U
def eq7 (ih : Nat → Nat → (List Rec → Nat → Nat → Bool) → Bool) (k : List Rec → Nat → Nat → Bool) (L U : Nat) : Bool := ih L U k
def eq6 (ih : Nat → Nat → (List Rec → Nat → Nat → Bool) → Bool) (U : Nat) (k : List Rec → Nat → Nat → Bool) (L : Nat) : Bool := fv U (eq7 ih k L)
def eq5 (ih : Nat → Nat → (List Rec → Nat → Nat → Bool) → Bool) (L U : Nat) (k : List Rec → Nat → Nat → Bool) (jl ju pl pu : Nat) : Bool := fv (Nat.add L pl) (eq6 ih (Nat.add U pu) (kR k ⟨jl, ju, pl, pu⟩))
def eq4 (ih : Nat → Nat → (List Rec → Nat → Nat → Bool) → Bool) (L U : Nat) (k : List Rec → Nat → Nat → Bool) (jl ju pu pl : Nat) : Bool := fv pu (eq5 ih L U k jl ju pl)
def eq3 (H one b : Nat) (ih : Nat → Nat → (List Rec → Nat → Nat → Bool) → Bool) (L U : Nat) (k : List Rec → Nat → Nat → Bool) (jl ju : Nat) (d : Iv) : Bool :=
  nd (eO d.lo) <| nd (eO d.hi) <| fv (mi H (eX one b jl ju d.lo) (eX one b jl ju d.hi)) (eq4 ih L U k jl ju (ma H (eX one b ju jl d.lo) (eX one b ju jl d.hi)))
def eq2 (H one b : Nat) (d : Iv) (ih : Nat → Nat → (List Rec → Nat → Nat → Bool) → Bool) (L U : Nat) (k : List Rec → Nat → Nat → Bool) (jl ju : Nat) : Bool := ivC d (eq3 H one b ih L U k jl ju)
def eq1 (H one M h h2 cl ch b : Nat) (cs : List Nat) (st : List Iv) (n : Nat) (e : Tm × Tm) (ih : Nat → Nat → (List Rec → Nat → Nat → Bool) → Bool) (L U : Nat) (k : List Rec → Nat → Nat → Bool) (x y : Nat) : Bool :=
  corQ H one M h h2 cl ch cs e.2 st n x y (eq2 H one b (nthI st e.1.ix) ih L U k)
def edgesQ (H one M h h2 cl ch b : Nat) (cs : List Nat) (st : List Iv) (n : Nat) (es : List (Tm × Tm)) (L U : Nat) (k : List Rec → Nat → Nat → Bool) : Bool :=
  List.rec (motive := fun _ => Nat → Nat → (List Rec → Nat → Nat → Bool) → Bool) (fun L U k => k [] L U)
    (fun e _ ih L U k => corQ H one M h h2 cl ch cs e.1 st n 0 0 (eq1 H one M h h2 cl ch b cs st n e ih L U k)) es L U k

/-- one pass from the state `st`, as `Pass.runF` -/
def Pass.runQ (N m : Nat) (es : List (Tm × Tm)) (p : Pass) (st : List Iv) (k : List Iv → Bool) : Bool :=
  nd (Nat.blt 0 p.n) <| nd (Nat.ble p.n 16) <| nd (Nat.blt 0 m) <| nd (Nat.ble m 25) <| nd (Nat.ble es.length 256) <| nd (Nat.blt 0 p.rows.length) <|
  fc (ones p.rows) fun one => fc (Nat.mul HB one) fun H => fc (Nat.mul 21267647932558653966460912964485513215 one) fun M =>
  fc (Nat.pow 2 (Nat.sub m 1)) fun h => fc (Nat.mul (Nat.mul 2 p.n) 1267650600228229401496703205376) fun b =>
  fc (Nat.mul (Nat.mul h 295147905162172956672) one) fun cl => fc (Nat.mul (Nat.add (Nat.mul h 295147905196532695040) 68719476735) one) fun ch =>
  fc (Nat.mul 2 h) fun h2 =>
  colsC m p.rows (List.range N) fun cs => edgesQ H one M h h2 cl ch b cs st p.n es 0 0 fun R L U =>
  fc (Nat.mul 1393796574908163946345982392040522594123776 (Nat.sub es.length 1)) fun c =>
  nd (all (upOk R L U b c st p.rows.length) p.ups) <| stC (p.ups.foldl upd st) k
def runsQ (N m : Nat) (es : List (Tm × Tm)) (fin : List Iv → Bool) (l : List Pass) (st : List Iv) : Bool :=
  List.rec (motive := fun _ => List Iv → Bool) fin (fun p _ ih st => p.runQ N m es st ih) l st

end Tammes.Loc.K.Ps

/-- all passes from one start state, with small functions -/
def Tammes.Loc.K.Frame.quick (F : Tammes.Loc.K.Frame) (start : List Tammes.Loc.K.Iv) (l : List Tammes.Loc.K.Ps.Pass) (fin : List Tammes.Loc.K.Iv → Bool) : Bool :=
  Tammes.Loc.K.subs F.big start && Tammes.Loc.K.Ps.runsQ F.N F.m F.es fin l start
end
