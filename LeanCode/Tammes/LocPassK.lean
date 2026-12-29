import Tammes.LocBoxK

/-! # Contraction steps, packed: checker (Init only)

One pass: all rows start from the same state, one number holds one entry for every row (lanes of 160 bits). A row `W` holds the weights `w + 2^(m-1)` in fields of `m` bits.
For every corner and piece the twelve control points give twelve numbers; minimum and maximum are formed in all lanes at once (`mm`). -/

noncomputable section
namespace Tammes.Loc.K.Ps

/-! ## evaluation in the right order -/
def fc {α : Type} (e : Nat) (f : Nat → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f n) (Nat.add e 1)
def fcI {α : Type} (e : Int) (f : Int → α) : α := Int.rec (motive := fun _ => α) (fun n => fc n fun n => f (Int.ofNat n)) (fun n => fc n fun n => f (Int.negSucc n)) e
def nd (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
def leI (a b : Int) : Bool := Int.rec (motive := fun _ => Bool) (fun _ => true) (fun _ => false) (Int.sub b a)
def ltI (a b : Int) : Bool := Int.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => true) (Int.sub a b)
def mnI (a b : Int) (k : Int → Bool) : Bool := Bool.rec (motive := fun _ => Bool) (k b) (k a) (leI a b)
def mxI (a b : Int) (k : Int → Bool) : Bool := Bool.rec (motive := fun _ => Bool) (k a) (k b) (leI a b)

/-! ## lanes -/
def B : Nat := 1461501637330902918203684832716283019655932542976
def HB : Nat := 730750818665451459101842416358141509827966271488
def ones : List Nat → Nat
  | [] => 0
  | _ :: l => Nat.add 1 (Nat.mul B (ones l))
/-- the weights of the vertex `v` -/
def col (m v : Nat) : List Nat → Nat
  | [] => 0
  | W :: l => Nat.add (Nat.mod (Nat.shiftRight W (Nat.mul m v)) (Nat.pow 2 m)) (Nat.mul B (col m v l))
/-- minimum and maximum in every lane; `H`: the highest bits -/
def mm (H X Y : Nat) (k : Nat → Nat → Bool) : Bool :=
  fc (Nat.sub (Nat.add X H) Y) fun d => fc (Nat.land d H) fun c => fc (Nat.land d (Nat.sub c (Nat.shiftRight c 159))) fun e =>
  fc (Nat.sub X e) fun a => fc (Nat.add Y e) fun b => k a b

/-! ## a cell: control points and the inverse square root -/
def dv (x y z : Int) : Int := Int.sub (Int.add 79228162514264337593543950336 (Int.mul 2 (Int.mul (Int.mul x y) z))) (Int.mul 4294967296 (Int.add (Int.add (Int.mul x x) (Int.mul y y)) (Int.mul z z)))
def nw (d : Int) : Nat → Int → (Int → Bool) → Bool
  | 0, r, k => k r
  | n + 1, r, k => fcI (Int.ediv (Int.add r (Int.ediv 1461501637330902918203684832716283019655932542976 (Int.mul d r))) 2) fun r => nw d n r k
def sq (x : Iv) : Int := Int.mul (Int.sub x.hi x.lo) (Int.sub x.hi x.lo)
def inC (x : Iv) : Bool := nd (ltI (-4294967296) x.lo) (nd (leI x.lo x.hi) (ltI x.hi 4294967296))
/-- the bounds of `D` and of `1/√D`; `boxOk` in the order of evaluation -/
def dC (x y z : Iv) (k : Nat → Nat → Bool) : Bool :=
  nd (inC x) <| nd (inC y) <| nd (inC z) <|
  fcI (dv x.lo y.lo z.lo) fun a => fcI (dv x.lo y.lo z.hi) fun b => fcI (dv x.lo y.hi z.lo) fun c => fcI (dv x.lo y.hi z.hi) fun d =>
  fcI (dv x.hi y.lo z.lo) fun e => fcI (dv x.hi y.lo z.hi) fun f => fcI (dv x.hi y.hi z.lo) fun g => fcI (dv x.hi y.hi z.hi) fun h =>
  mnI a b fun p => mnI c d fun q => mnI p q fun p => mnI e f fun q => mnI g h fun r => mnI q r fun q => mnI p q fun lo =>
  mxI a b fun p => mxI c d fun q => mxI p q fun p => mxI e f fun q => mxI g h fun r => mxI q r fun q => mxI p q fun hi =>
  fcI (Int.add (Int.mul 4 hi) (Int.mul 4294967296 (Int.add (Int.add (sq x) (sq y)) (sq z)))) fun hi =>
  nd (ltI 0 lo) <| nw lo 6 8589934592 fun r => nw (Int.ediv hi 4) 6 8589934592 fun s =>
  fcI (Int.add r 2) fun r => fcI (Int.sub s 2) fun s =>
  Int.rec (motive := fun _ => Bool) (fun sh => Int.rec (motive := fun _ => Bool) (fun sl =>
    nd (ltI 0 (Int.ofNat sh)) <| nd (leI 1461501637330902918203684832716283019655932542976 (Int.mul (Int.mul (Int.ofNat sh) (Int.ofNat sh)) lo)) <|
    nd (leI (Int.mul (Int.mul (Int.ofNat sl) (Int.ofNat sl)) hi) 5846006549323611672814739330865132078623730171904) <|
    nd (Nat.ble sh 68719476736) <| nd (Nat.ble sl 68719476736) <| k sl sh) (fun _ => false) s) (fun _ => false) r

/-- one group of four control points, given to `k` as two pairs; `y1 = 2 sc y.lo` and so on -/
def grp (u v : Int) (y z : Iv) (y1 y2 z1 z2 : Int) (k : Int × Int → Int × Int → Int × Int → Int × Int → Bool) : Bool :=
  fcI (Int.add u v) fun s => fcI (Int.mul 2 (Int.sub 18446744073709551616 (Int.mul u v))) fun q =>
  fcI (Int.mul s y.lo) fun a1 => fcI (Int.mul s y.hi) fun a2 => fcI (Int.mul s z.lo) fun b1 => fcI (Int.mul s z.hi) fun b2 =>
  k (Int.ediv (Int.mul (Int.sub y1 b1) 4294967296) q, Int.ediv (Int.mul (Int.sub z1 a1) 4294967296) q)
    (Int.ediv (Int.mul (Int.sub y1 b2) 4294967296) q, Int.ediv (Int.mul (Int.sub z2 a1) 4294967296) q)
    (Int.ediv (Int.mul (Int.sub y2 b1) 4294967296) q, Int.ediv (Int.mul (Int.sub z1 a2) 4294967296) q)
    (Int.ediv (Int.mul (Int.sub y2 b2) 4294967296) q, Int.ediv (Int.mul (Int.sub z2 a2) 4294967296) q)

/-- a coordinate of a control point plus `2^35` -/
def bi (e : Int) (k : Nat → Bool) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun n => fc n fun n => nd (Nat.ble n 68719476736) (k n)) (fun _ => false) (Int.add e 34359738368)
/-- the linear function of a control point in all lanes; `h = 2^(m-1)` -/
def lane (one h Wb Wc : Nat) (p : Int × Int) (k : Nat → Bool) : Bool :=
  bi p.1 fun a => bi p.2 fun b => fc (Nat.add (Nat.add (Nat.mul a Wb) (Nat.mul b Wc)) (Nat.mul (Nat.mul h (Nat.sub 137438953472 (Nat.add a b))) one)) k
/-- minimum and maximum of four control points, starting with `lo, hi` -/
def four (H one h Wb Wc : Nat) (p q r s : Int × Int) (k : Nat → Nat → Bool) : Bool :=
  lane one h Wb Wc p fun p => lane one h Wb Wc q fun q => lane one h Wb Wc r fun r => lane one h Wb Wc s fun s =>
  mm H p q fun a b => mm H r s fun c d => mm H a c fun lo _ => mm H b d fun _ hi => k lo hi

/-- a corner on one piece: lower and upper bounds of its part of the coefficient, plus `2^100`, in all lanes; `D`: see `cor` -/
def cellL (H one h Wb Wc D : Nat) (x y z : Iv) (k : Nat → Nat → Bool) : Bool :=
  dC x y z fun sl sh =>
  fcI (Int.mul 8589934592 y.lo) fun y1 => fcI (Int.mul 8589934592 y.hi) fun y2 => fcI (Int.mul 8589934592 z.lo) fun z1 => fcI (Int.mul 8589934592 z.hi) fun z2 =>
  grp x.lo x.lo y z y1 y2 z1 z2 fun p q r s => four H one h Wb Wc p q r s fun l1 h1 =>
  grp x.lo x.hi y z y1 y2 z1 z2 fun p q r s => four H one h Wb Wc p q r s fun l2 h2 =>
  grp x.hi x.hi y z y1 y2 z1 z2 fun p q r s => four H one h Wb Wc p q r s fun l3 h3 =>
  mm H l1 l2 fun lo _ => mm H lo l3 fun lo _ => mm H h1 h2 fun _ hi => mm H hi h3 fun _ hi =>
  fc (Nat.sub (Nat.add lo (Nat.mul (Nat.sub (Nat.add 4611686018427387904 (Nat.mul h 4294967296)) (Nat.mul 2 h)) one)) D) fun lo =>
  fc (Nat.sub (Nat.add hi (Nat.mul (Nat.add (Nat.add 4611686018427387904 (Nat.mul h 4294967296)) (Nat.mul 2 h)) one)) D) fun hi =>
  fc (Nat.mul (Nat.sub 1267650600228229401496703205376 (Nat.mul 4611686018427387904 sl)) one) fun c1 =>
  fc (Nat.mul (Nat.sub 1267650600228229401496703205376 (Nat.mul 4611686018427387904 sh)) one) fun c2 =>
  mm H (Nat.add (Nat.mul lo sl) c1) (Nat.add (Nat.mul lo sh) c2) fun lo _ =>
  mm H (Nat.add (Nat.mul hi sl) c1) (Nat.add (Nat.mul hi sh) c2) fun _ hi => k lo hi

/-- an edge on a piece, evaluated -/
def ivC (a : Iv) (k : Iv → Bool) : Bool := fcI a.lo fun x => fcI a.hi fun y => k ⟨x, y⟩
/-- the pieces `j, ..., 1` of a corner; sums of all pieces and corners before -/
def pieces (H one h Wb Wc D : Nat) (t : Tm) (st : List Iv) (n : Nat) : Nat → Nat → Nat → (Nat → Nat → Bool) → Bool
  | 0, L, U, k => k L U
  | j + 1, L, U, k =>
    ivC (mvs t.k.kx t.k.kx t.k.x (st.getD t.ix ⟨0, 0⟩) j n) fun x => ivC (mvs t.k.kx t.k.ky t.k.y (st.getD t.iy ⟨0, 0⟩) j n) fun y =>
    ivC (mvs t.k.kx t.k.kz t.k.z (st.getD t.iz ⟨0, 0⟩) j n) fun z =>
    cellL H one h Wb Wc D x y z fun lo hi => fc (Nat.add L lo) fun L => fc (Nat.add U hi) fun U => pieces H one h Wb Wc D t st n j L U k
/-- a corner; `D`: the constants of the lanes: `2^35 (wb + wc) + 2^36 h + sc wa` -/
def cor (H one h : Nat) (cs : List Nat) (t : Tm) (st : List Iv) (n L U : Nat) (k : Nat → Nat → Bool) : Bool :=
  fc (cs.getD t.k.b 0) fun Wb => fc (cs.getD t.k.c 0) fun Wc =>
  fc (Nat.add (Nat.add (Nat.mul 34359738368 (Nat.add Wb Wc)) (Nat.mul (Nat.mul h 68719476736) one)) (Nat.mul 4294967296 (cs.getD t.k.a 0))) fun D =>
  pieces H one h Wb Wc D t st n n L U k

/-! ## the products with the changes of the edges -/
/-- `J e` for one end `e` of an interval, plus `2^140`; `b`: what was added to `J` -/
def endL (one b JL JU : Nat) (e : Int) (k : Nat → Nat → Bool) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun n => nd (Nat.ble n 4294967296) <| fc (Nat.mul (Nat.sub 1393796574908163946345982392040522594123776 (Nat.mul n b)) one) fun c =>
      fc (Nat.add (Nat.mul n JL) c) fun x => fc (Nat.add (Nat.mul n JU) c) fun y => k x y)
    (fun n => nd (Nat.ble n 4294967295) <| fc (Nat.mul (Nat.add 1393796574908163946345982392040522594123776 (Nat.mul (Nat.add n 1) b)) one) fun c =>
      fc (Nat.sub c (Nat.mul (Nat.add n 1) JU)) fun x => fc (Nat.sub c (Nat.mul (Nat.add n 1) JL)) fun y => k x y) e

/-- the numbers of an edge: bounds of the coefficient, bounds of the product -/
structure Rec where
  jl : Nat
  ju : Nat
  pl : Nat
  pu : Nat

def edges (H one h b : Nat) (cs : List Nat) (st : List Iv) (n : Nat) : List (Tm × Tm) → Nat → Nat → (List Rec → Nat → Nat → Bool) → Bool
  | [], L, U, k => k [] L U
  | e :: l, L, U, k =>
    cor H one h cs e.1 st n 0 0 fun x y => cor H one h cs e.2 st n x y fun jl ju =>
    ivC (st.getD e.1.ix ⟨0, 0⟩) fun d => endL one b jl ju d.lo fun a1 b1 => endL one b jl ju d.hi fun a2 b2 =>
    mm H a1 a2 fun pl _ => mm H b1 b2 fun _ pu => fc (Nat.add L pl) fun L => fc (Nat.add U pu) fun U =>
    edges H one h b cs st n l L U fun R L U => k (⟨jl, ju, pl, pu⟩ :: R) L U

/-! ## the new bounds -/
def gt (r X : Nat) : Nat := Nat.mod (Nat.shiftRight X (Nat.mul 160 r)) B
/-- row `r`, edge `i`, upper (`true`) or lower end, new value -/
structure Up where
  r : Nat
  i : Nat
  s : Bool
  v : Int

/-- the row `r` excludes the values between the new and the old end; `b` as in `endL`, `c = 2^140 * (number of edges - 1)` -/
def upOk (R : List Rec) (L U b c : Nat) (st : List Iv) (len : Nat) (p : Up) : Bool :=
  nd (Nat.blt p.r len) <|
  let R := R.getD p.i ⟨0, 0, 0, 0⟩; let d := st.getD p.i ⟨0, 0⟩
  fcI (Int.sub (Int.ofNat (gt p.r L)) (Int.ofNat (Nat.add (gt p.r R.pl) c))) fun lo => fcI (Int.sub (Int.ofNat (gt p.r U)) (Int.ofNat (Nat.add (gt p.r R.pu) c))) fun hi =>
  fcI (Int.sub (Int.ofNat (gt p.r R.jl)) (Int.ofNat b)) fun jl => fcI (Int.sub (Int.ofNat (gt p.r R.ju)) (Int.ofNat b)) fun ju =>
  let A := imul ⟨jl, ju⟩ (match p.s with | true => ⟨p.v, d.hi⟩ | false => ⟨d.lo, p.v⟩)
  lt 0 (A.lo + lo) || lt (A.hi + hi) 0
def upd (st : List Iv) (p : Up) : List Iv := match p.s with | true => setHi st p.i p.v | false => setLo st p.i p.v
def stC : List Iv → (List Iv → Bool) → Bool
  | [], k => k []
  | d :: l, k => ivC d fun d => stC l fun l => k (d :: l)

/-- `n`: pieces; `rows`; `ups`: new bounds -/
structure Pass where
  n : Nat
  rows : List Nat
  ups : List Up

def colsC (m : Nat) (rows : List Nat) : List Nat → (List Nat → Bool) → Bool
  | [], k => k []
  | v :: l, k => fc (col m v rows) fun c => colsC m rows l fun cs => k (c :: cs)

/-- one pass from the state `st`; `N`: number of vertices -/
def Pass.run (N m : Nat) (es : List (Tm × Tm)) (p : Pass) (st : List Iv) (k : List Iv → Bool) : Bool :=
  nd (Nat.blt 0 p.n) <| nd (Nat.ble p.n 16) <| nd (Nat.blt 0 m) <| nd (Nat.ble m 25) <| nd (Nat.ble es.length 256) <|
  fc (ones p.rows) fun one => fc (Nat.mul HB one) fun H => fc (Nat.pow 2 (Nat.sub m 1)) fun h => fc (Nat.mul (Nat.mul 2 p.n) 1267650600228229401496703205376) fun b =>
  colsC m p.rows (List.range N) fun cs => edges H one h b cs st p.n es 0 0 fun R L U =>
  fc (Nat.mul 1393796574908163946345982392040522594123776 (Nat.sub es.length 1)) fun c =>
  nd (all (upOk R L U b c st p.rows.length) p.ups) <| stC (p.ups.foldl upd st) k
def runs (N m : Nat) (es : List (Tm × Tm)) (fin : List Iv → Bool) : List Pass → List Iv → Bool
  | [], st => fin st
  | p :: l, st => p.run N m es st fun st => runs N m es fin l st

end Ps

/-- all passes from one start state -/
def Frame.pass (F : Frame) (start : List Iv) (l : List Ps.Pass) (fin : List Iv → Bool) : Bool := subs F.big start && Ps.runs F.N F.m F.es fin l start

end Tammes.Loc.K
