module

public import Tammes.FaceTabK

/-! # Faster checker for the tables: natural numbers only (Init only)

The kernel multiplies, adds, subtracts and shifts natural numbers directly (about 1 µs for each operation), an operation of `Int` costs 13 to 32 µs (measured).
Here the integer `m` is the natural number `m + O`, `O = 2^60`; the results are the same numbers as in `Tammes/FaceTabK.lean` (proved in `Tammes/FaceNat.lean`).
`fP e f` evaluates `e` and gives `f (e - 1)`; it is `false` for `e = 0`, and this happens exactly if a truncated subtraction was too small. -/

@[expose] public noncomputable section
namespace Tammes.FaceK
set_option linter.unusedVariables false

def fP (e : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun n _ => f n) e
/-- the product as in `mul`; the constant is `O² + (O + 1) 2^30`, `|a - O| = (a - O) + (O - a)` -/
def mulN (a ra b rb : Nat) (f : Nat → Nat → Bool) : Bool :=
  fP (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul a b) 1329227997022855912189187336253210624) (Nat.mul 1152921504606846976 (Nat.add a b))) 30) fun m =>
  fP (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.sub a 1152921504606846976) (Nat.sub 1152921504606846976 a)) rb) (Nat.mul ra (Nat.add (Nat.add (Nat.sub b 1152921504606846976) (Nat.sub 1152921504606846976 b)) rb))) 30) 3) (f m)
/-- reciprocal -/
def invN (a r : Nat) (f : Nat → Nat → Bool) : Bool :=
  force (Nat.sub a 1152921504606846976) fun M => and2 (Nat.ble (Nat.add r 1) M) (fP (Nat.add (Nat.div 1152921504606846976 M) 1152921504606846977) fun q =>
    fP (Nat.add (Nat.div (Nat.mul 1152921504606846976 r) (Nat.mul M (Nat.sub M r))) 3) fun s => f q s)

/-- the data of a level: `ps = p2 s`, `zz = 2 z2`, `w = 3 mQ² + μ²` -/
structure LN where
  (TQ TQr ps psr p2 p2r ki kir z zr c1 c1r zz zzr mQ mQr w wr : Nat)

/-- `x = xp - 1`; `x o2`, `x1 o1`, then the last two functions -/
def sec4 (o or xp xpr x1 x1r x2 x2r o1 o1r o2 o2r : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  fP (Nat.sub xp 1073741823) fun x => mulN x xpr o2 o2r fun xo xor => mulN x1 x1r o1 o1r fun xx xxr => mulN x2 x2r o or fun a ar =>
  fP (Nat.sub (Nat.add (Nat.add a (Nat.mul 2 xx)) (Nat.add xo 1)) 3458764513820540928) fun n2 => force (Nat.add (Nat.add ar (Nat.mul 2 xxr)) xor) fun n2r =>
  mulN x1 x1r x1 x1r fun b br => mulN x xpr x2 x2r fun c cr => fP (Nat.sub (Nat.add (Nat.mul 2 (Nat.add b c)) 1) 3458764513820540928) fun h =>
  mulN h (Nat.mul 2 (Nat.add br cr)) o or fun d dr => mulN x xpr xx xxr fun e er => mulN x xpr xo xor fun g gr =>
  fP (Nat.sub (Nat.add (Nat.add d (Nat.mul 4 e)) (Nat.add g 1)) 5764607523034234880) fun q2 => force (Nat.add (Nat.add dr (Nat.mul 4 er)) gr) fun q2r => f o2 o2r x2 x2r n2 n2r q2 q2r
/-- `x + 1`, `x'`, `x''` -/
def sec3 (L : LN) (o or Ti Tir a2 a2r aP aPr o1 o1r o2 o2r : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  mulN L.TQ L.TQr Ti Tir fun xp xpr => fP (Nat.sub (Nat.add (Nat.add aP L.mQ) 1) 1152921504606846976) fun u => mulN xp xpr u (Nat.add aPr L.mQr) fun u ur =>
  fP (Nat.sub (Nat.add (Nat.mul 2 u) 1) 1152921504606846976) fun x1 => force (Nat.mul 2 ur) fun x1r =>
  mulN aP aPr aP aPr fun a ar => mulN aP aPr L.mQ L.mQr fun b br =>
  fP (Nat.sub (Nat.add (Nat.add (Nat.add a (Nat.mul 4 b)) L.w) 1) (Nat.add a2 4611686018427387904)) fun u => force (Nat.add (Nat.add (Nat.add ar a2r) (Nat.mul 4 br)) L.wr) fun ur => mulN xp xpr u ur fun u ur =>
  fP (Nat.sub (Nat.add (Nat.mul 2 u) 1) 1152921504606846976) fun x2 => force (Nat.mul 2 ur) fun x2r => sec4 o or xp xpr x1 x1r x2 x2r o1 o1r o2 o2r f
/-- `om''`, `om'` -/
def sec2 (L : LN) (P Pr o or A Ar H Hr Gi Gir Ti Tir PT PTr a2 a2r aT aTr aP aPr : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  mulN L.ki L.kir Gi Gir fun k kr => mulN a2 a2r PT PTr fun u ur => mulN u ur L.ps L.psr fun t1 t1r => mulN aT aTr L.z L.zr fun u ur =>
  fP (Nat.sub (Nat.add A 1152921504606846977) L.p2) fun v => mulN u ur v (Nat.add Ar L.p2r) fun t2 t2r => mulN L.c1 L.c1r H Hr fun u ur =>
  fP (Nat.sub (Nat.add (Nat.add u L.zz) 1) 1152921504606846976) fun u' => mulN P Pr u' (Nat.add ur L.zzr) fun t3 t3r => mulN k kr Gi Gir fun u ur =>
  fP (Nat.sub (Nat.add (Nat.add (Nat.mul 2 t2) t3) 1) (Nat.mul 2 t1)) fun v => force (Nat.add (Nat.mul 2 (Nat.add t2r t1r)) t3r) fun vr => mulN u ur v vr fun o2 o2r =>
  mulN P Pr L.z L.zr fun u ur => mulN aT aTr L.p2 L.p2r fun v vr => fP (Nat.sub (Nat.add u 1152921504606846977) v) fun w => mulN k kr w (Nat.add ur vr) fun o1 o1r =>
  sec3 L o or Ti Tir a2 a2r aP aPr o1 o1r o2 o2r f
/-- the second derivatives, as `second` -/
def secN (L : LN) (al alr P Pr o or : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  mulN P Pr P Pr fun A Ar => force (Nat.add A 1073741824) fun T => fP (Nat.sub (Nat.add (Nat.add L.p2 A) 1) 1152921504606846976) fun H => force (Nat.add L.p2r Ar) fun Hr =>
  invN H Hr fun Gi Gir => invN T Ar fun Ti Tir => mulN P Pr T Ar fun PT PTr => mulN al alr al alr fun a2 a2r => mulN al alr T Ar fun aT aTr => mulN al alr P Pr fun aP aPr =>
  sec2 L P Pr o or A Ar H Hr Gi Gir Ti Tir PT PTr a2 a2r aT aTr aP aPr f

/-- `p` is the field of the entry `v`: the test of one function on a level: `(r - m) a2 ≤ 2^83 E`, `(r + m) a2 ≤ 2^83 E'`, `0 ≤ E, E'`; `c` is the chunk of the node -/
def lvN (c s a2 m r : Nat) : Bool :=
  and2 (Nat.ble (Nat.add (Nat.mul (Nat.sub (Nat.add r 1152921504606846976) m) a2) 2658455991569831745807614120560689152) (Nat.mul (Nat.land (Nat.shiftRight c s) 1099511627775) 9671406556917033397649408))
    (Nat.ble (Nat.add (Nat.mul (Nat.sub (Nat.add r m) 1152921504606846976) a2) 2658455991569831745807614120560689152) (Nat.mul (Nat.land (Nat.shiftRight c (Nat.add s 40)) 1099511627775) 9671406556917033397649408))
/-- the 21 fields of the node `i` -/
def chunk (r i : Nat) : Nat := Nat.land (Nat.shiftRight r (Nat.add 40 (Nat.mul 840 i))) 7331559403129590068331208687020758653624765228075687047537011123791632385370343464792392772051104864109916034360063928339045596353810784435313926666640532382851295822842678298180301122938618566718730242107326783353838221723324821405531849499257419595775
/-- a cell on a level: `P` and `om` as intervals, second derivatives, tests -/
def cellL (L : LN) (al a2 r i : Nat) : Bool :=
  force (chunk r i) fun c => force (Nat.land c 1099511627775) fun p => force (Nat.land (Nat.shiftRight r (Nat.mul 40 (Nat.add 22 (Nat.mul 21 i)))) 1099511627775) fun q =>
  fP (Nat.shiftRight (Nat.add (Nat.add p q) 2305842459457880066) 1) fun P => fP (Nat.add (Nat.shiftRight (Nat.add (Nat.sub p q) (Nat.sub q p)) 1) 4) fun Pr =>
  mulN P Pr L.ki L.kir fun _ x => secN L al 0 P Pr (Nat.add (Nat.land (Nat.shiftRight c 40) 1099511627775) 1152921229728940032) (Nat.add 1024 (Nat.mul 2 x)) fun a ar b br n nr q qr =>
  and2 (lvN c 520 a2 a ar) (and2 (lvN c 600 a2 b br) (and2 (lvN c 680 a2 n nr) (lvN c 760 a2 q qr)))
/-- one corner: `v` value, `U`, `W` upper and lower table, `e`, `e'` errors on the level, `B`, `B'` the bounds times `a²` -/
def corN (v U W e e' B B' : Nat) : Bool :=
  and2 (Nat.ble (Nat.add B (Nat.mul (Nat.add (Nat.add v e) 4503049871557632) 9671406556917033397649408)) (Nat.mul U 158456325028528675187087900672))
    (Nat.ble (Nat.add B' (Nat.add (Nat.mul W 158456325028528675187087900672) (Nat.mul (Nat.add e' 1024) 9671406556917033397649408))) (Nat.mul (Nat.add v 4503599627370496) 9671406556917033397649408))
/-- the four corners for one function: `s`, `u`, `w` are the places of the value, of the tables and of the errors in the chunks -/
def fourN (c0 c1 d0 d1 s u w a2 m r : Nat) : Bool :=
  force (Nat.mul (Nat.sub (Nat.add r 1152921504606846976) m) a2) fun B => force (Nat.mul (Nat.sub (Nat.add r m) 1152921504606846976) a2) fun B' =>
  force (Nat.land (Nat.shiftRight c0 w) 1099511627775) fun e => force (Nat.land (Nat.shiftRight c0 (Nat.add w 40)) 1099511627775) fun e' =>
  force (Nat.land (Nat.shiftRight d0 w) 1099511627775) fun g => force (Nat.land (Nat.shiftRight d0 (Nat.add w 40)) 1099511627775) fun g' =>
  and2 (corN (Nat.land (Nat.shiftRight c0 s) 1099511627775) (Nat.land (Nat.shiftRight c0 u) 1099511627775) (Nat.land (Nat.shiftRight c0 (Nat.add u 40)) 1099511627775) e e' B B')
  (and2 (corN (Nat.land (Nat.shiftRight c1 s) 1099511627775) (Nat.land (Nat.shiftRight c1 u) 1099511627775) (Nat.land (Nat.shiftRight c1 (Nat.add u 40)) 1099511627775) e e' B B')
  (and2 (corN (Nat.land (Nat.shiftRight d0 s) 1099511627775) (Nat.land (Nat.shiftRight d0 u) 1099511627775) (Nat.land (Nat.shiftRight d0 (Nat.add u 40)) 1099511627775) g g' B B')
   (corN (Nat.land (Nat.shiftRight d1 s) 1099511627775) (Nat.land (Nat.shiftRight d1 u) 1099511627775) (Nat.land (Nat.shiftRight d1 (Nat.add u 40)) 1099511627775) g g' B B')))
/-- `max a b` -/
def mx (a b : Nat) : Nat := Nat.add a (Nat.sub b a)
def dist (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)
/-- the interval of four numbers with offsets `2^38` -/
def hullN (a b c d : Nat) (f : Nat → Nat → Bool) : Bool :=
  fP (Nat.shiftRight (Nat.add (Nat.add (Nat.add a b) (Nat.add c d)) 4611684918915760132) 2) fun m => force (Nat.sub m 1152921229728940032) fun z => fP (Nat.add 3 (mx (mx (dist a z) (dist b z)) (mx (dist c z) (dist d z)))) (f m)
/-- a cell between two levels -/
def cellS (L : LN) (a2 g r0 r1 i : Nat) : Bool :=
  force (chunk r0 i) fun c0 => force (chunk r0 (Nat.add i 1)) fun c1 => force (chunk r1 i) fun d0 => force (chunk r1 (Nat.add i 1)) fun d1 =>
  hullN (Nat.land c0 1099511627775) (Nat.land c1 1099511627775) (Nat.land d0 1099511627775) (Nat.land d1 1099511627775) fun P Pr =>
  fP (Nat.sub (Nat.add (Nat.mul (Nat.add (Nat.mul 6 i) 3) 536870912) 1152921504606846977) g) fun al =>
  mulN P Pr L.ki L.kir fun _ x => secN L al 1610612736 P Pr (Nat.add (Nat.land (Nat.shiftRight c0 40) 1099511627775) 1152921229728940032) (Nat.add 1024 (Nat.mul 2 x)) fun a ar b br n nr q qr =>
  and2 (fourN c0 c1 d0 d1 40 200 520 a2 a ar) (and2 (fourN c0 c1 d0 d1 80 280 600 a2 b br) (and2 (fourN c0 c1 d0 d1 120 360 680 a2 n nr) (fourN c0 c1 d0 d1 160 440 760 a2 q qr)))

/-- an interval in the new form -/
def enc (x : Iv) (f : Nat → Nat → Bool) : Bool := Int.rec (motive := fun _ => Bool) (fun n => force n fun n => force x.r (f n)) (fun _ => false) (Int.add x.m 1152921504606846976)
def encL (L : Lv) (f : LN → Bool) : Bool := enc L.TQ fun a1 b1 => enc (mul L.p2 L.s) fun a2 b2 => enc L.p2 fun a3 b3 => enc L.ki fun a4 b4 => enc L.z fun a5 b5 => enc L.c1 fun a6 b6 =>
  enc (scl 2 L.z2) fun a7 b7 => enc L.mQ fun a8 b8 => enc (add (scl 3 (mul L.mQ L.mQ)) (cst (Int.mul L.μ L.μ))) fun a9 b9 => f ⟨a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9⟩
def levelN (G : Par) (r k : Nat) : Bool :=
  forceI (fd r 0) fun κ => level G ⟨nd r 0 0, 2⟩ ⟨κ, 16⟩ 0 fun L => encL L fun L => force (Nat.mul G.a G.a) fun a2 => force (Nat.add (Nat.mul (Nat.mul 3 k) 1073741824) 1152921504606846976) fun al => all G.m (cellL L al a2 r)
def levelsN (G : Par) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun r _ ih k => and2 (levelN G r k) (force (Nat.add k 1) ih)) l
def stripN (G : Par) (r0 r1 : Nat) : Bool :=
  forceV (hull (nd r0 0 0) (nd r1 0 0) 2) fun Q => forceV (hull (fd r0 0) (fd r1 0) 16) fun κ => level G Q κ (Int.ofNat G.m) fun L => encL L fun L =>
  force (Nat.mul G.a G.a) fun a2 => force (Nat.mul G.m 1073741824) fun g => all G.m (cellS L a2 g r0 r1)
def stripsN (G : Par) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun r1 _ ih r0 => and2 (stripN G r0 r1) (ih r1)) l

/-! ### Nodes -/
/-- `cmul`; the numbers `c`, `s` with the offset `H = 2^61` -/
def cmulN (a c e b d g : Nat) (f : Nat → Nat → Nat → Bool) : Bool :=
  fP (Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.mul a b) (Nat.mul 2305843009213693952 (Nat.add c d))) 2658455991569831746960535625167536128) (Nat.add (Nat.mul c d) (Nat.mul 2305843009213693952 (Nat.add a b)))) 60) fun x =>
  fP (Nat.shiftRight (Nat.sub (Nat.add (Nat.add (Nat.mul a d) (Nat.mul c b)) 13292279957849158730190992107410292736) (Nat.mul 2305843009213693952 (Nat.add (Nat.add a b) (Nat.add c d)))) 60) fun y =>
  force (Nat.add (Nat.add (Nat.add e g) (Nat.shiftRight (Nat.mul e g) 60)) 3) (f x y)
/-- `|h - m| + r ≤ w` for a field `h` (offset `2^38`) -/
def nearN (h m r w : Nat) : Bool := Nat.ble (Nat.add (Nat.add (Nat.sub (Nat.add h 1152921229728940032) m) (Nat.sub m (Nat.add h 1152921229728940032))) r) w
/-- `O`, `T`, then the tests of the functions; `v` is the arctangent, `t` has the offset `2^50` -/
def nodeB (c TQ TQr t A Ar v vr : Nat) : Bool :=
  fP (Nat.sub (Nat.add v 1100073837681) (Nat.shiftRight t 10)) fun o => force (Nat.add vr 24) fun or => invN (Nat.add A 1073741824) Ar fun Ti Tir => mulN TQ TQr Ti Tir fun x xr => fP (Nat.sub x 1073741823) fun x =>
  mulN x xr o or fun n nr => mulN x xr n nr fun q qr =>
  and2 (nearN (Nat.land (Nat.shiftRight c 40) 1099511627775) o or 1024) (and2 (nearN (Nat.land (Nat.shiftRight c 80) 1099511627775) x xr 1024)
    (and2 (nearN (Nat.land (Nat.shiftRight c 120) 1099511627775) n nr 1024) (nearN (Nat.land (Nat.shiftRight c 160) 1099511627775) q qr 1024)))
/-- the series -/
def nodeA (c TQ TQr t A Ar y yr : Nat) : Bool :=
  and2 (Nat.ble (Nat.add (Nat.add (Nat.sub y 1152921504606846976) (Nat.sub 1152921504606846976 y)) yr) 322122547) (mulN y yr y yr fun z zr =>
  mulN 1152921504509234082 1 z zr fun u ur => mulN (Nat.add u 119304647) (Nat.add 1 ur) z zr fun u ur => fP (Nat.sub u 153391689) fun u => mulN u (Nat.add 1 ur) z zr fun u ur =>
  mulN (Nat.add u 214748364) (Nat.add 1 ur) z zr fun u ur => fP (Nat.sub u 357913941) fun u => mulN u (Nat.add 1 ur) z zr fun u ur => mulN (Nat.add u 1073741824) ur y yr (nodeB c TQ TQr t A Ar))
/-- a node: `k` is `κ`, `w = 1 - κ` (radius 16) -/
def nodeN (c k w TQ TQr t x y e : Nat) : Bool :=
  force (Nat.land c 1099511627775) fun p => and2 (Nat.ble e 1048576) (and2 (Nat.ble 2882303761517117440 y) (force (Nat.sub y 2305843009213693952) fun S =>
  and2 (Nat.ble (Nat.add (Nat.sub (Nat.add (Nat.mul p S) 2475880078570760549798248448) (Nat.add (Nat.mul 274877906944 S) (Nat.mul x 1073741824))) (Nat.sub (Nat.add (Nat.mul 274877906944 S) (Nat.mul x 1073741824)) (Nat.add (Nat.mul p S) 2475880078570760549798248448))) S)
  (force (Nat.add p 1152921229728940032) fun P => mulN P 2 P 2 fun A Ar => fP (Nat.sub (Nat.add k A) 1152921504606846975) fun g => invN g (Nat.add 16 Ar) fun g gr => mulN P 2 w 16 fun u ur => mulN u ur g gr (nodeA c TQ TQr t A Ar))))
def nodesN (r k w TQ TQr dt a b e : Nat) (n : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool) (fun _ _ _ _ _ => true) (fun _ ih i t x y z =>
    and2 (force (chunk r i) fun c => nodeN c k w TQ TQr t x y z) (force (Nat.add i 1) fun i => force (Nat.add t dt) fun t => cmulN x y z a b e (ih i t))) n
def encZ (z : Z) (f : Nat → Nat → Nat → Bool) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun c => Int.rec (motive := fun _ => Bool) (fun s => force c fun c => force s fun s => force z.e (f c s)) (fun _ => false) (Int.add z.s 2305843009213693952)) (fun _ => false) (Int.add z.c 2305843009213693952)
def rowN (G : Par) (r k : Nat) (z d : Z) : Bool :=
  forceV ⟨nd r 0 0, 2⟩ fun Q => forceV (add (cst 1) (mul Q Q)) fun TQ => forceV (sub (cst 1) (sS G TQ)) fun p => forceI (fd r 0) fun κ =>
  and2 (leI 536870912 κ) (and2 (Nat.ble (Nat.add (Int.natAbs (Int.sub (Int.mul κ κ) (Int.mul p.m 1073741824))) (Nat.mul p.r 1073741824)) 8589934592)
  (enc ⟨κ, 16⟩ fun k' _ => enc ⟨Int.sub 1073741824 κ, 16⟩ fun w _ => enc TQ fun TQ TQr => encZ z fun x y e => encZ d fun a b g => force (Nat.mul k G.a) fun ka => force (Nat.mul ka G.m) fun kam =>
    and2 (Nat.ble kam 1125899906842624) (force (Nat.sub 1125899906842624 kam) fun t => force (Nat.mul 3 ka) fun dt => nodesN r k' w TQ TQr dt a b g (Nat.add G.m 1) 0 t x y e)))
def rowsN (G : Par) (em e3 : Z) (l : List Nat) : Nat → Z → Z → Bool :=
  List.rec (motive := fun _ => Nat → Z → Z → Bool) (fun _ _ _ => true) (fun r _ ih k z d =>
    and2 (rowN G r k z d) (force (Nat.add k 1) fun k => forceZ (cmul z em) fun z => forceZ (cmul d e3) fun d => ih k z d)) l
/-- the nodes of the rows `l`, the levels `k0, k0 + 1, ...`; `eu` is `exp (i u)` -/
def nodesP (G : Par) (eu : Z) (l : List Nat) (k0 : Nat) : Bool :=
  cpow eu 3 ⟨1152921504606846976, 0, 0⟩ fun e3 => cpow ⟨eu.c, Int.neg eu.s, eu.e⟩ G.m ⟨1152921504606846976, 0, 0⟩ fun em =>
  cpow em k0 ⟨576460752303423488, 998459311558907193, 3⟩ fun z => cpow e3 k0 ⟨1152921504606846976, 0, 0⟩ fun d => rowsN G em e3 l k0 z d
end Tammes.FaceK
