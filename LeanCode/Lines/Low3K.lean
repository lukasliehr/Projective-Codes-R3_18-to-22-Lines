module
public import Lines.ForbidK
public import Tammes.CertRowK

/-! # Sums over the tiles with labels, kinds of edges and length bins: the test, Init only

Every vertex has a label `Lb` (class, degrees `dl .. dh`, number of long edges `kl .. kh`, number of long opposite edges `ol .. oh`; weight `w`, price `p`, charge `g` for a long edge, `h` for a long opposite
edge, `ck` for the kinds of its edges). Every side of a tile has a code: `2 k` (or `2 k + 1` on the second side of an edge with a sign) for the kind `k`, and a bin of `1024 x`, `x = (c0 - inner product) / (1 - c0)`,
between two cuts of the kind; the cut `T` of "long" is a cut of every kind. `Ed`: convexity `c + n x + q x²`, charge `l x` and transfer `t`, both with the opposite sign on the second side.
`tiles`: every sorted triple of labels, all codes that `Sys` allows, all bins. -/

@[expose] public noncomputable section
namespace Lines.Low3
open Lines.Forbid (Poly Side mk nab small pack)
open Tammes.FaceK (force and2)
open Tammes.CertK.Blk (Bk)
set_option linter.unusedVariables false

/-- `Forbid.tileOK` with bounds for the sides -/
def tileB (L : List Bk) (F0 F1 F2 : Nat) (f0 f1 f2 : Side) (m : Int) : Bool :=
  force (Nat.add (nab f0) (Nat.add (nab f1) (nab f2))) fun A => force (m + 17179869184).toNat fun M =>
  and2 (and2 (small f0) (and2 (small f1) (small f2))) (and2 (and2 (Int.decEq (Int.ofNat M) (m + 17179869184)).decide (and2 (Nat.ble A 65535) (Nat.ble 17179869184 (Nat.add M (Nat.mul 262144 A)))))
    (force (pack f0.1 f1.1 f2.1) fun W => force (pack f0.2.2.2 f1.2.2.2 f2.2.2.2) fun b => force (pack f0.2.1 f1.2.1 f2.2.1) fun n => force (pack f0.2.2.1 f1.2.2.1 f2.2.2.1) fun q =>
      force (Nat.sub 51539607551 (Nat.add M (Nat.mul 262144 A))) fun D => Tammes.CertK.Row.face ⟨0, W, b, n, q, 0, []⟩ Lines.Forbid.fr D F0 F1 F2 L))

structure Lb where
  (c dl dh kl kh ol oh : Nat) (w p g h : Int) (ck : List Int)
structure Ed where
  (c n q l t : Int)
instance : Inhabited Lb := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩⟩
instance : Inhabited Ed := ⟨⟨0, 0, 0, 0, 0⟩⟩
/-- the cut of "long", the cuts of every kind, the charge `U x` of every code, the labels, the edges: kind, smaller label, larger label, bin -/
structure Dat where
  (T : Nat) (cut : List (List Nat)) (U : List Int) (lb : List Lb) (ed : List (List (List (List Ed))))
/-- the codes that two classes allow, a weight for every code and the allowed sums of the weights of the three sides; for every class the number of edges of every kind at a vertex (0: not known);
the kinds without a sign -/
structure Sys where
  (cod : Nat → Nat → List Nat) (val : List Nat) (sum : List Nat) (cnt : Nat → List Nat) (un : Nat → Bool)

def odd (e : Nat) : Bool := Nat.beq (Nat.mod e 2) 1
def knd (e : Nat) : Nat := Nat.div e 2
def cuts (D : Dat) (e : Nat) : List Nat := D.cut.getD (knd e) []
def lo (D : Dat) (e b : Nat) : Nat := (0 :: cuts D e).getD b 0
def hi (D : Dat) (e b : Nat) : Nat := (cuts D e ++ [3072]).getD b 3072
def frm (D : Dat) (e b : Nat) : Nat := Nat.add (lo D e b) (Nat.mul 4096 (hi D e b))
def lng (D : Dat) (e b : Nat) : Bool := Nat.ble D.T (lo D e b)
def look (D : Dat) (e i j b : Nat) : Ed := (((D.ed.getD (knd e) []).getD (Nat.min i j) []).getD (Nat.max i j) []).getD b ⟨0, 0, 0, 0, 0⟩
def neg (s : Bool) (x : Int) : Int := bif s then -x else x
def ifl (s : Bool) (x : Int) : Int := bif s then x else 0
def cki (a : Lb) (e : Nat) : Int := a.ck.getD (knd e) 0

def sd (D : Dat) (a b : Lb) (e : Nat) (x : Ed) : Side := mk (a.w + b.w) (x.c, x.n, x.q) (neg (odd e) x.l + D.U.getD e 0)
def pay (a b : Lb) (e : Nat) (r : Bool) (x : Ed) : Int := cki a e + cki b e + ifl r (a.g + b.g) + neg (odd e) x.t
def b1 (r : Bool) : Nat := bif r then 1 else 0
/-- a corner with the legs `r`, `s` and the opposite side `o` (true: long) -/
def adm (a : Lb) (r s o : Bool) : Bool :=
  Nat.ble (b1 r + b1 s) a.kh && (Nat.ble (a.kl + (b1 (!r) + b1 (!s))) a.dh && (Nat.ble (b1 o) a.oh && Nat.ble (a.ol + b1 (!o)) a.dh))

/-- the tile with the labels `i, j, k` and the sides `i j`, `j k`, `k i` -/
def tile (L : List Bk) (D : Dat) (i j k : Nat) (a b c : Lb) (e f g x y z : Nat) : Bool :=
  !(adm a (lng D g z) (lng D e x) (lng D f y) && (adm b (lng D e x) (lng D f y) (lng D g z) && adm c (lng D f y) (lng D g z) (lng D e x))) ||
  tileB L (frm D e x) (frm D f y) (frm D g z) (sd D a b e (look D e i j x)) (sd D b c f (look D f j k y)) (sd D c a g (look D g k i z))
    (a.p + b.p + c.p + (pay a b e (lng D e x) (look D e i j x) + pay b c f (lng D f y) (look D f j k y) + pay c a g (lng D g z) (look D g k i z)) +
      (ifl (lng D f y) a.h + ifl (lng D g z) b.h + ifl (lng D e x) c.h))

def bins (D : Dat) (e : Nat) : List Nat := List.range (Nat.succ (cuts D e).length)
def sumOK (S : Sys) (e f g : Nat) : Bool := S.sum.contains (S.val.getD e 0 + S.val.getD f 0 + S.val.getD g 0)
def lab (D : Dat) (i : Nat) : Lb := D.lb.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
/-- all tiles with the labels `i, j, k` -/
def triple (L : List Bk) (D : Dat) (S : Sys) (i j k : Nat) : Bool :=
  (S.cod (lab D i).c (lab D j).c).all fun e => (S.cod (lab D j).c (lab D k).c).all fun f => (S.cod (lab D k).c (lab D i).c).all fun g => !sumOK S e f g ||
    (bins D e).all fun x => (bins D f).all fun y => (bins D g).all fun z => tile L D i j k (lab D i) (lab D j) (lab D k) e f g x y z
/-- all tiles with the smallest label `i` -/
def tiles (L : List Bk) (D : Dat) (S : Sys) (i : Nat) : Bool :=
  (List.range D.lb.length).all fun j => !Nat.ble i j || (List.range D.lb.length).all fun k => !Nat.ble j k || triple L D S i j k

/-! ### The stars -/
def dot : List Int → List Nat → Int
  | a :: l, n :: m => a * n + dot l m
  | _, _ => 0
/-- the star of a vertex with the label `a`, `d` edges, `k` long ones and `o` long opposite edges, times `10 ^ 6` -/
def star (S : Sys) (lam : Int) (a : Lb) (d k o : Nat) : Int := a.w * 411774877696 + (-(d * a.p) - 2 * dot a.ck (S.cnt a.c) - 2 * (k * a.g) - o * a.h + lam * (6 - d)) * 1000000
def ends (l h d : Nat) : List Nat := [Nat.min l d, Nat.min h d]
def starOK (S : Sys) (lam : Int) (m : List Int) (a : Lb) : Bool :=
  (List.range (Nat.succ a.dh)).all fun d => !Nat.ble a.dl d || (ends a.kl a.kh d).all fun k => (ends a.ol a.oh d).all fun o => decide (m.getD a.c 0 * 1000000 ≤ star S lam a d k o)

/-! ### The form of the data -/
def incr : Nat → List Nat → Bool
  | _, [] => true
  | a, b :: l => Nat.blt a b && incr b l
def sgnE (u : Bool) (e : Ed) : Bool := (decide (0 ≤ e.c) && (decide (0 ≤ e.n) && decide (0 ≤ e.q))) && (!u || (decide (e.l = 0) && decide (e.t = 0)))
def sgnL (S : Sys) : Nat → List (List (List (List Ed))) → Bool
  | _, [] => true
  | k, l :: L => (l.all fun r => r.all fun s => s.all (sgnE (S.un k))) && sgnL S (Nat.succ k) L
def cutOK (D : Dat) : Bool := D.cut.all fun l => incr 0 l && (l.contains D.T && l.all fun a => Nat.blt a 3072)
/-- a price for a kind only if the number of edges is known -/
def ckOK (S : Sys) (a : Lb) : Bool := (List.range a.ck.length).all fun k => decide (a.ck.getD k 0 = 0) || !Nat.beq ((S.cnt a.c).getD k 0) 0
def form (S : Sys) (D : Dat) : Bool := sgnL S 0 D.ed && (cutOK D && D.lb.all fun a => decide (a.w ≤ 0) && ckOK S a)
/-- the label of a vertex -/
def fits (c d k o : Nat) (a : Lb) : Bool := Nat.beq a.c c && ((Nat.ble a.dl d && Nat.ble d a.dh) && ((Nat.ble a.kl k && Nat.ble k a.kh) && (Nat.ble a.ol o && Nat.ble o a.oh)))
def lbl (D : Dat) (c d k o : Nat) : Nat := D.lb.findIdx (fits c d k o)
/-- every vertex of a class `c` with a degree from `lo` to `hi` has a label: a list of `(c, lo, hi)` -/
def labOK (D : Dat) (l : List (Nat × Nat × Nat)) : Bool := l.all fun t => (List.range (Nat.succ t.2.2)).all fun d => !Nat.ble t.2.1 d ||
  (List.range (Nat.succ d)).all fun k => (List.range (Nat.succ d)).all fun o => Nat.blt (lbl D t.1 d k o) D.lb.length

end Lines.Low3
