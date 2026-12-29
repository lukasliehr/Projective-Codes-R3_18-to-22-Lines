import Lines.TriWalkK

/-! # A step with cells: program (Init only)

The same data `Stp` as in `Lines/TriStK.lean`, read by another program `Stp.runC`.
* The box of every triangle is cut into cells by a binary tree (`j`: 2 bits: `0`: a cell, then 24 bits: its six directions; `1 2 3`: the side `x y z` is halved, first the lower half). On a cell `tri2` bounds
  the function of the triangle from below; the least value over the cells counts. So the losses of second order belong to small boxes, and every cell has its own directions.
* A row for a new end has a tilt: the entry `⟨p, i, s⟩` number `r` of `ups` belongs to the row `r`; `p`: side number `p` (three for every triangle), `i`: the tilt, `s`: upper end; sorted by `p`.
  On the triangle the row stands for `sum w A + 2^-32 sum_j k_j (x_j - lo_j)`, `k_j = 2^s (64 (+-) l_e, + tilt or - tilt)`, `x` in units `2^-30`. The sum over all triangles is `2 pi sum w` plus the tilt.
* Columns and ends are closed terms in packed numbers; the kernel evaluates such a term once. -/

noncomputable section
namespace Lines.TriS
open Tammes.Loc.K Tammes.Loc.K.Ps
namespace Cell

/-! ## packed columns and ends -/
/-- `1` in every lane -/
def cnt (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.add 1 (Nat.mul 1461501637330902918203684832716283019655932542976 ih)) l
/-- 11 fields of 14 bits of every row, from the bit `a` on, lanes of 160 bits -/
def grp (l : List Nat) (a : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun R _ ih => Nat.add (Nat.mod (Nat.shiftRight R a) 22835963083295358096932575511191922182123945984) (Nat.mul 1461501637330902918203684832716283019655932542976 ih)) l
/-- the column `v`: the field `v` of all rows; `ms`: 14 bits of every lane -/
def clm (l : List Nat) (ms v : Nat) : Nat := fc (Nat.mul 154 (Nat.div v 11)) fun a => Nat.land (Nat.shiftRight (grp l a) (Nat.mul 14 (Nat.mod v 11))) ms
/-- the absolute values of the weights -/
def absC (H h1 X : Nat) : Nat := Nat.sub (mxN H X h1) (mnN H X h1)
/-- the lower / upper ends, 32 bits each -/
def zLo (st : List Iv) : Nat := List.rec (motive := fun _ => Nat) 0 (fun d _ ih => Nat.add d.lo (Nat.mul 4294967296 ih)) st
def zHi (st : List Iv) : Nat := List.rec (motive := fun _ => Nat) 0 (fun d _ ih => Nat.add d.hi (Nat.mul 4294967296 ih)) st
def at32 (Z e : Nat) : Nat := Nat.mod (Nat.shiftRight Z (Nat.mul 32 e)) 4294967296
/-- all products between `1/2` and `7/8`, and `(hi - lo) 2^s <= 2^34` -/
def okA (s2 : Nat) (st : List Iv) (r : Bool) : Bool :=
  List.rec (motive := fun _ => Bool) r (fun d _ ih => nd (Nat.ble 536870912 d.lo) (nd (Nat.ble d.lo d.hi) (nd (Nat.ble d.hi 939524096) (nd (Nat.ble (Nat.mul s2 (Nat.sub d.hi d.lo)) 17179869184) ih)))) st
/-- the direction number `i`; `i` becomes a literal, so every direction is looked up once -/
def nthR (tab : List Rf) : Nat → Rf := List.rec (motive := fun _ => Nat → Rf) (fun _ => ⟨0, 0, 0, 0, 0, false⟩) (fun a _ ih i => Nat.rec (motive := fun _ => Rf) a (fun j _ => ih j) i) tab
def dir (tab : List Rf) (i : Nat) (k : Rf → Bool) : Bool := fc i fun i => Rf.rec (motive := fun _ => Bool) (fun C S al n0 d0 o => k ⟨C, S, al, n0, d0, o⟩) (nthR tab i)
/-- every entry of the table belongs to some direction, the first one to the direction `j0` -/
def tabOk (j0 : Nat) (rf : Nat → Rf → Bool) (tab : List Rf) : Bool := (List.range 16).all fun i => rf (j0 + i) (nthR tab i)

/-! ## a cell -/
/-- a start for the root at the first corner of a cell (any number is allowed) -/
def warm (d : Nat) (k : Nat → Bool) : Bool :=
  rt1 d 288230376151711744 fun s => rt1 d s fun s => rt1 d s fun s => rt1 d s fun s => rt1 d s fun s => fc s k
def detN (x y z : Nat) : Nat :=
  Nat.sub (Nat.add 1237940039285380274899124224 (Nat.mul (Nat.mul 2 x) (Nat.mul y z))) (Nat.mul 1073741824 (Nat.add (Nat.add (Nat.mul x x) (Nat.mul y y)) (Nat.mul z z)))

/-- what the cells of a triangle have in common: the lanes of the weights and their absolute values, the slopes `K` of the three sides plus `2^20`, the lower ends of the box -/
structure Tri where
  Wa : Nat
  Wb : Nat
  Wc : Nat
  Aa : Nat
  Ab : Nat
  Ac : Nat
  K1 : Nat
  K2 : Nat
  K3 : Nat
  x : Nat
  y : Nat
  z : Nat

/-- the part of a side at its upper end: `2^54 + s2 d (K - 2^20)` in every lane -/
def lx (one s2 K d : Nat) : Nat := Nat.add (Nat.mul (Nat.mul s2 d) K) (Nat.mul (Nat.sub 18014398509481984 (Nat.mul (Nat.mul s2 d) 1048576)) one)
/-- the value of a cell, units `2^-62`, plus `2^127`: least corner value `m`, corrections `N`, parts of the sides up to the lower ends of the cell -/
def valC (one s2 K1 K2 K3 a b c m N : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.add (Nat.mul 1073741824 m) (Nat.mul (Nat.mul s2 1073741824) (Nat.add (Nat.add (Nat.mul a K1) (Nat.mul b K2)) (Nat.mul c K3))))
    (Nat.mul (Nat.sub 170141183460469231731687303715884105728 (Nat.add 1295968478626882475285020672 (Nat.mul (Nat.mul s2 1125899906842624) (Nat.add (Nat.add a b) c)))) one)) N
def leaf (F : TriF) (tab : List Rf) (one H H1 Q0 s2 : Nat) (t : Tri) (j x0 x1 y0 y1 z0 z1 M : Nat) (k : Nat → Bool) : Bool :=
  Tri.rec (motive := fun _ => Bool) (fun Wa Wb Wc Aa Ab Ac K1 K2 K3 x y z =>
  fc (Nat.mul 1073741824 (detN x0 y0 z0)) fun d => warm d fun s =>
  dir tab (Nat.mod j 16) fun ra => dir tab (Nat.mod (Nat.div j 16) 16) fun rb => dir tab (Nat.mod (Nat.div j 256) 16) fun rc =>
  dir tab (Nat.mod (Nat.div j 4096) 16) fun ra' => dir tab (Nat.mod (Nat.div j 65536) 16) fun rb' => dir tab (Nat.mod (Nat.div j 1048576) 16) fun rc' =>
  fc (lx one s2 K1 (Nat.sub x1 x0)) fun Lx => fc (lx one s2 K2 (Nat.sub y1 y0)) fun Ly => fc (lx one s2 K3 (Nat.sub z1 z0)) fun Lz =>
  F one 8192 Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz s 0 0 fun _ _ _ _ m N =>
    fc (valC one s2 K1 K2 K3 (Nat.sub x0 x) (Nat.sub y0 y) (Nat.sub z0 z) m N) fun v => fc (mnN H M v) k) t

/-- the cells of a triangle; `j`: the numbers of the trees that are left, `M`: the least value so far -/
def cells (F : TriF) (tab : List Rf) (one H H1 Q0 s2 : Nat) (t : Tri) (n : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool) (fun _ _ _ _ _ _ _ _ _ => false)
    (fun _ ih j x0 x1 y0 y1 z0 z1 M k => fc (Nat.shiftRight j 2) fun j' => fc (Nat.mod j 4) fun q =>
      Nat.rec (motive := fun _ => Bool) (leaf F tab one H H1 Q0 s2 t (Nat.mod j' 16777216) x0 x1 y0 y1 z0 z1 M fun M => fc (Nat.shiftRight j' 24) fun j => k j M) (fun q _ =>
      Nat.rec (motive := fun _ => Bool) (fc (Nat.div (Nat.add x0 x1) 2) fun m => ih j' x0 m y0 y1 z0 z1 M fun j M => ih j m x1 y0 y1 z0 z1 M k) (fun q _ =>
      Nat.rec (motive := fun _ => Bool) (fc (Nat.div (Nat.add y0 y1) 2) fun m => ih j' x0 x1 y0 m z0 z1 M fun j M => ih j x0 x1 m y1 z0 z1 M k) (fun _ _ =>
        fc (Nat.div (Nat.add z0 z1) 2) fun m => ih j' x0 x1 y0 y1 z0 m M fun j M => ih j x0 x1 y0 y1 m z1 M k) q) q) q) n

/-! ## a triangle -/
/-- the slope of a side without tilt, plus `2^20`: `64 (l - 8192)` with the sign of the triangle; `L`: the column of the edge -/
def slo (one L : Nat) (f : Bool) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.sub (Nat.mul 1572864 one) (Nat.mul 64 L)) (Nat.add (Nat.mul 64 L) (Nat.mul 524288 one)) f
/-- the entries of `U` with the place `p` give their tilts to the slope `K`; `r`: number of the entry; `A`: the entries that are done, the last one first, with the edge `e` in place of `p` -/
def tlt (p e : Nat) (U : List Up) : Nat → Nat → List Up → (List Up → Nat → Nat → List Up → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → List Up → (List Up → Nat → Nat → List Up → Bool) → Bool) (fun r K A k => k [] r K A)
    (fun u U ih r K A k => Up.rec (motive := fun _ => Bool) (fun q i s =>
      Bool.rec (motive := fun _ => Bool) (k (⟨q, i, s⟩ :: U) r K A)
        (nd (Nat.ble i 16384) (fc (Nat.shiftLeft i (Nat.mul 160 r)) fun d => fc (Bool.rec (motive := fun _ => Nat) (Nat.add K d) (Nat.sub K d) s) fun K => fc (Nat.add r 1) fun r => ih r K (⟨e, i, s⟩ :: A) k))
        (Nat.beq q p)) u) U

/-- all triangles; `p`: number of the next side, `P`: sum of the least values -/
def tris (F : TriF) (tab : List Rf) (one H H1 Q0 s2 : Nat) (C A : Nat → Nat) (n ZL ZH : Nat) (T : List Tr) : Nat → Nat → List Up → Nat → List Up → Nat → (List Up → List Up → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → List Up → Nat → List Up → Nat → (List Up → List Up → Nat → Bool) → Bool) (fun _ _ U _ D P k => k U D P)
    (fun t _ ih p j U r D P k => Tr.rec (motive := fun _ => Bool) (fun a b c x y z f g h =>
      fc (slo one (C (Nat.add n x)) f) fun K1 => tlt p x U r K1 D fun U r K1 D =>
      fc (slo one (C (Nat.add n y)) g) fun K2 => tlt (Nat.add p 1) y U r K2 D fun U r K2 D =>
      fc (slo one (C (Nat.add n z)) h) fun K3 => tlt (Nat.add p 2) z U r K3 D fun U r K3 D =>
      fc (at32 ZL x) fun x0 => fc (at32 ZH x) fun x1 => fc (at32 ZL y) fun y0 => fc (at32 ZH y) fun y1 => fc (at32 ZL z) fun z0 => fc (at32 ZH z) fun z1 =>
      cells F tab one H H1 Q0 s2 ⟨C a, C b, C c, A a, A b, A c, K1, K2, K3, x0, y0, z0⟩ 24 j x0 x1 y0 y1 z0 z1 (Nat.mul 680564733841876926926749214863536422912 one) fun j M =>
      fc (Nat.add P M) fun P => fc (Nat.add p 3) fun p => ih p j U r D P k) t) T

/-! ## the new ends -/
def lan (r X : Nat) : Nat := Nat.mod (Nat.shiftRight X (Nat.mul 160 r)) 1461501637330902918203684832716283019655932542976
/-- the new ends, the last entry first; `s2'`: `2^(s+30)`; `r`: the number of entries that are left -/
def news (P N s2' ZL : Nat) (D : List Up) : Nat → List Iv → (List Iv → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → List Iv → (List Iv → Bool) → Bool) (fun _ st k => k st)
    (fun u _ ih r st k => Up.rec (motive := fun _ => Bool) (fun e i s => fc (Nat.pred r) fun r => fc (lan r P) fun a => fc (lan r N) fun b => fc (Nat.mul i s2') fun d => nd (Nat.ble 1 d) <|
      Bool.rec (motive := fun _ => Bool)
        (nd (Nat.ble b a) (fc (Nat.add (at32 ZL e) (Nat.div (Nat.sub a b) d)) fun v => ih r (setLo st e v) k))
        (nd (Nat.ble a b) (fc (Nat.add (at32 ZL e) (Nat.add (Nat.div (Nat.sub b a) d) 1)) fun v => ih r (setHi st e v) k)) s) u) D

/-! ## the step -/
def sumA (C : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun v ih => Nat.add ih (C v)) n
def fin (n tl s2 R one SF ZL : Nat) (dead : Bool) (st : List Iv) (k : List Iv → Bool) (U D : List Up) (P : Nat) : Bool :=
  List.rec (motive := fun _ => Bool)
    (fc (Nat.add P (Nat.mul (Nat.mul (Nat.mul n 8192) 28976077832308491369) one)) fun P => fc (Nat.add (Nat.mul 28976077832308491370 SF) (Nat.mul (Nat.mul tl 170141183460469231731687303715884105728) one)) fun N =>
      Bool.rec (motive := fun _ => Bool) (fc (Nat.mul s2 1073741824) fun s2' => news P N s2' ZL D D.length st fun st => stC st k)
        (nd (Nat.ble (Nat.add D.length 1) R) (Nat.ble (Nat.add (lan (Nat.pred R) N) 1) (lan (Nat.pred R) P))) dead)
    (fun _ _ _ => false) U
def run (F : TriF) (G : Geo) (tab : List Rf) (p : Stp) (st : List Iv) (k : List Iv → Bool) : Bool :=
  Stp.rec (motive := fun _ => Bool) (fun s j rows ups dead =>
  nd (Nat.ble s 30) <| fc rows.length fun R => nd (Nat.ble R 256) <| nd (Nat.ble ups.length R) <| fc G.n fun n => nd (Nat.ble n 32) <| fc G.T.length fun tl => nd (Nat.ble tl 64) <|
  fc (Nat.pow 2 s) fun s2 => okA s2 st <| fc (cnt rows) fun one => fc (Nat.mul 730750818665451459101842416358141509827966271488 one) fun H => fc (Nat.mul 8192 one) fun h1 => fc (Nat.mul 16383 one) fun ms =>
  fc (Nat.mul 18014398509481984 one) fun H1 => fc (Nat.mul 1152815951490580480 one) fun Q0 => fc (zLo st) fun ZL => fc (zHi st) fun ZH =>
  tris F tab one H H1 Q0 s2 (clm rows ms) (fun v => absC H h1 (clm rows ms v)) n ZL ZH G.T 0 j ups 0 [] 0 (fin n tl s2 R one (sumA (clm rows ms) n) ZL dead st k)) p
end Cell

/-- **a step with cells** -/
def Stp.runC (G : Geo) (tab : List Rf) (p : Stp) (st : List Iv) (k : List Iv → Bool) : Bool := Cell.run tri2 G tab p st k
/-- the walk with such steps -/
def walkC (G : Geo) (tab : List Rf) (qs : List Quad) (regs : List (List Iv)) (t : Nd) (st : List Iv) : Bool := walkW (Stp.runC G tab) qs regs t st

end Lines.TriS
