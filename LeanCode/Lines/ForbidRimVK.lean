module
public import Lines.Forbid18GK

/-! # The vertices of a small forbidden map with the rim layer, in lanes, Init only

As `vX` of `Lines/Forbid18GK.lean`, with `g ≤ 2` gaps at a vertex and `N` marked corners: `N` is `2g - (g >> 1)` or `2g`, at most the number of missing corners. The readable form is `low2`, `closes`, `wide` of `Lines/ForbidRimK.lean`. -/

@[expose] public noncomputable section
namespace Lines.Forbid.G.Rr
open Tammes.FaceK (and2 force)
set_option linter.unusedVariables false

/-! ### The vertices: `K` corners, `g ≤ 2` gaps -/
open Lines.Forbid.V18 (pos ge mna vl va one spr eN Vl)
/-- `N Q` for `N ≤ 7` in all lanes, `Q` with at most 41 bits -/
def kc (I N j : Nat) : Nat := Nat.mul (Nat.land (Nat.shiftRight N j) I) 2199023255551
def pq (I N Q : Nat) : Nat := Nat.add (Nat.land Q (kc I N 0)) (Nat.add (Nat.shiftLeft (Nat.land Q (kc I N 1)) 1) (Nat.shiftLeft (Nat.land Q (kc I N 2)) 2))
/-- the constant part: `2^90 + N (2^40 - r) - (K + N) 2^39`, prices with the factor `10^10` -/
def aL (I K N Q : Nat) : Nat := Nat.sub (Nat.add (Nat.mul I 1237940039285380274899124224) (Nat.mul (pq I N Q) 10000000000)) (Nat.mul (Nat.add K N) c39)
/-- one degree with `N = min T (d - K)` marked corners, `K1 = K + N` -/
def dg3 (I H S Q L U Qk lo hi cw Nd j d m a N K1 w : Nat) : Nat :=
  mna I H a (vl I H K1 S (aL I K1 N Q) lo hi d (pV cw j) w) (va I H L U Qk d (Nat.sub 1 (Nat.sub 1 (Nat.sub m (dig 8 255 Nd d)))))
def dg2 (I H K S Q L U Qk lo hi cw Nd j d m a N : Nat) : Nat := force (Nat.add K N) fun K1 => force (wV cw j) fun w => dg3 I H S Q L U Qk lo hi cw Nd j d m a N K1 w
def dgR (I H K S Q L U Qk lo hi cw Nd T j d m a : Nat) : Nat :=
  force (V18.mnL I H T (pos I (Nat.sub (Nat.add (Nat.mul I d) H) K))) fun N => dg2 I H K S Q L U Qk lo hi cw Nd j d m a N
/-- bit 0: the vertex can have exactly one corner more, bit 1: it can have another number of corners -/
def ms1 (I a V E : Nat) : Nat := Nat.lor a (Nat.add (Nat.land V E) (Nat.mul 2 (Nat.sub V (Nat.land V E))))
def msR (I H K L U Qk Nd j d m a : Nat) : Nat :=
  ms1 I a (va I H L U Qk d (Nat.sub 1 (Nat.sub 1 (Nat.sub m (dig 8 255 Nd d))))) (Nat.land (ge I H (Nat.add K I) (Nat.mul I d)) (ge I H (Nat.mul I d) (Nat.add K I)))
/-- the sum of the lanes -/
def sm (X : Nat) : Nat := Nat.mod X 340282366920938463463374607431768211455
/-- `KK`: the vertices that close with one corner for every possible degree, those that cannot, the sum of the smallest values -/
def vR5 (I G M X : Nat) (KK : Nat → Nat → Nat → Bool) : Bool :=
  KK (Nat.land (Nat.land G I) (Nat.sub I (Nat.land (Nat.shiftRight M 1) I))) (Nat.land (Nat.land G I) (Nat.sub I (Nat.land M I))) (sm X)
def vR4 (fd : Vl) (lo hi cw Nd I H K S Q L U Qk G T M : Nat) (KK : Nat → Nat → Nat → Bool) : Bool :=
  force (fd (dgR I H K S Q L U Qk lo hi cw Nd T) (Nat.mul I 85070591730234615865843651857942052864)) fun X =>
    Bool.rec (motive := fun _ => Bool) (force (fd (dgR I H K S Q L U Qk lo hi cw Nd (Nat.mul 2 G)) X) fun X => vR5 I G M X KK) (vR5 I G M X KK) (Nat.beq T (Nat.mul 2 G))
/-- the tests: `1 ≤ K ≤ 15`, `K ≤ L`, `K ≤ B` (number of edges), `G = B - K ≤ 2` -/
def vR3 (fd : Vl) (lo hi cw Nd I H K S Q L U Qk B G : Nat) (KK : Nat → Nat → Nat → Bool) : Bool :=
  and2 (Nat.beq (ge I H K I) I) (and2 (Nat.beq (Nat.land K (Nat.mul I 15)) K) (and2 (Nat.beq (ge I H L K) I) (and2 (Nat.beq (ge I H B K) I) (and2 (Nat.beq (ge I H (Nat.mul I 2) G) I)
    (force (fd (msR I H K L U Qk Nd) 0) fun M => force (Nat.sub (Nat.mul 2 G) (Nat.land (Nat.shiftRight G 1) I)) fun T => vR4 fd lo hi cw Nd I H K S Q L U Qk G T M KK)))))
def vR2 (fd : Vl) (lo hi cw Nd I H K S Q D B Qk : Nat) (KK : Nat → Nat → Nat → Bool) : Bool :=
  force (Nat.add D (Nat.land B (Nat.mul (Nat.sub I Qk) 255))) fun L => force (Nat.add D (Nat.mul (Nat.sub I Qk) 255)) fun U => force (Nat.sub B K) fun G => vR3 fd lo hi cw Nd I H K S Q L U Qk B G KK
def vR1 (fd : Vl) (lo hi cw Nd I H K S R D B : Nat) (KK : Nat → Nat → Nat → Bool) : Bool :=
  force (ge I H D I) fun Qk => force (Nat.sub (Nat.mul I 1099511627776) R) fun Q => vR2 fd lo hi cw Nd I H K S Q D B Qk KK
/-- `n` vertices, `V` weights (16 bits), `Rv` payments of the marked corners (40 bits), `C`, `D` numbers of the corners and known degrees (8 bits), `Z` the darts -/
def vR (fd : Vl) (lo hi cw Nd C D Z n V Rv : Nat) (KK : Nat → Nat → Nat → Bool) : Bool :=
  and2 (Nat.ble n 32) (force (one n) fun I => force (Nat.mul I 170141183460469231731687303715884105728) fun H => force (spr 8 120 (V18.mk 8 n C)) fun K => force (spr 16 112 (V18.mk 16 n V)) fun S =>
    force (spr 40 88 (V18.mk 40 n Rv)) fun R => force (spr 8 120 (V18.mk 8 n D)) fun D => force (Nat.land (eN Z) (Nat.mul I 4398046511103)) fun B => vR1 fd lo hi cw Nd I H K S R D B KK)
/-- the bit of the vertex `v` in the lanes `M` -/
def bit (M v : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight M (Nat.mul 128 v)) 1) 1
end Lines.Forbid.G.Rr
