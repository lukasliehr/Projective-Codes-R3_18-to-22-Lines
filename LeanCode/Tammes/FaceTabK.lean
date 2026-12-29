module

public import Init

/-! # Checker for the tables of the face functions, Init only

Fixed point numbers with the unit `2^-30`; an interval is `⟨m, r⟩` = `[m - r, m + r]`. The meaning of the grid is proved in `Tammes/FaceGrid.lean` and `Tammes/FaceCov.lean`.

A row (level `k`) is a number with fields of 40 bits, every field with the offset `2^38`: field 0 is `κ`; the node `i` has the 21 fields from `1 + 21 i` on:
`0..4`: `P = cot γ`, `om`, `x`, `x om`, `x² om` (unit `2^-30`); `5..12`: the tables `AU AL XU XL NU NL QU QL` (unit `2^-16`);
`13..20`: bounds of the error of the interpolation between the nodes `i`, `i+1` on this level for the 8 tables (unit `2^-30`). -/

@[expose] public noncomputable section
namespace Tammes.FaceK
set_option linter.unusedVariables false

/-! ### Evaluation in the right order -/
def force {α : Type} (e : Nat) (f : Nat → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f n) (Nat.add e 1)
def forceI {α : Type} (e : Int) (f : Int → α) : α :=
  Int.rec (motive := fun _ => α) (fun n => force n fun n => f (Int.ofNat n)) (fun n => force n fun n => f (Int.negSucc n)) e

structure Iv where
  m : Int
  r : Nat
def forceV {α : Type} (e : Iv) (f : Iv → α) : α := forceI e.m fun m => force e.r fun r => f ⟨m, r⟩

/-- `a ≤ b` -/
def leI (a b : Int) : Bool := Int.rec (motive := fun _ => Bool) (fun _ => true) (fun _ => false) (Int.sub b a)
def and2 (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
def all (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i ih => and2 (f i) ih) n

/-! ### Intervals -/
/-- division by `2^30`, rounded down -/
def sh (x : Int) : Int := Int.shiftRight x 30
def mul (x y : Iv) : Iv := ⟨sh (Int.mul x.m y.m),
  Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Int.natAbs x.m) y.r) (Nat.mul x.r (Nat.add (Int.natAbs y.m) y.r))) 30) 2⟩
def add (x y : Iv) : Iv := ⟨Int.add x.m y.m, Nat.add x.r y.r⟩
def sub (x y : Iv) : Iv := ⟨Int.sub x.m y.m, Nat.add x.r y.r⟩
/-- the product with an integer -/
def scl (c : Int) (x : Iv) : Iv := ⟨Int.mul c x.m, Nat.mul (Int.natAbs c) x.r⟩
def cst (c : Int) : Iv := ⟨Int.mul c 1073741824, 0⟩
/-- the reciprocal, for `0 < m - r` -/
def inv (x : Iv) : Iv := ⟨Int.ofNat (Nat.div 1152921504606846976 (Int.toNat x.m)),
  Nat.add (Nat.div (Nat.mul 1152921504606846976 x.r) (Nat.mul (Int.toNat x.m) (Nat.sub (Int.toNat x.m) x.r))) 2⟩
def pos (x : Iv) : Bool := leI (Int.ofNat (Nat.add x.r 1)) x.m
/-- `f` of the reciprocal, with the test that it exists -/
def invK (x : Iv) (f : Iv → Bool) : Bool := and2 (pos x) (forceV (inv x) f)
/-- the interval between two numbers, enlarged by `w` -/
def hull (a b : Int) (w : Nat) : Iv := ⟨Int.shiftRight (Int.add a b) 1, Nat.add (Nat.add (Nat.shiftRight (Int.natAbs (Int.sub b a)) 1) 1) w⟩

/-! ### Data -/
structure Par where
  (cn cd K m a : Nat)

/-- the field `j` of a row -/
def fd (r j : Nat) : Int := Int.sub (Int.ofNat (Nat.land (Nat.shiftRight r (Nat.mul 40 j)) 1099511627775)) 274877906944
/-- the field `c` of the node `i` -/
def nd (r i c : Nat) : Int := fd r (Nat.add 1 (Nat.add (Nat.mul 21 i) c))

/-! ### Points of the unit circle: unit `2^-60`, the third number bounds the error -/
structure Z where
  (c s : Int)
  (e : Nat)
def forceZ {α : Type} (z : Z) (f : Z → α) : α := forceI z.c fun c => forceI z.s fun s => force z.e fun e => f ⟨c, s, e⟩
def cmul (z w : Z) : Z := ⟨Int.shiftRight (Int.sub (Int.mul z.c w.c) (Int.mul z.s w.s)) 60, Int.shiftRight (Int.add (Int.mul z.c w.s) (Int.mul z.s w.c)) 60,
  Nat.add (Nat.add (Nat.add z.e w.e) (Nat.shiftRight (Nat.mul z.e w.e) 60)) 3⟩
/-- `z^n w` -/
def cpow {α : Type} (z : Z) (n : Nat) : Z → (Z → α) → α :=
  Nat.rec (motive := fun _ => Z → (Z → α) → α) (fun w f => f w) (fun _ ih w f => forceZ (cmul z w) fun w => ih w f) n

/-! ### Nodes -/
/-- `om - (π/2 - γ) = arctan y`, `y = P (1 - κ)/(κ + P²)` -/
def atn (P κ : Iv) (f : Iv → Iv → Bool) : Bool :=
  forceV (mul P P) fun P2 => invK (add κ P2) fun g => forceV (mul (mul P (sub (cst 1) κ)) g) fun y => forceV (mul y y) fun y2 =>
  forceV (add ⟨119304647, 1⟩ (mul ⟨-97612894, 1⟩ y2)) fun t => forceV (add ⟨-153391690, 1⟩ (mul t y2)) fun t => forceV (add ⟨214748364, 1⟩ (mul t y2)) fun t =>
  forceV (add ⟨-357913942, 1⟩ (mul t y2)) fun t => forceV (mul (add (cst 1) (mul t y2)) y) fun t => f y t
/-- distance of the hint `h` from the interval -/
def near (h : Int) (x : Iv) (w : Nat) : Bool := Nat.ble (Nat.add (Int.natAbs (Int.sub h x.m)) x.r) w
/-- the node with the point `z = exp (i γ)`; `t = k (3 i - m) a` -/
def node (r i : Nat) (κ TQ : Iv) (t : Int) (z : Z) : Bool :=
  forceI (nd r i 0) fun p => forceI (nd r i 1) fun o => forceI (nd r i 2) fun x =>
  and2 (Nat.ble z.e 1048576) (and2 (leI 576460752303423488 z.s) (and2 (Nat.ble (Int.natAbs (Int.sub (Int.mul p z.s) (Int.mul z.c 1073741824))) (Int.toNat z.s))
  (forceV ⟨p, 2⟩ fun P => atn P κ fun y v =>
  and2 (Nat.ble (Nat.add (Int.natAbs y.m) y.r) 322122547) (forceV ⟨Int.sub (Int.add v.m 562209904) (Int.shiftRight t 10), Nat.add v.r 24⟩ fun O =>
  forceV (add (cst 1) (mul P P)) fun T => invK T fun Ti => forceV (sub (mul TQ Ti) (cst 1)) fun X => forceV (mul X O) fun N => forceV (mul X N) fun q =>
  and2 (near o O 1024) (and2 (near x X 1024) (and2 (near (nd r i 3) N 1024) (near (nd r i 4) q 1024)))))))
/-- the nodes `i, ..., i + n - 1`; `z` belongs to the node `i`, `d = exp (3 i k u)`, `t` as above, `dt = 3 k a` -/
def nodes (r : Nat) (κ TQ : Iv) (d : Z) (dt : Int) (n : Nat) : Nat → Int → Z → Bool :=
  Nat.rec (motive := fun _ => Nat → Int → Z → Bool) (fun _ _ _ => true) (fun _ ih i t z =>
    and2 (node r i κ TQ t z) (force (Nat.add i 1) fun i => forceI (Int.add t dt) fun t => forceZ (cmul z d) fun z => ih i t z)) n
/-- `S (1 + Q²)` -/
def sS (G : Par) (TQ : Iv) : Iv := ⟨Int.ediv (Int.mul TQ.m (Int.ofNat (Nat.sub G.cd G.cn))) (Int.ofNat (Nat.mul 2 G.cd)),
  Nat.add (Nat.div (Nat.mul TQ.r (Nat.sub G.cd G.cn)) (Nat.mul 2 G.cd)) 2⟩
/-- the row `k`: `z = exp (i θ)`, `d = exp (3 i k u)` -/
def row (G : Par) (r k : Nat) (z d : Z) : Bool :=
  forceV ⟨nd r 0 0, 2⟩ fun Q => forceV (add (cst 1) (mul Q Q)) fun TQ => forceV (sub (cst 1) (sS G TQ)) fun p => forceI (fd r 0) fun κ =>
  and2 (leI 536870912 κ) (and2 (Nat.ble (Nat.add (Int.natAbs (Int.sub (Int.mul κ κ) (Int.mul p.m 1073741824))) (Nat.mul p.r 1073741824)) 8589934592)
  (force (Nat.mul k G.a) fun ka => forceI (Int.neg (Int.ofNat (Nat.mul ka G.m))) fun t => forceI (Int.ofNat (Nat.mul 3 ka)) fun dt =>
    nodes r ⟨κ, 16⟩ TQ d dt (Nat.add G.m 1) 0 t z))
def rows (G : Par) (em e3 : Z) (l : List Nat) : Nat → Z → Z → Bool :=
  List.rec (motive := fun _ => Nat → Z → Z → Bool) (fun _ _ _ => true) (fun r _ ih k z d =>
    and2 (row G r k z d) (force (Nat.add k 1) fun k => forceZ (cmul z em) fun z => forceZ (cmul d e3) fun d => ih k z d)) l
/-- all nodes; `eu` is `exp (i u)` -/
def nodesOK (G : Par) (eu : Z) (l : List Nat) : Bool :=
  cpow eu 3 ⟨1152921504606846976, 0, 0⟩ fun e3 => cpow ⟨eu.c, Int.neg eu.s, eu.e⟩ G.m ⟨1152921504606846976, 0, 0⟩ fun em =>
  rows G em e3 l 0 ⟨576460752303423488, 998459311558907193, 3⟩ ⟨1152921504606846976, 0, 0⟩

/-! ### Second derivatives -/
/-- data of a level or of a strip between two levels: `μ = m` or `0` is minus the derivative of `θ`, `z = μ Q s` -/
structure Lv where
  (TQ s p2 ki z c1 z2 mQ : Iv)
  (μ : Int)
def level (G : Par) (Q κ : Iv) (μ : Int) (f : Lv → Bool) : Bool :=
  forceV (mul Q Q) fun Q2 => forceV (add (cst 1) Q2) fun TQ => forceV (sS G TQ) fun s => forceV (sub (cst 1) s) fun p2 => invK κ fun ki => invK p2 fun pi =>
  forceV (scl μ Q) fun mQ => forceV (mul mQ s) fun z => forceV (mul z z) fun z2 =>
  forceV (add (scl (Int.mul μ μ) (mul s (add (cst 1) (scl 3 Q2)))) (mul z2 pi)) fun c1 => f ⟨TQ, s, p2, ki, z, c1, z2, mQ, μ⟩

/-- second derivatives of `om`, `x`, `x om`, `x² om` for `γ' = al` -/
def second (L : Lv) (al P o : Iv) (f : Iv → Iv → Iv → Iv → Bool) : Bool :=
  forceV (mul P P) fun P2 => forceV (add (cst 1) P2) fun T => forceV (add L.p2 P2) fun G => invK G fun Gi => invK T fun Ti => forceV (mul L.ki Gi) fun kG =>
  forceV (mul P T) fun PT => forceV (mul al al) fun a2 => forceV (mul al T) fun aT => forceV (mul al P) fun aP =>
  forceV (mul (mul a2 PT) (mul L.p2 L.s)) fun t1 => forceV (mul (mul aT L.z) (sub P2 L.p2)) fun t2 => forceV (mul P (add (mul L.c1 G) (scl 2 L.z2))) fun t3 =>
  forceV (mul (mul kG Gi) (add (scl 2 (sub t2 t1)) t3)) fun o2 => forceV (mul kG (sub (mul P L.z) (mul aT L.p2))) fun o1 =>
  forceV (mul L.TQ Ti) fun xp => forceV (scl 2 (mul xp (add aP L.mQ))) fun x1 =>
  forceV (scl 2 (mul xp (add (add (sub (mul aP aP) a2) (scl 4 (mul aP L.mQ))) (add (scl 3 (mul L.mQ L.mQ)) (cst (Int.mul L.μ L.μ)))))) fun x2 =>
  forceV (sub xp (cst 1)) fun x => forceV (mul x o2) fun xo2 => forceV (mul x1 o1) fun x1o1 =>
  forceV (add (add (mul x2 o) (scl 2 x1o1)) xo2) fun n2 =>
  forceV (add (add (mul (scl 2 (add (mul x1 x1) (mul x x2))) o) (scl 4 (mul x x1o1))) (mul x xo2)) fun q2 => f o2 x2 n2 q2

/-- `om` near the node with the hint `o` -/
def omr (o : Int) (P κi : Iv) : Iv := ⟨o, Nat.add 1024 (Nat.mul 2 (mul P κi).r)⟩

/-- `(-F + r) a² ≤ 2^83 e` and `(F + r) a² ≤ 2^83 e'` -/
def lv2 (r i c : Nat) (a2 : Int) (F : Iv) : Bool :=
  and2 (leI (Int.mul (Int.sub (Int.ofNat F.r) F.m) a2) (Int.mul (nd r i c) 9671406556917033397649408))
    (and2 (leI (Int.mul (Int.add (Int.ofNat F.r) F.m) a2) (Int.mul (nd r i (Nat.add c 1)) 9671406556917033397649408))
     (and2 (leI 0 (nd r i c)) (leI 0 (nd r i (Nat.add c 1)))))
/-- the errors between the nodes of the level `k` -/
def levelOK (G : Par) (r k : Nat) : Bool :=
  forceI (fd r 0) fun κ => level G ⟨nd r 0 0, 2⟩ ⟨κ, 16⟩ 0 fun L => forceI (Int.ofNat (Nat.mul G.a G.a)) fun a2 => forceV (cst (Int.ofNat (Nat.mul 3 k))) fun al =>
  all G.m fun i => forceV (hull (nd r i 0) (nd r (Nat.add i 1) 0) 2) fun P => forceV (omr (nd r i 1) P L.ki) fun o => second L al P o fun F1 F2 F3 F4 =>
    and2 (lv2 r i 13 a2 F1) (and2 (lv2 r i 15 a2 F2) (and2 (lv2 r i 17 a2 F3) (lv2 r i 19 a2 F4)))
def levelsOK (G : Par) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun r _ ih k => and2 (levelOK G r k) (force (Nat.add k 1) ih)) l

/-- reserve of the table entry `c = 5 + 2 j` (upper) or `6 + 2 j` (lower) of the node `n` over the value in the field `v`, minus the error on the level -/
def su (r n i v c : Nat) : Int := Int.sub (Int.sub (Int.mul (nd r n (Nat.add 5 c)) 16384) (Int.add (nd r n v) 1024)) (nd r i (Nat.add 13 c))
def sl (r n i v c : Nat) : Int := Int.sub (Int.sub (Int.sub (nd r n v) 1024) (Int.mul (nd r n (Nat.add 5 c)) 16384)) (nd r i (Nat.add 13 c))
def corner (r n i v c : Nat) (bu bl : Int) : Bool :=
  and2 (leI 0 (su r n i v c)) (and2 (leI 0 (sl r n i v (Nat.add c 1)))
  (and2 (leI bu (Int.mul (su r n i v c) 9671406556917033397649408)) (leI bl (Int.mul (sl r n i v (Nat.add c 1)) 9671406556917033397649408))))
def four (r0 r1 i v c : Nat) (a2 : Int) (F : Iv) : Bool :=
  forceI (Int.mul (Int.sub (Int.ofNat F.r) F.m) a2) fun bu => forceI (Int.mul (Int.add (Int.ofNat F.r) F.m) a2) fun bl =>
  and2 (corner r0 i i v c bu bl) (and2 (corner r0 (Nat.add i 1) i v c bu bl) (and2 (corner r1 i i v c bu bl) (corner r1 (Nat.add i 1) i v c bu bl)))
def maxN (a b : Nat) : Nat := Bool.rec (motive := fun _ => Nat) a b (Nat.ble a b)
/-- an interval that contains four numbers with errors at most 2 -/
def hull4 (a b c d : Int) : Iv :=
  forceI (Int.shiftRight (Int.add (Int.add a b) (Int.add c d)) 2) fun m =>
    ⟨m, Nat.add 2 (maxN (maxN (Int.natAbs (Int.sub a m)) (Int.natAbs (Int.sub b m))) (maxN (Int.natAbs (Int.sub c m)) (Int.natAbs (Int.sub d m))))⟩
/-- the cells between the levels `k`, `k + 1` -/
def strip (G : Par) (r0 r1 : Nat) : Bool :=
  forceV (hull (nd r0 0 0) (nd r1 0 0) 2) fun Q => forceV (hull (fd r0 0) (fd r1 0) 16) fun κ => level G Q κ (Int.ofNat G.m) fun L =>
  forceI (Int.ofNat (Nat.mul G.a G.a)) fun a2 =>
  all G.m fun i => forceV (hull4 (nd r0 i 0) (nd r0 (Nat.add i 1) 0) (nd r1 i 0) (nd r1 (Nat.add i 1) 0)) fun P => forceV (omr (nd r0 i 1) P L.ki) fun o =>
    forceV ⟨Int.mul (Int.sub (Int.ofNat (Nat.add (Nat.mul 6 i) 3)) (Int.ofNat (Nat.mul 2 G.m))) 536870912, 1610612736⟩ fun al =>
    second L al P o fun F1 F2 F3 F4 =>
    and2 (four r0 r1 i 1 0 a2 F1) (and2 (four r0 r1 i 2 2 a2 F2) (and2 (four r0 r1 i 3 4 a2 F3) (four r0 r1 i 4 6 a2 F4)))
def strips (G : Par) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun r1 _ ih r0 => and2 (strip G r0 r1) (ih r1)) l
/-- the last level is beyond the largest circumradius: `Q² ≥ 1 + 2 c0` -/
def lastOK (G : Par) (r : Nat) : Bool :=
  forceI (Int.sub (nd r 0 0) 2) fun q => and2 (leI 0 q) (leI (Int.ofNat (Nat.mul (Nat.add G.cd (Nat.mul 2 G.cn)) 1152921504606846976)) (Int.mul (Int.mul q q) (Int.ofNat G.cd)))
end Tammes.FaceK
