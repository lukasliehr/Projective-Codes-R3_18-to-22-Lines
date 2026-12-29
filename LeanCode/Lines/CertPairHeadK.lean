module

public import Lines.CertPairTreeK

/-! # A fast test of the data of a map, Init only

The searches `eidQ` in a list of edges make `mkMq`, `mapOK` slow (0.7 s for 45 edges). Here the data contain the number `p = e + E s` of every side of every face (`SD`), and the kernel looks into a table of
the darts (`dts`). The edges `(a, c)` must be sorted by `a + 64 c`. -/

@[expose] public noncomputable section
namespace Lines.Pair
open Tammes.FaceK (force and2)
open Tammes.CertK (fld)
def or2 (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a

/-- the constants that depend only on the number of lines -/
structure Cq where
  (J PZ K KW D S E f n K24 KE L n2 full Z : Nat)
def mkCq (n : Nat) : Cq :=
  let E := Nat.sub (Nat.mul 3 n) 3; let f := Nat.sub (Nat.mul 2 n) 2
  ⟨Tammes.CertK.Row.lanes 20 1 E, plc 0 E, Tammes.CertK.Row.lanes 48 34359738367 f, Tammes.CertK.Row.lanes 20 32767 n, Nat.add 1 (Nat.pow 2 (Nat.mul 20 E)), Nat.mul 20 E, E, f, n,
    Tammes.CertK.Row.lanes 24 n E, Nat.pow 2 (Nat.mul 24 E), Nat.mul 20 E, Nat.mul 2 n, Nat.sub (Nat.pow 2 (Nat.mul 2 E)) 1, rootQ E⟩
def Cq.P (C : Cq) (G : List Fq) (MU : List Nat) : Mq := ⟨G, MU, C.J, C.PZ, C.K, C.KW, C.D, C.S, C.E, C.f, C.n⟩

/-- the places of the sides of the faces -/
def mkFqS (E k : Nat) (s : Nat × Nat × Nat) : Fq :=
  force (Nat.mod s.1 E) fun i => force (Nat.mod s.2.1 E) fun j => force (Nat.mod s.2.2 E) fun l =>
  ⟨Nat.mul 20 i, Nat.mul 20 j, Nat.mul 20 l, Nat.mul 20 s.1, Nat.mul 20 s.2.1, Nat.mul 20 s.2.2, Nat.add 64 (Nat.mul 24 i), Nat.add 64 (Nat.mul 24 j), Nat.add 64 (Nat.mul 24 l), Nat.mul 48 k⟩
def mkGS (E : Nat) : Nat → List (Nat × Nat × Nat) → List Fq
  | _, [] => []
  | k, s :: l => mkFqS E k s :: mkGS E (Nat.succ k) l

/-- **The edges** `(a, c)`: `a < c mod n`, `c < 2 n`, sorted by `a + 64 c`; `A`, `C`, `D`: the lanes `a`, `c`, antipode of `c`; `M`: the lanes of all `MU` -/
def edg (n n2 L : Nat) (EL : List (Nat × Nat)) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool) (fun _ _ _ A C D M k => k A C D M)
    (fun p _ ih o w v A C D M k =>
      force (Nat.mod p.2 n) fun m => force (Nat.add p.1 (Nat.mul 64 p.2)) fun c =>
      and2 (Nat.blt p.1 m) (and2 (Nat.blt p.2 n2) (and2 (Nat.blt o c)
        (force (Nat.add A (Nat.mul w p.1)) fun A => force (Nat.add C (Nat.mul w p.2)) fun C =>
         force (Nat.add D (Nat.mul w (Bool.rec (motive := fun _ => Nat) (Nat.sub p.2 n) (Nat.add p.2 n) (Nat.blt p.2 n)))) fun D =>
         force (Nat.add M (Nat.mul v (Nat.add (Nat.pow 2 (Nat.mul L p.1)) (Nat.pow 2 (Nat.mul L m))))) fun M =>
         force (Nat.mul w 16777216) fun w => force (Nat.mul v 1048576) fun v => ih c w v A C D M k)))) EL
/-- the table: the lane `e` is `a → c` and `τ c → τ a`, the lane `E + e` is `c → a` and `τ a → τ c` -/
def dts (KE K A C D : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add A (Nat.mul 64 C)) (Nat.add (Nat.mul 4096 D) (Nat.mul 262144 (Nat.add A K))))
    (Nat.mul KE (Nat.add (Nat.add C (Nat.mul 64 A)) (Nat.add (Nat.mul 4096 (Nat.add A K)) (Nat.mul 262144 D))))
/-- the side `x u` has the number `p` -/
def sidT (T x u p : Nat) : Bool :=
  force (Nat.land (Nat.shiftRight T (Nat.mul 24 p)) 16777215) fun v => force (Nat.add x (Nat.mul 64 u)) fun c => or2 (Nat.beq (Nat.land v 4095) c) (Nat.beq (Nat.shiftRight v 12) c)
/-- **The faces**: `S`: the set of the numbers of the sides, in the end all -/
def fcs (T full : Nat) (SD : List (Nat × Nat × Nat)) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun _ S => Nat.beq S full)
    (fun p _ ih F S => force (Nat.mod F 64) fun x => force (Nat.mod (Nat.shiftRight F 6) 64) fun y => force (Nat.mod (Nat.shiftRight F 12) 64) fun z =>
      and2 (sidT T x y p.1) (and2 (sidT T y z p.2.1) (and2 (sidT T z x p.2.2)
        (force (Nat.lor (Nat.lor S (Nat.pow 2 p.1)) (Nat.lor (Nat.pow 2 p.2.1) (Nat.pow 2 p.2.2))) fun S => force (Nat.shiftRight F 18) fun F => ih F S)))) SD
/-- the numbers `MU` are the digits of `M` to the base `2 ^ L` -/
def digs (B : Nat) (MU : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun M => Nat.beq M 0) (fun u _ ih M => and2 (Nat.beq (Nat.mod M B) u) (force (Nat.div M B) ih)) MU
def lenE {α : Type} (l : List α) : Nat → Bool := List.rec (motive := fun _ => Nat → Bool) (fun n => Nat.beq n 0) (fun _ _ ih n => and2 (Nat.ble 1 n) (force (Nat.pred n) ih)) l
/-- **the data of the map and of the numerals `MU`** -/
def headF (C : Cq) (F : Nat) (EL : List (Nat × Nat)) (SD : List (Nat × Nat × Nat)) (MU : List Nat) : Bool :=
  and2 (and2 (Nat.ble C.n 32) (Nat.blt 1 C.n)) (and2 (lenE EL C.E) (and2 (lenE SD C.f) (and2 (lenE MU C.n)
    (edg C.n C.n2 C.L EL 0 1 1 0 0 0 0 fun X Y Z M => and2 (digs (Nat.pow 2 C.L) MU M) (force (dts C.KE C.K24 X Y Z) fun T => fcs T C.full SD F 0)))))
/-- the symmetries; nothing to do for an empty list -/
def autsF (n F : Nat) (EL : List (Nat × Nat)) (AU : List (Nat × Nat)) : Bool := List.rec (motive := fun _ => Bool) true (fun _ _ _ => autsQ n F EL AU) AU

/-- **The data of a map**, checked by the kernel when they are declared. `C`: the constants of the case. -/
structure MapC (C : Cq) where
  F : Nat
  EL : List (Nat × Nat)
  SD : List (Nat × Nat × Nat)
  MU : List Nat
  P : Mq
  AU : List (Nat × Nat)
  (E nA : Nat)
  hP : P = C.P (mkGS C.E 0 SD) MU
  hd : headF C F EL SD MU = true
  hA : autsF C.n F EL AU = true
  cE : E = C.E
  cA : nA = AU.length

/-- **A chain of boxes**: from every box of the list `W` (length `k`) the certificates lead to the boxes `Ex`. A large tree is cut into parts, one kernel evaluation for each part; the exits of a part are
starts of later parts or boxes of `Ex`. -/
inductive Chn (one : Rq → Nat → Bool) (E nA : Nat) (AU : List (Nat × Nat)) (Ex : List Nat) : Nat → List Nat → Prop
  | nil {k : Nat} (h : k = Ex.length) : Chn one E nA AU Ex k Ex
  | cons {k : Nat} {W : List Nat} {Z : Nat} {t : Tr} (c : Chn one E nA AU Ex k W) (h : run one E nA k AU W t Z = true) : Chn one E nA AU Ex (Nat.succ k) (Z :: W)

/-- **A map with a tree of certificates** that leads from the whole space to the boxes `Ex`. `T`: the tables, `PT`: the path rows. -/
structure Cert (C : Cq) (T : Tammes.CertK.Row.T8) (PT : List (Nat × Nat × Nat)) (Ex : List Nat) where
  M : MapC C
  k : Nat
  W : List Nat
  ch : Chn (one T PT M.P) M.E M.nA M.AU Ex k (C.Z :: W)
end Lines.Pair
