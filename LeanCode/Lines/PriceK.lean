module

public import Tammes.FaceColK

/-! # Prices of stars for one class of degrees, Init only

A class has `c` letters; the letter `i < c` stands for the degree `dg i` (4 bits at `4 i`), and `q` lines have this degree (8 bits at `8 i` of `q`).

`A`, `E`: weights of the letters and coefficients of the edges as in `Tammes/FaceColK.lean`. `F`: the shares of the corners, `c ^ 5` fields of 32 bits; the index has the digits `d p q r s` to the
base `c`: the letter of a vertex and of four neighbours in a row, the corner lies between `q` and `r`; the field is `2 ^ 31 +` share. `tileOK`: every tile with every letter of its corners and of the vertices behind
its sides costs at least half of the sum of its three shares. `posOK`: no star has a negative slack. `dictOK`: the price of every entry of the dictionary of the search is at most the
slack of every star that it stands for. A dictionary has entries of 64 bits: `key + 2 ^ 40 * price`; the digits of `key` to the base 16 are the degree `d` of the vertex and the degrees of its
`d` neighbours in the order of the search, 0 stands for every degree. The words need to fit only into the numbers of the quotient, because the closed stars of `v` and `τ v` are disjoint. -/

@[expose] public noncomputable section
namespace Lines.Price
open Tammes.FaceK (force and2 leI)
open Tammes.CertK (Tb sd le wt cE cO)
set_option linter.unusedVariables false

def fld (F i : Nat) : Nat := Nat.mod (Nat.shiftRight F (Nat.mul 32 i)) 4294967296
def dgr (dg i : Nat) : Nat := Nat.mod (Nat.shiftRight dg (Nat.mul 4 i)) 16
def cnt (q i : Nat) : Nat := Nat.mod (Nat.shiftRight q (Nat.mul 8 i)) 256

/-! ### Tiles -/
def ix (c d p q r s : Nat) : Nat := Nat.add (Nat.mul c (Nat.add (Nat.mul c (Nat.add (Nat.mul c (Nat.add (Nat.mul c d) p)) q)) r)) s
/-- the three shares of a tile with the corners `x, y, z` and the vertices `x', y', z'` behind the opposite sides -/
def shr (c F x x' y y' z z' : Nat) : Nat := Nat.add (fld F (ix c x z' y z y')) (Nat.add (fld F (ix c y x' z x z')) (fld F (ix c z y' x y x')))
/-- half of the sum of the three fields, rounded up: the tile must cost at least this number `- 3 * 2 ^ 30` -/
def fee (c F x x' y y' z z' : Nat) : Nat := Nat.div (Nat.add (shr c F x x' y y' z z') 1) 2
/-- one tile that must pay `p - K`, a number that can be negative -/
def tileAt (T : Tb) (K A E c x x' y y' z z' p : Nat) : Bool :=
  force p fun p => force (wt A x) fun wx => force (wt A y) fun wy => force (wt A z) fun wz =>
  force (cE c E x y z z') fun e0 => force (cE c E y z x x') fun e1 => force (cE c E z x y y') fun e2 =>
  sd T.a (Nat.add wx wy) e0 (cO z z') fun S0 A0 => sd T.b (Nat.add wy wz) e1 (cO x x') fun S1 A1 => sd T.c (Nat.add wz wx) e2 (cO y y') fun S2 A2 =>
  force (Nat.add A0 (Nat.add A1 A2)) fun N => force (Nat.add (Nat.mul 262144 N) K) fun O => force (Nat.sub O p) fun M =>
  and2 (Nat.ble N 4095) (and2 (Nat.ble p O) (and2 (Nat.ble M 2147483647) (le T.one (Nat.add S0 (Nat.add S1 S2)) M)))
def tileRow (T : Tb) (c A E F i j k : Nat) : Bool :=
  force (Nat.div i c) fun x => force (Nat.mod i c) fun x' => force (Nat.div j c) fun y => force (Nat.mod j c) fun y' => force (Nat.div k c) fun z => force (Nat.mod k c) fun z' =>
  tileAt T 3221225472 A E c x x' y y' z z' (fee c F x x' y y' z z')
/-- all triples `i ≤ j ≤ k` of pairs (corner, opposite) -/
def tileOK (T : Tb) (c A E F : Nat) : Bool :=
  Tammes.FaceK.all (Nat.mul c c) fun i => Tammes.FaceK.all (Nat.mul c c) fun j => Bool.rec (motive := fun _ => Bool) true
    (Tammes.FaceK.all (Nat.mul c c) fun k => Bool.rec (motive := fun _ => Bool) true (tileRow T c A E F i j k) (Nat.ble j k)) (Nat.ble i j)
/-- the share does not depend on the direction -/
def symOK (c F : Nat) : Bool :=
  Tammes.FaceK.all c fun d => Tammes.FaceK.all c fun p => Tammes.FaceK.all c fun q => Tammes.FaceK.all c fun r => Tammes.FaceK.all c fun s => Nat.beq (fld F (ix c d p q r s)) (fld F (ix c d s r q p))

/-! ### Stars -/
/-- for all letters `i` with `q i > 0`; `k` gets the letter and the remaining numbers -/
def pick (c : Nat) (k : Nat → Nat → Bool) (q : Nat) : Bool :=
  Tammes.FaceK.all c fun i => Bool.rec (motive := fun _ => Bool) (force (Nat.sub q (Nat.pow 256 i)) fun q => k i q) true (Nat.beq (cnt q i) 0)
/-- `pick` for the digit `p`: 0 stands for every letter -/
def pickP (c dg p : Nat) (k : Nat → Nat → Bool) : Nat → Bool :=
  pick c fun i q => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true (k i q) (Nat.beq p (dgr dg i))) (k i q) (Nat.beq p 0)
/-- one more letter `d` after the three letters `W` (base `c`, `M = c ^ 3`): the new three letters and the sum -/
def put {α : Type} (c M G W s d : Nat) (f : Nat → Nat → α) : α := force (Nat.add (Nat.mul c W) d) fun i => force (Nat.add s (fld G i)) fun s => force (Nat.mod i M) fun W => f W s
def digit (key i : Nat) : Nat := Nat.mod (Nat.shiftRight key (Nat.mul 4 i)) 16
/-- the letters number `n - 1, …, 0` of `key`, then the first three letters `x, y, z` again; `W` the three letters before, `s` the sum, `L` what it must reach -/
def walk (c dg M G L x y z key : Nat) (n : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool)
    (fun W s _ => put c M G W s x fun W s => put c M G W s y fun W s => put c M G W s z fun _ s => Nat.ble L s)
    (fun n ih W s q => force (digit key n) fun p => pickP c dg p (fun d q => put c M G W s d fun W s => ih W s q) q) n
/-- the star after the first letter `x`; `n + 2` letters follow -/
def rest (c dg M G L key n x q : Nat) : Bool :=
  force (digit key (Nat.add n 1)) fun p => pickP c dg p (fun y q => force (digit key n) fun p => pickP c dg p (fun z q =>
    force (Nat.add (Nat.mul c (Nat.add (Nat.mul c x) y)) z) fun W => walk c dg M G L x y z key n W 0 q) q) q
/-- the constant `2 ^ 31 * degree - p2 - 2 V` -/
def cst (dg : Nat) (V p2 : List Int) (d : Nat) : Int := Int.sub (Int.ofNat (Nat.mul (dgr dg d) 2147483648)) (Int.add (p2.getD d 0) (Int.mul 2 (V.getD d 0)))
/-- the part of `F` for the letter `d` -/
def part (c F d : Nat) : Nat := Nat.mod (Nat.shiftRight F (Nat.mul 32 (Nat.mul (Nat.pow c 4) d))) (Nat.pow 4294967296 (Nat.pow c 4))
/-- one entry -/
def entP (den F : Nat) (V p2 : List Int) (c dg q key price : Nat) : Bool :=
  pick c (fun d q => force (dgr dg d) fun h => Bool.rec (motive := fun _ => Bool) true
    (force (part c F d) fun G => force (Nat.pow c 3) fun M => force (Nat.add (Nat.mul den price) (Int.toNat (cst dg V p2 d))) fun L =>
      force (digit key (Nat.sub h 1)) fun p => pickP c dg p (fun x q => rest c dg M G L key (Nat.sub h 3) x q) q) (Nat.beq (Nat.shiftRight key (Nat.mul 4 h)) h)) q
/-- no star has a negative slack; it is read from its smallest letter -/
def posOK (F : Nat) (V p2 : List Int) (c dg q : Nat) : Bool :=
  pick c (fun d q => and2 (leI 0 (cst dg V p2 d)) (force (part c F d) fun G => force (Nat.pow c 3) fun M => force (Int.toNat (cst dg V p2 d)) fun L =>
    pick c (fun x q => rest c dg M G L 0 (Nat.sub (dgr dg d) 3) x (Nat.shiftLeft (Nat.shiftRight q (Nat.mul 8 x)) (Nat.mul 8 x))) q)) q
/-- the entry number `i` -/
def ent (dict i : Nat) : Nat := Nat.mod (Nat.shiftRight dict (Nat.mul 64 i)) 18446744073709551616
def dictOK (den F : Nat) (V p2 : List Int) (c dg q dict len : Nat) : Bool :=
  and2 (Nat.beq (Nat.shiftRight dict (Nat.mul 64 len)) 0)
    (Tammes.FaceK.all len fun i => force (ent dict i) fun e => entP den F V p2 c dg q (Nat.mod e 1099511627776) (Nat.shiftRight e 40))

/-! ### Constants -/
/-- different letters are different degrees, all at least 3 -/
def dgOK (c dg : Nat) : Bool := Tammes.FaceK.all c fun i => and2 (Nat.ble 3 (dgr dg i)) (Tammes.FaceK.all c fun j => Bool.rec (motive := fun _ => Bool) true (Nat.beq i j) (Nat.beq (dgr dg i) (dgr dg j)))
/-- `V i ≤ 2 π w i 2 ^ 16` -/
def angOK (A : Nat) (V : List Int) (c : Nat) : Bool := Tammes.FaceK.all c fun i => leI (Int.add (Int.mul (V.getD i 0) 10000000000) (Int.ofNat (Nat.mul 4117748322926592 (wt A i)))) 0
/-- twice the budget of the lines -/
def bud (p2 : List Int) (q : Nat) (c : Nat) : Int := Nat.rec (motive := fun _ => Int) 0 (fun i s => Int.add s (Int.mul (Int.ofNat (cnt q i)) (p2.getD i 0))) c
/-- all checks of a class except for the dictionary -/
def clsOK (T : Tb) (A E F : Nat) (V p2 : List Int) (c dg q : Nat) : Bool :=
  and2 (dgOK c dg) (and2 (angOK A V c) (and2 (symOK c F) (and2 (tileOK T c A E F) (posOK F V p2 c dg q))))

end Lines.Price
