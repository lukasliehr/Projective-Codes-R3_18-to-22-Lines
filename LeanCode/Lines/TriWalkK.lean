import Lines.TriStK

/-! # Trees of states: the program (Init only)

The box is the state of `Lines/TriStK.lean`: for every edge the ends of its product as natural numbers, unit `2^-30`.
`walk` goes through a tree: a step with rows, a cut of one product, the convexity cut of a hull edge, and leaves in regions that are known. A tree can be cut into modules: a leaf may name the box of another tree. -/

noncomputable section
namespace Lines.TriS
open Tammes.Loc.K Tammes.Loc.K.Ps

/-- a tree of states -/
inductive Nd where
  /-- the step excludes the whole box -/
  | dead (p : Stp)
  /-- a step gives a smaller box -/
  | stp (p : Stp) (t : Nd)
  /-- the product of the edge `i`: at most `v` / at least `v` -/
  | cut (i v : Nat) (l r : Nd)
  /-- the convexity cut number `j` of the list `qs`: the edge `i` between two triangles whose other sides are `a b` and `c d`: `1 + x_i >= min (x_a + x_b) (x_c + x_d)` -/
  | low (j : Nat) (t : Nd)
  /-- the convexity cut number `j` excludes the whole box: its new lower end is above the upper end -/
  | emp (j : Nat)
  /-- the box lies in the known region number `j` -/
  | leaf (j : Nat)

/-- `a` contains `b`; the lists have the same length -/
def sub : List Iv → List Iv → Bool
  | [], [] => true
  | a :: l, b :: m => nd (Nat.ble a.lo b.lo) (nd (Nat.ble b.hi a.hi) (sub l m))
  | _, _ => false

/-- an edge with a convexity cut: `(i, a, b, c, d)` -/
abbrev Quad := Nat × Nat × Nat × Nat × Nat
/-- the numbers of the cuts are in range (once for a map) -/
def quadOk (m : Nat) (qs : List Quad) : Bool := qs.all fun q => nd (Nat.blt q.1 m) (nd (Nat.blt q.2.1 m) (nd (Nat.blt q.2.2.1 m) (nd (Nat.blt q.2.2.2.1 m) (Nat.blt q.2.2.2.2 m))))

/-- the new lower end of the convexity cut (the old one, if that is larger) -/
def lowE (one : Nat) (st : List Iv) (i a b c d : Nat) (k : Nat → Bool) : Bool :=
  fc (Nat.add (st.getD a ⟨0, 0⟩).lo (st.getD b ⟨0, 0⟩).lo) fun u => fc (Nat.add (st.getD c ⟨0, 0⟩).lo (st.getD d ⟨0, 0⟩).lo) fun v =>
  fc (Nat.sub (Bool.rec (motive := fun _ => Nat) v u (Nat.ble u v)) one) fun u => fc (st.getD i ⟨0, 0⟩).lo fun v => fc (Bool.rec (motive := fun _ => Nat) u v (Nat.ble u v)) k

def lowEnd (st : List Iv) (i a b c d : Nat) (k : Nat → Bool) : Bool := lowE 1073741824 st i a b c d k

/-- the cut `q` -/
def lowQd (st : List Iv) (q : Quad) (k : List Iv → Bool) : Bool := lowEnd st q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 fun u => stC (setLo st q.1 u) k

def empQ (st : List Iv) (q : Quad) : Bool := lowEnd st q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 fun u => Nat.blt (st.getD q.1 ⟨0, 0⟩).hi u

/-- **the walk**; `run`: one step, `qs`: the edges with a convexity cut, `regs`: the known regions as boxes -/
def walkW (run : Stp → List Iv → (List Iv → Bool) → Bool) (qs : List Quad) (regs : List (List Iv)) (t : Nd) : List Iv → Bool :=
  Nd.rec (motive := fun _ => List Iv → Bool)
    (fun p st => run p st fun _ => false)
    (fun p _ ih st => run p st ih)
    (fun i v _ _ l r st => fc v fun v => nd (stC (setHi st i v) l) (stC (setLo st i v) r))
    (fun j _ ih st => nd (Nat.blt j qs.length) (lowQd st (qs.getD j (0, 0, 0, 0, 0)) ih))
    (fun j st => nd (Nat.blt j qs.length) (empQ st (qs.getD j (0, 0, 0, 0, 0))))
    (fun j st => nd (Nat.blt j regs.length) (sub (regs.getD j []) st)) t

/-- the walk with the step of `Lines/TriStK.lean` -/
def walk (G : Geo) (tab : List Rf) (qs : List Quad) (regs : List (List Iv)) (t : Nd) (st : List Iv) : Bool := walkW (Stp.run G tab) qs regs t st

/-! ## tests that are done once for a map or for a box -/

/-- the geometry: in range, and every edge has two triangles, one with `true` and one with `false` -/
def geoOk (G : Geo) : Bool :=
  G.T.all (fun t => nd (Nat.blt t.a G.n) (nd (Nat.blt t.b G.n) (nd (Nat.blt t.c G.n) (nd (Nat.blt t.x G.E) (nd (Nat.blt t.y G.E) (Nat.blt t.z G.E))))))
    && (List.range G.E).all fun e => nd (Nat.beq ((G.T.flatMap fun t => [(t.x, t.f), (t.y, t.g), (t.z, t.h)]).count (e, true)) 1)
      (Nat.beq ((G.T.flatMap fun t => [(t.x, t.f), (t.y, t.g), (t.z, t.h)]).count (e, false)) 1)

/-- an upper bound of the angle opposite to `x` on the box, in units of 30 degrees; all products positive. `t = x - y z` is at least `x0 - y1 z1`; the comparison is with `1/2` or `sqrt 3 / 2` of
`sqrt ((1 - y^2) (1 - z^2))` -/
def cls (x y z : Iv) : Nat :=
  let p := Nat.mul y.hi z.hi; let q := Nat.mul 1073741824 x.lo
  let r := Nat.mul (Nat.sub 1152921504606846976 (Nat.mul y.hi y.hi)) (Nat.sub 1152921504606846976 (Nat.mul z.hi z.hi))
  match Nat.blt p q with
  | true => (match Nat.blt (Nat.mul (Nat.sub 1152921504606846976 (Nat.mul y.lo y.lo)) (Nat.sub 1152921504606846976 (Nat.mul z.lo z.lo))) (Nat.mul 4 (Nat.mul (Nat.sub q p) (Nat.sub q p))) with
    | true => 2
    | false => 3)
  | false => (match Nat.blt (Nat.mul 4 (Nat.mul (Nat.sub p q) (Nat.sub p q))) r with
    | true => 4
    | false => (match Nat.blt (Nat.mul 4 (Nat.mul (Nat.sub p q) (Nat.sub p q))) (Nat.mul 3 r) with
      | true => 5
      | false => 6))

/-- the classes of the three corners, with their lines -/
def clsT (st : List Iv) (t : Tr) : List (Nat × Nat) :=
  let x := st.getD t.x ⟨0, 0⟩; let y := st.getD t.y ⟨0, 0⟩; let z := st.getD t.z ⟨0, 0⟩
  [(t.a, cls x y z), (t.b, cls y z x), (t.c, cls z x y)]
def sumAt (v : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | a :: l => Nat.add (Bool.rec (motive := fun _ => Nat) 0 a.2 (Nat.beq a.1 v)) (sumAt v l)
/-- **the angles around each vertex are below `4 π` on the box** -/
def fourOk (G : Geo) (st : List Iv) : Bool :=
  st.all (fun d => nd (Nat.blt 0 d.lo) (Nat.blt d.hi 1073741824)) && (List.range G.n).all fun v => Nat.ble (sumAt v (G.T.flatMap (clsT st))) 24

/-- the start box contains the region with the bounds `b` (as in `mkReg`: lower bound `-lo / q`, upper bound `hi / q`, or the coherence `ch / cd`) -/
def rootOk (q ch cd : Nat) : List (Int × Option Nat) → List Iv → Bool
  | [], [] => true
  | r :: l, d :: m => (match r.1 with | .ofNat n => Nat.beq (Nat.add n d.lo) 0 | .negSucc n => Nat.ble (Nat.mul d.lo q) (Nat.mul 1073741824 (Nat.add n 1)))
      && (match r.2 with | some h => Nat.ble (Nat.mul 1073741824 h) (Nat.mul d.hi q) || Nat.ble (Nat.mul 1073741824 ch) (Nat.mul d.hi cd) | none => Nat.ble (Nat.mul 1073741824 ch) (Nat.mul d.hi cd))
      && rootOk q ch cd l m
  | _, _ => false

/-- the box lies in the region with the bounds `b` -/
def regOk (q : Nat) : List (Int × Option Nat) → List Iv → Bool
  | [], [] => true
  | r :: l, d :: m => (match r.1 with | .ofNat _ => true | .negSucc n => Nat.ble (Nat.mul 1073741824 (Nat.add n 1)) (Nat.mul d.lo q))
      && (match r.2 with | some h => Nat.ble (Nat.mul d.hi q) (Nat.mul 1073741824 h) | none => true) && regOk q l m
  | _, _ => false

end Lines.TriS
