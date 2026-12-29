module

public meta import Lean.Elab.Command
public meta import Lean.Compiler.NoncomputableAttr
public meta import Tammes.MainBlkTab
public import Lines.CtfChkF

/-! # The command that writes a tree of tests

`ctf_tree "16x16/2x4 32x32/2x4 128x128 -x 0:2 128x16 -x 0:2 128x32" [T0.rows, T1.rows, ..]` declares the tree `T : Tr` and its shape `S : Sh` (Lines/CtfChkF.lean); the tables are found by their numbers of
levels and parts, all nested. A stage `16x16/2x4`: the table 16x16, and behind it regions of 2 levels and 4 parts of this table, each with its own block of the next table; the last stage has no size.
`-x 0:2 128x16`: the regions with levels 0 .. 2 of the first table are first tested with the whole triangle of the table 128x16. This program is not trusted: `wf` checks its numbers in the kernel. -/

public meta section
open Lean Elab Command Tammes.CertK.Blk.Lite

namespace Lines.Ctf.Gen

/-- a table: `K` levels, `m` parts, the eight functions of (level, place) as in `blk_lite` -/
structure Tb where
  (K m : Nat) (F : Array (Array (Array Nat)))
  deriving Inhabited
def mkTb (rows : Array Nat) : Tb :=
  let n := Nat.log2 rows[0]! / 40 / 21
  let off : Int := 262144
  let R := rows.map (ent n)
  let K := R.size
  let ext (c : Nat) (big : Bool) : Array (Array Int) := ((List.range K).map fun a => ((List.range n).map fun i => Id.run do
    let mut u := R[a]![1 + 21 * i + c]!
    for a' in [a - 1:min K (a + 2)] do
      for i' in [i - 1:min n (i + 2)] do
        u := (if big then max else min) u (R[a']![1 + 21 * i' + c]!)
    return u).toArray).toArray
  let U := (ext 7 true).map fun r => r.map fun x => min 4095 (max 0 (x / 64))
  let Lo := (ext 8 false).map fun r => r.map fun x => min 3072 (max 0 (-((-x) / 64)))
  let f (c k i : Nat) : Nat := (match c with
    | 0 => off + R[k]![1 + 21 * i + 5]! | 1 => off - R[k]![1 + 21 * i + 6]! | 2 => off + R[k]![1 + 21 * i + 7]! | 3 => off - R[k]![1 + 21 * i + 8]!
    | 4 => off + R[k]![1 + 21 * i + 9]! | 5 => off + R[k]![1 + 21 * i + 11]! | 6 => off - R[k]![1 + 21 * i + 12]!
    | _ => U[k]![i]! + 262144 * (4095 - Lo[k]![i]!)).toNat
  ⟨K - 1, n - 1, ((List.range 8).map fun c => ((List.range K).map fun k => ((List.range n).map fun i => f c k i).toArray).toArray).toArray⟩

partial def joinB (b : Nat) (a : Array Nat) (i j : Nat) : Nat :=
  if j ≤ i then 0 else if j = i + 1 then a[i]! else let k := (i + j) / 2; joinB b a i k + (joinB b a k j) <<< (b * (k - i))
/-- the sum of `f x 2 ^ (b x)`, `x < n` -/
def jn (b n : Nat) (f : Nat → Nat) : Nat := let a := ((List.range n).map f).toArray; joinB b a 0 n

/-- a region -/
structure R6 where
  (k0 k1 i0 i1 j0 j1 : Nat)
/-- a block of the table `g` and its constant -/
structure Blc where
  (g k i j q p r : Nat) (e : Expr)
structure Cx where
  (KK MM : Nat) (T : Array Tb) (St : Array (Nat × Nat × Nat)) (Xt : List (Nat × Nat × Nat)) (ns : Name)
structure State where
  (sd : Std.HashMap (List Nat) Expr := {}) (nu : Std.HashMap (List Nat) Expr := {}) (n : Nat := 0) (tests lanes bytes : Nat := 0)
abbrev GM := ReaderT Cx (StateRefT State CommandElabM)

def new (p : String) (t v : Expr) : GM Expr := do
  let n := (← get).n; modify fun s => { s with n := n + 1 }
  let nm := Name.mkSimple s!"{p}{n}"
  decl nm t v; return mkConst ((← read).ns ++ nm)
def nat : Expr := mkConst ``Nat
def lit (v : Nat) : Expr := mkRawNatLit v
def cnt (v : Nat) : GM Unit := modify fun s => { s with bytes := s.bytes + v.log2 / 8 + 1 }
/-- a number, found again by its key -/
def num (key : List Nat) (v : Unit → Nat) : GM Expr := do
  if let some e := (← get).nu[key]? then return e
  let v := v (); cnt v
  let e ← new "n" nat (lit v); modify fun s => { s with nu := s.nu.insert key e }; return e
/-- the table of a side: `v = 0`: places `s + y`, `1`: `s + z`, `2`: `s - y - z` -/
def side (g v k q p r s : Nat) : GM Expr := do
  let key := [g, v, k, q, p, r, s]
  if let some e := (← get).sd[key]? then return e
  let T := (← read).T[g]!
  let w := 36 * (r + 1); let o1 := jn 36 (r + 1) fun _ => 1; let o2 := jn w (p + 1) fun _ => 1
  let mut a : Array Expr := #[]
  for c in [0:8] do
    let x := jn (w * (p + 1)) (q + 1) fun x => let f := T.F[c]![k + x]!
      match v with
      | 0 => jn w (p + 1) fun y => f[s + y]! * o1
      | 1 => (jn 36 (r + 1) fun z => f[s + z]!) * o2
      | _ => let S := jn 36 (p + r + 1) fun t => f[s - t]!; jn w (p + 1) fun y => (S >>> (36 * y)) % 2 ^ w
    cnt x; a := a.push (lit x)
  let e ← new "s" (mkConst ``Tammes.CertK.Blk.Sd) (mkAppN (mkConst ``Tammes.CertK.Blk.Sd.mk) a)
  modify fun s => { s with sd := s.sd.insert key e }; return e
def hi : Nat := 34359738368
def blk (g : Nat) (R : R6) : GM Blc := do
  let c ← read; let T := c.T[g]!; let a := c.KK / T.K; let b := c.MM / T.m
  let k := R.k0 / a; let q := R.k1 / a - k; let i := R.i0 / b; let p := R.i1 / b - i; let j := R.j0 / b; let r := R.j1 / b - j; let e := T.m - (i + j)
  let N := (q + 1) * ((p + 1) * (r + 1))
  let sA ← side g 0 k q p r i; let sB ← side g 1 k q p r j; let sC ← side g 2 k q p r e
  let o ← num [0, N] fun _ => jn 36 N fun _ => 1
  let h ← num [1, N] fun _ => hi * jn 36 N fun _ => 1
  let u ← num [2, q, p, r, min e (p + r)] fun _ => jn (36 * ((p + 1) * (r + 1))) (q + 1) fun _ => jn (36 * (r + 1)) (p + 1) fun y => jn 36 (r + 1) fun z => if y + z ≤ e then hi else 0
  return ⟨g, k, i, j, q, p, r, ← new "k" (mkConst ``Tammes.CertK.Blk.Bk) (mkAppN (mkConst ``Tammes.CertK.Blk.Bk.mk) #[sA, sB, sC, o, h, u])⟩
/-- the lanes of the nodes of the region -/
def mask (E : Blc) (R : R6) : GM Expr := do
  let c ← read; let T := c.T[E.g]!; let a := c.KK / T.K; let b := c.MM / T.m
  let k0 := R.k0 / a - E.k; let k1 := R.k1 / a - E.k; let i0 := R.i0 / b - E.i; let i1 := R.i1 / b - E.i; let j0 := R.j0 / b - E.j; let j1 := R.j1 / b - E.j
  num [3, E.q, E.p, E.r, k0, k1, i0, i1, j0, j1] fun _ =>
    let A := jn 36 (E.r + 1) fun z => if j0 ≤ z ∧ z ≤ j1 then hi else 0
    let B := jn (36 * (E.r + 1)) (E.p + 1) fun y => if i0 ≤ y ∧ y ≤ i1 then A else 0
    jn (36 * ((E.p + 1) * (E.r + 1))) (E.q + 1) fun x => if k0 ≤ x ∧ x ≤ k1 then B else 0
def TR (v : Expr) : GM Expr := new "t" (mkConst ``Lines.Ctf.Tr) v
def SH (v : Expr) : GM Expr := new "h" (mkConst ``Lines.Ctf.Sh) v
def app (c : Name) (a : Array Expr) : Expr := mkAppN (mkConst c) a
def st (E : Blc) (x : Expr × Expr) : GM (Expr × Expr) := do
  modify fun s => { s with tests := s.tests + 1, lanes := s.lanes + (E.q + 1) * ((E.p + 1) * (E.r + 1)) }
  return (app ``Tr.st #[E.e, x.1], app ``Sh.st #[lit E.g, app ``Bs.mk (#[E.k, E.i, E.j, E.q, E.p, E.r].map lit), x.2])
def nd (E : Blc) (A B : R6) (a c : Nat) (x y : Expr × Expr) : GM (Expr × Expr) := do
  return (← TR (app ``Tr.nd #[← mask E A, ← mask E B, x.1, y.1]), ← SH (app ``Sh.nd #[lit a, lit c, x.2, y.2]))
mutual
/-- the tree for the region `R` after the test `E` of the stage `s` -/
partial def behind (E : Blc) (R : R6) (s : Nat) : GM (Expr × Expr) := do
  let c ← read; let (g, dk, w) := c.St[s]!
  if dk = 0 then return (mkConst ``Tr.no, mkConst ``Sh.no)
  let T := c.T[g]!; lev E R s (dk * (c.KK / T.K)) (w * (c.MM / T.m))
partial def lev (E : Blc) (R : R6) (s dk w : Nat) : GM (Expr × Expr) := do
  let c ← read
  if s = 0 ∧ R.k1 - R.k0 = dk then
    let (a, b) ← lvl E R s dk w
    decl (.mkSimple s!"LT{R.k0 / dk}") (mkConst ``Lines.Ctf.Tr) a; decl (.mkSimple s!"LS{R.k0 / dk}") (mkConst ``Lines.Ctf.Sh) b
    return (mkConst (c.ns ++ .mkSimple s!"LT{R.k0 / dk}"), mkConst (c.ns ++ .mkSimple s!"LS{R.k0 / dk}"))
  lvl E R s dk w
/-- the levels are cut into parts of `dk`; `LT<j>`, `LS<j>`: tree and shape of the part `j` of the first table -/
partial def lvl (E : Blc) (R : R6) (s dk w : Nat) : GM (Expr × Expr) := do
  let c ← read
  if R.k1 - R.k0 > dk then
    let k := R.k0 + (R.k1 - R.k0) / dk / 2 * dk
    let A := { R with k1 := k }; let B := { R with k0 := k }
    return ← nd E A B 0 k (← lev E A s dk w) (← lev E B s dk w)
  let u := c.KK / c.T[c.St[0]!.1]!.K
  match if s = 0 then c.Xt.filter fun (x, y, _) => x * u ≤ R.k0 ∧ R.k1 ≤ y * u else [] with
  | [] =>
    let a := c.KK / c.T[E.g]!.K; let q := dk / a; let f := R.k0 / a - E.k
    if E.q = q then parts E R s w
    else
      let l := (E.p + 1) * (E.r + 1)
      let x ← parts { E with k := E.k + f, q := q } R s w
      return (← TR (app ``Tr.sh #[lit (36 * (f * l)), ← num [4, (q + 1) * l] fun _ => 2 ^ (36 * ((q + 1) * l)) - 1, x.1]), ← SH (app ``Sh.sh #[lit f, lit q, x.2]))
  | l => first l R s w
partial def first (l : List (Nat × Nat × Nat)) (R : R6) (s w : Nat) : GM (Expr × Expr) := do
  match l with
  | [] => throwError "first"
  | (_, _, g) :: l =>
    let F ← blk g R
    let (a, b) ← st F (← if l.isEmpty then parts F R s w else first l R s w)
    return (← TR a, ← SH b)
partial def parts (E : Blc) (R : R6) (s w : Nat) : GM (Expr × Expr) := do
  let c ← read; let p := (R.i1 - R.i0) / w; let r := (R.j1 - R.j0) / w
  if p = 1 ∧ r = 1 then
    let F ← blk c.St[s + 1]!.1 R
    let (a, b) ← st F (← behind F R (s + 1))
    return (← TR a, ← SH b)
  let up (B : R6) (x : Expr × Expr) (a c : Nat) (t : Bool) : GM (Expr × Expr) := do if t then return (x.1, ← SH (app ``Sh.lo #[lit a, lit c, x.2])) else return x
  if r ≤ p then
    let q := R.i0 + p / 2 * w; let A := { R with i1 := q }; let B := { R with i0 := q }; let j := min R.j1 (c.MM - q)
    let x ← parts E A s w; let y ← parts E { B with j1 := j } s w
    nd E A B 1 q x (← up B y 2 (c.MM - q) (j < R.j1))
  else
    let q := R.j0 + r / 2 * w; let A := { R with j1 := q }; let B := { R with j0 := q }; let i := min R.i1 (c.MM - q)
    let x ← parts E A s w; let y ← parts E { B with i1 := i } s w
    nd E A B 2 q x (← up B y 1 (c.MM - q) (i < R.i1))
end

elab "ctf_tree " s:str "[" rows:ident,* "]" : command => do
  let env ← getEnv
  let mut T : Array Tb := #[]
  for r in rows.getElems do
    let nm ← liftCoreM <| realizeGlobalConstNoOverload r
    let some R := readL env (mkConst nm) #[] | throwError "rows"
    T := T.push (mkTb R)
  let pr (x : String) (c : Char) : Nat × Nat := match x.splitOn c.toString with | [a, b] => (a.toNat!, b.toNat!) | _ => (0, 0)
  let find (x : String) : CommandElabM Nat := do
    let (K, m) := pr x 'x'
    let some i := T.findIdx? (fun t => t.K = K ∧ t.m = m) | throwError "no table {x}"
    return i
  let mut St := #[]; let mut Xt := #[]; let mut l := (s.getString.splitOn " ").filter (· ≠ "")
  while !l.isEmpty do
    match l with
    | "-x" :: r :: g :: l' => let (a, b) := pr r ':'; Xt := Xt.push (a, b, ← find g); l := l'
    | x :: l' =>
      match x.splitOn "/" with
      | [g, z] => let (a, b) := pr z 'x'; St := St.push (← find g, a, b)
      | _ => St := St.push (← find x, 0, 0)
      l := l'
    | [] => pure ()
  let KK := T.foldl (fun a t => max a t.K) 0; let MM := T.foldl (fun a t => max a t.m) 0
  let c : Cx := ⟨KK, MM, T, St, Xt.toList, ← getCurrNamespace⟩
  let go : GM Unit := do
    let R : R6 := ⟨0, KK, 0, MM, 0, MM⟩
    let E ← blk St[0]!.1 R
    let (a, b) ← st E (← behind E R 0)
    decl `T (mkConst ``Lines.Ctf.Tr) a; decl `S (mkConst ``Lines.Ctf.Sh) b
  let ((), z) ← (go.run c).run {}
  logInfo m!"units {KK} {MM}, tests {z.tests}, lanes {z.lanes}, side tables {z.sd.size}, other numbers {z.nu.size}, constants {z.n}, MB {(z.bytes / 100000).toFloat / 10}"
end Lines.Ctf.Gen
