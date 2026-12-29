module
public import Lines.ForbidK

/-! # Small forbidden maps with the rim layer: the readable test of one row, Init only

`Rw`: a row of Lines/ForbidK.lean, and `pay` (payment `m_e` of a rim side, by the key of its edge) and `rv` (payment `r_i` of a marked corner at the vertex `i`).
A RIM SIDE has one known dart `x → y` and one missing dart `y → x`; its entry in `tab` has the convexity of the edge and BOTH charges (`chg r (code x y)` at the known, `chg r (code y x)` at the missing incidence).
Differences to `rowOK`: there is no `conv` (each edge of `tab` has its own convexity on both incidences), `bal2` counts both incidences of every edge of `tab`, `low2` has the marked corners, `layer1`, `layer2` are new,
the sum has `- Σ pay`. -/

@[expose] public noncomputable section
namespace Lines.Forbid.Rim
open Lines.Gen (anti distinct)
open Tammes.FaceK (force)
open Tammes.CertK.Blk (Bk)

structure Rw extends Row where
  (pay : List (Nat × Int)) (rv : List Int)

abbrev Fs := List (Nat × Nat × Nat)
def pm (r : Rw) (x y : Nat) : Int := List.rec 0 (fun e _ ih => bif Nat.beq e.1 (key (code x y)) then e.2 else ih) r.pay
def rc (r : Rw) (a : Nat) : Int := r.rv.getD (Nat.div a 2) 0
def seen (F : Fs) (x y : Nat) : Bool := (codes F).contains (code x y)
/-- the darts of the small map on both sheets -/
def darts (F : Fs) : List (Nat × Nat) := (crns F).flatMap fun c => [(c.1, c.2.1), (anti c.2.1, anti c.1)]
/-- the known darts of the rim sides, on both sheets -/
def rims (F : Fs) : List (Nat × Nat) := (darts F).filter fun d => !seen F d.2 d.1
/-- the number of gaps at the vertex `i`: edges minus corners -/
def gaps (r : Rw) (F : Fs) (i : Nat) : Nat := Nat.sub (nb r.toRow i) (nc F i)
/-- the vertex of the label `a` has one gap, and exactly one corner is missing for every possible degree; the same, and at least two are missing -/
def closes (r : Rw) (p : Pat) (a : Nat) : Bool :=
  Nat.beq (gaps r p.faces (Nat.div a 2)) 1 && r.cls.all fun c => !may p r.toRow (Nat.div a 2) c || Nat.beq c.d (nc p.faces (Nat.div a 2) + 1)
def wide (r : Rw) (p : Pat) (a : Nat) : Bool :=
  Nat.beq (gaps r p.faces (Nat.div a 2)) 1 && r.cls.all fun c => !may p r.toRow (Nat.div a 2) c || !Nat.beq c.d (nc p.faces (Nat.div a 2) + 1)

/-- (R1) the missing triangle `y x t` behind the known dart `x → y`, `t` of any degree; one sheet is enough, and it does not matter which one (the other one has the two sides at `t` in the other order) -/
def one1 (L : List Bk) (r : Rw) (x y : Nat) (e : Cl) : Bool :=
  tileOK L (sd r.toRow y x) (mk (wt r.toRow x + e.w) r.p0 (-r.z)) (mk (e.w + wt r.toRow y) r.p0 (-r.z)) (pm r x y + rc r x + rc r y + e.P)
def layer1 (L : List Bk) (r : Rw) (p : Pat) : Bool :=
  (crns p.faces).all fun c => seen p.faces c.2.1 c.1 || (closes r p c.1 || (closes r p c.2.1 || r.cls.all fun e => Nat.beq e.q 0 || (one1 L r c.1 c.2.1 e || one1 L r (anti c.2.1) (anti c.1) e)))
/-- the triangle with the dart `b → a` is not missing: `a → b` is known, or the two lines are already joined by the edge with the other sign -/
def joined (F : Fs) (a b : Nat) : Bool := seen F a b || (seen F a (anti b) || seen F (anti b) a)
/-- (R2), (R3) the missing triangle `v a b` between the known darts `a → v` and `v → b`; an edge `a b` that is not in `tab` has `p0` and the charge `-z` in `sd` -/
def two1 (L : List Bk) (r : Rw) (F : Fs) (a v b : Nat) : Bool :=
  tileOK L (sd r.toRow v a) (sd r.toRow a b) (sd r.toRow b v) (pm r a v + pm r v b + (bif seen F b a then pm r a b else 0) + rc r v + rc r a + rc r b)
def layer2 (L : List Bk) (r : Rw) (p : Pat) : Bool :=
  (rims p.faces).all fun d => Nat.beq (Nat.land d.2 1) 1 || (wide r p d.2 || (rims p.faces).all fun q => !Nat.beq q.1 d.2 || (joined p.faces d.1 q.2 || two1 L r p.faces d.1 d.2 q.2))

/-- (V) `n` marked corners at the vertex `i` of degree `c.d`; `corr` of ForbidK with `nc + n` corners -/
def cor2 (lo hi : Int) (r : Rw) (F : Fs) (i : Nat) (c : Cl) (n : Nat) : Int := corr lo hi (r.s.getD i 0) c (nc F i + n) - n * r.rv.getD i 0 * scl
/-- the possible numbers of marked corners: `m` missing corners in `g` gaps -/
def nums (g m : Nat) : List Nat := (List.range (2 * g + 1)).filter fun n => Nat.ble n m && Nat.ble (min m (bif Nat.beq g 0 then 0 else g + 1)) n
def low2 (lo hi : Int) (p : Pat) (r : Rw) (i : Nat) : Int :=
  r.cls.foldr (fun c ih => bif may p r.toRow i c then (nums (gaps r p.faces i) (c.d - nc p.faces i)).foldr (fun n v => min (cor2 lo hi r p.faces i c n) v) ih else ih) (10 ^ 60)

/-- the multipliers of the length inequalities are at most the charges of the two incidences -/
def bal2 (r : Rw) (l : List (Nat × Int)) : Bool := r.tab.all fun e => decide (load l e.k ≤ (e.b + r.z) + (e.b' + r.z))
/-- all tests that need no table: `n` vertices with the numbers `0 … n - 1`; `tab` has exactly the edges of the small map -/
def shape2 (pr : Rows.Sparse.Prices) (ds : List (Nat × Nat)) (p : Pat) (r : Rw) : Bool :=
  let n := r.s.length
  decide (r.cls.map (fun c => (c.d, c.q)) = ds) && ((crns p.faces).all (fun c => Nat.blt c.1 64 && (Nat.blt (Nat.div c.1 2) n && !Nat.beq (Nat.div c.1 2) (Nat.div c.2.1 2))) &&
  (((List.range n).all fun i => Nat.ble 1 (nc p.faces i)) && (p.degs.all (fun q => Nat.ble 1 q.2 && Nat.ble 1 (nc p.faces (Nat.div q.1 2))) && (distinct 0 (p.degs.map fun q => Nat.div q.1 2) &&
  (distinct 0 (codes p.faces) && (decide (0 ≤ r.z) && (nonneg r.p0 && (grow 0 r.tab && (r.path.all (pathOK pr) && r.star.all (starOK pr p)))))))))) &&
  (r.tab.all (fun e => nonneg e.p && ((codes p.faces).contains e.k || (codes p.faces).contains (Nat.xor e.k 65))) && ((codes p.faces).all (fun c => r.tab.any fun t => Nat.beq t.k (key c)) &&
  ((loads p r.toRow).all (fun e => r.tab.any fun t => Nat.beq t.k e.1) && bal2 r (loads p r.toRow))))
/-- the payments of the rim sides, each one once -/
def paid (r : Rw) (F : Fs) : Int := (((crns F).filter fun c => !seen F c.2.1 c.1).map fun c => pm r c.1 c.2.1).sum
def total2 (pr : Rows.Sparse.Prices) (lo hi : Int) (p : Pat) (r : Rw) : Int :=
  base r.cls + isum (fun i => low2 lo hi p r i) r.s.length + (gain pr p r.toRow - 2 * r.z * pr.budget) * 655360000 - (r.m.sum + paid r p.faces) * scl
/-- **The test of a row with rim layer**, without the triangles outside (`miss` as before) -/
def rimOK (L : List Bk) (pr : Rows.Sparse.Prices) (lo hi : Int) (ds : List (Nat × Nat)) (p : Pat) (r : Rw) : Bool :=
  shape2 pr ds p r && (decide (0 < total2 pr lo hi p r) && (known L r.toRow p.faces && (layer1 L r p && layer2 L r p)))
end Lines.Forbid.Rim
