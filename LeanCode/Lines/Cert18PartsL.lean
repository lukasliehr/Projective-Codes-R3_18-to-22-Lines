import Lines.Cert18Parts

/-! # Many subtrees: one test of the order for all of them

`CertP.joinT` (Lines/Cert18Parts.lean) has one test `by decide +kernel` for each subtree, and each of these goals repeats the list of all later subtrees; so the closing proof grows with the square of the number of subtrees
(302 subtrees: 81 s, 3.7 GB). Here the proofs of the subtrees are only collected (`PartsL`), and a single test `ordQ` runs through the whole list. -/

noncomputable section
namespace Lines.Pair
open Tammes Tammes.CertK Tammes.CertK.Row
open Tammes.CertK.Blk (Good)
variable {n N : ℕ} [NeZero N] (h : N = n + n)

/-- the subtrees: for each one its end boxes and its first box -/
inductive PartsL (one : Rq → ℕ → Bool) (E nA : ℕ) (AU : List (ℕ × ℕ)) : List (List ℕ × ℕ) → Prop
  | nil : PartsL one E nA AU []
  | cons {Ls W : List ℕ} {k Z : ℕ} {l : List (List ℕ × ℕ)} (r : Chn one E nA AU Ls k (Z :: W)) (t : PartsL one E nA AU l) : PartsL one E nA AU ((Ls, Z) :: l)
theorem PartsL.app {one : Rq → ℕ → Bool} {E nA : ℕ} {AU : List (ℕ × ℕ)} {l m : List (List ℕ × ℕ)} (a : PartsL one E nA AU l) (b : PartsL one E nA AU m) : PartsL one E nA AU (l ++ m) := by
  induction a with
  | nil => exact b
  | cons r _ ih => exact .cons r ih

/-- every end box is a final box or the first box of a later subtree -/
def ordQ (Es : List ℕ) : List (List ℕ × ℕ) → Bool
  | [] => true
  | p :: l => (p.1.all fun L => l.any (fun q => Nat.beq L q.2) || Es.any (Nat.beq L)) && ordQ Es l

theorem PartsL.toT {one : Rq → ℕ → Bool} {E nA : ℕ} {AU : List (ℕ × ℕ)} {Es : List ℕ} {l : List (List ℕ × ℕ)} (a : PartsL one E nA AU l) (o : ordQ Es l = true) : PartsT one E nA AU Es (l.map Prod.snd) := by
  induction a with
  | nil => exact .nil
  | cons r _ ih =>
    rw [ordQ, Bool.and_eq_true] at o
    refine .cons r (List.all_eq_true.mpr fun L hL => ?_) (ih o.2)
    have q := List.all_eq_true.mp o.1 L hL
    rw [List.any_map, Bool.or_comm]; exact q

/-- **The upper part and the subtrees together**: as `CertP.joinT`, with one test for the order of all subtrees. -/
theorem CertP.joinL {c0 : ℝ} {C : Cq} {T : T8} {cn cd : ℕ} {Ex : List ℕ} (c : CertP C T cn cd Ex) (eC : C = mkCq n) (hc : c0 = (cn : ℝ) / cd) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2)
    (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) {Es : List ℕ} {l : List (List ℕ × ℕ)} (q : PartsL (one T c.PT c.c.M.P) c.c.M.E c.c.M.nA c.c.M.AU l)
    (o : ordQ Es ((Ex, 0) :: l) = true) : MapQ n c.c.M.F c.c.M.EL ∧ Into h c0 c.c.M.F c.c.M.EL (rootQ c.c.M.EL.length) Es := by
  rw [ordQ, Bool.and_eq_true] at o
  refine c.joinT h eC hc h1 h2 HT (q.toT o.2) (List.all_eq_true.mpr fun L hL => ?_)
  have q := List.all_eq_true.mp o.1 L hL
  rw [List.any_map]; exact q

end Lines.Pair
#print axioms Lines.Pair.CertP.joinL
