import Lines.CertPairPath

/-! # A large tree in several modules

The upper part of the tree is a certificate `c : CertP C T cn cd Ex` (Lines/CertPairPathK.lean); its exits are starts of subtrees (`pair_parts`, Lines/CertPairPartText.lean) or final boxes `Es`. -/

noncomputable section
namespace Lines.Pair
open Tammes Tammes.CertK Tammes.CertK.Row
open Tammes.CertK.Blk (Good)
variable {n N : ℕ} [NeZero N] (h : N = n + n)

/-- **Subtrees**: from each box of the list `l` a chain of boxes leads to the final boxes `Es`. -/
inductive Parts (one : Rq → ℕ → Bool) (E nA : ℕ) (AU : List (ℕ × ℕ)) (Es : List ℕ) : List ℕ → Prop
  | nil : Parts one E nA AU Es []
  | cons {Ls W l : List ℕ} {k Z : ℕ} (r : Chn one E nA AU Ls k (Z :: W)) (e : (Ls.all fun L => Es.any (Nat.beq L)) = true) (t : Parts one E nA AU Es l) : Parts one E nA AU Es (Z :: l)

/-- **The upper part and the subtrees together.** -/
theorem CertP.join {c0 : ℝ} {C : Cq} {T : T8} {cn cd : ℕ} {Ex : List ℕ} (c : CertP C T cn cd Ex) (eC : C = mkCq n) (hc : c0 = (cn : ℝ) / cd) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2)
    (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) {Es l : List ℕ} (q : Parts (one T c.PT c.c.M.P) c.c.M.E c.c.M.nA c.c.M.AU Es l)
    (cov : (Ex.all fun Z => l.any (Nat.beq Z) || Es.any (Nat.beq Z)) = true) : MapQ n c.c.M.F c.c.M.EL ∧ Into h c0 c.c.M.F c.c.M.EL (rootQ c.c.M.EL.length) Es := by
  obtain ⟨m, eP, eA, eE, _⟩ := c.c.M.ok h eC
  obtain ⟨_, top⟩ := c.into h eC hc h1 h2 HT
  have h0 : 0 ≤ c0 := by rw [hc]; positivity
  have mem {Z : ℕ} {l : List ℕ} (e : l.any (Nat.beq Z) = true) : Z ∈ l := by
    obtain ⟨y, hy, e⟩ := List.any_eq_true.mp e
    rwa [Nat.eq_of_beq_eq_true e]
  have hP : PathsOK h c0 c.c.M.F c.c.M.EL c.PT := by
    have q := c.q
    rw [show C.n = n from congrArg Cq.n eC] at q
    exact pathsQ_sound h hc h1 h2 m q
  have key : ∀ (Ls : List ℕ) (k : ℕ) (W : List ℕ), Chn (one T c.PT c.c.M.P) c.c.M.E c.c.M.nA c.c.M.AU Ls k W → k = W.length ∧ ∀ Z ∈ W, Into h c0 c.c.M.F c.c.M.EL Z Ls := fun Ls k W q => by
    induction q with
    | nil e => exact ⟨e, fun Z hZ X s _ K => ⟨Z, hZ, s, K⟩⟩
    | cons _ r ih =>
      refine ⟨congrArg Nat.succ ih.1, fun Z hZ => ?_⟩
      rcases List.mem_cons.mp hZ with rfl | hZ
      · exact Into.trans h (into_of_run h h0 h1 HT m hP eP eA eE c.c.M.cA ih.1 r) ih.2
      · exact ih.2 Z hZ
  have low : ∀ Z ∈ l, Into h c0 c.c.M.F c.c.M.EL Z Es := by
    clear cov
    induction q with
    | nil => exact fun Z hZ => by simp at hZ
    | cons r e _ ih =>
      intro Z hZ
      rcases List.mem_cons.mp hZ with rfl | hZ
      · exact Into.trans h ((key _ _ _ r).2 _ (List.mem_cons_self ..)) fun L hL X s _ K => ⟨L, mem (List.all_eq_true.mp e L hL), s, K⟩
      · exact ih Z hZ
  refine ⟨m, Into.trans h top fun Z hZ => ?_⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp cov Z hZ) with a | a
  · exact low Z (mem a)
  · exact fun X s _ K => ⟨Z, mem a, s, K⟩

/-- The same for a triangulation without realization. -/
theorem CertP.join_out {c0 : ℝ} {C : Cq} {T : T8} {cn cd : ℕ} {Ex : List ℕ} (c : CertP C T cn cd Ex) (eC : C = mkCq n) (hc : c0 = (cn : ℝ) / cd) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2)
    (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) {l : List ℕ} (q : Parts (one T c.PT c.c.M.P) c.c.M.E c.c.M.nA c.c.M.AU [] l) (cov : (Ex.all fun Z => l.any (Nat.beq Z) || List.any [] (Nat.beq Z)) = true) :
    SOutL h c0 (full h (triQ N n c.c.M.F)) :=
  have k := c.join h eC hc h1 h2 HT q cov
  Into.out h (by rw [hc]; positivity) h1 k.1 k.2
end Lines.Pair
#print axioms Lines.Pair.CertP.join
#print axioms Lines.Pair.CertP.join_out
