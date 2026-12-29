import Lines.Cert18PartsL

/-! # Many subtrees and many end boxes: the order is tested with a stack

In `CertP.joinT` and `CertP.joinL` every end box of a subtree is searched in the list of all subtrees and all final boxes. Here the subtrees and the final boxes stand in the order in which a walk through the tree (depth first)
meets them, so the test `walkS` compares each box once: subtrees + final boxes steps in all. -/

noncomputable section
namespace Lines.Pair
open Tammes Tammes.CertK Tammes.CertK.Row
open Tammes.CertK.Blk (Good)

/-- `S`: the boxes that wait; the first one is the next final box of `es` or the first box of the next subtree of `l`, whose end boxes then come in its place. First argument: number of steps. -/
def walkS (k : ℕ) : List (List ℕ × ℕ) → List ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List (List ℕ × ℕ) → List ℕ → List ℕ → Bool) (fun _ _ S => S.isEmpty) (fun _ ih l es S =>
    List.rec (motive := fun _ => Bool) true (fun z S' _ =>
      let next : Bool := List.rec (motive := fun _ => Bool) false (fun p l' _ => Bool.rec (motive := fun _ => Bool) false (ih l' es (p.1 ++ S')) (Nat.beq z p.2)) l
      List.rec (motive := fun _ => Bool) next (fun e es' _ => Bool.rec (motive := fun _ => Bool) next (ih l es' S') (Nat.beq z e)) es) S) k

theorem walkS_sound (P : ℕ → Prop) : ∀ (k : ℕ) (l : List (List ℕ × ℕ)) (es S : List ℕ), (∀ p ∈ l, (∀ L ∈ p.1, P L) → P p.2) → (∀ e ∈ es, P e) → walkS k l es S = true → ∀ z ∈ S, P z
  | 0, l, es, S, _, _, o, z, hz => by cases S with
    | nil => cases hz
    | cons a b => cases (o : false = true)
  | k + 1, l, es, [], _, _, _, z, hz => by cases hz
  | k + 1, l, es, a :: S, hl, he, o, z, hz => by
    have part : ∀ l : List (List ℕ × ℕ), (∀ p ∈ l, (∀ L ∈ p.1, P L) → P p.2) →
        List.rec (motive := fun _ => Bool) false (fun p l' _ => Bool.rec (motive := fun _ => Bool) false (walkS k l' es (p.1 ++ S)) (Nat.beq a p.2)) l = true → ∀ z ∈ a :: S, P z := by
      intro l hl o z hz
      cases l with
      | nil => cases (o : false = true)
      | cons p l =>
        cases e : Nat.beq a p.2 with
        | false => simp only [e] at o; cases o
        | true =>
          simp only [e] at o
          have q := walkS_sound P k l es (p.1 ++ S) (fun p hp => hl p (List.mem_cons_of_mem _ hp)) he o
          rcases List.mem_cons.mp hz with rfl | hz
          · rw [Nat.eq_of_beq_eq_true e]; exact hl p (List.mem_cons_self ..) fun L hL => q L (List.mem_append_left _ hL)
          · exact q z (List.mem_append_right _ hz)
    cases es with
    | nil => exact part l hl o z hz
    | cons b es =>
      cases e : Nat.beq a b with
      | false =>
        have o' : Bool.rec (motive := fun _ => Bool) _ (walkS k l es S) (Nat.beq a b) = true := o
        rw [e] at o'; exact part l hl o' z hz
      | true =>
        have o' : Bool.rec (motive := fun _ => Bool) _ (walkS k l es S) (Nat.beq a b) = true := o
        rw [e] at o'
        rcases List.mem_cons.mp hz with rfl | hz
        · rw [Nat.eq_of_beq_eq_true e]; exact he b (List.mem_cons_self ..)
        · exact walkS_sound P k l es S hl (fun e h => he e (List.mem_cons_of_mem _ h)) o' z hz

variable {n N : ℕ} [NeZero N] (h : N = n + n)
/-- **The upper part and the subtrees together**: as `CertP.joinT`; the subtrees and the final boxes `Es` in the order of the walk. -/
theorem CertP.joinS {c0 : ℝ} {C : Cq} {T : T8} {cn cd : ℕ} {Ex : List ℕ} (c : CertP C T cn cd Ex) (eC : C = mkCq n) (hc : c0 = (cn : ℝ) / cd) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2)
    (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) {Es : List ℕ} {l : List (List ℕ × ℕ)} (k : ℕ) (q : PartsL (one T c.PT c.c.M.P) c.c.M.E c.c.M.nA c.c.M.AU l)
    (o : walkS k l Es Ex = true) : MapQ n c.c.M.F c.c.M.EL ∧ Into h c0 c.c.M.F c.c.M.EL (rootQ c.c.M.EL.length) Es := by
  obtain ⟨m, eP, eA, eE, _⟩ := c.c.M.ok h eC
  obtain ⟨_, top⟩ := c.into h eC hc h1 h2 HT
  have h0 : 0 ≤ c0 := by rw [hc]; positivity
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
  have low : ∀ p ∈ l, Into h c0 c.c.M.F c.c.M.EL p.2 p.1 := by
    clear o
    induction q with
    | nil => exact fun p hp => by cases hp
    | cons r _ ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (key _ _ _ r).2 _ (List.mem_cons_self ..)
      · exact ih p hp
  exact ⟨m, Into.trans h top (walkS_sound (fun Z => Into h c0 c.c.M.F c.c.M.EL Z Es) k l Es Ex (fun p hp a => Into.trans h (low p hp) a) (fun e he X s _ K => ⟨e, he, s, K⟩) o)⟩

end Lines.Pair
#print axioms Lines.Pair.CertP.joinS
