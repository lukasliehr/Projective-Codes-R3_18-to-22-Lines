import Lines.LocRef
import Lines.LocPassK
import Tammes.LocPass

/-! # Contraction passes for lines: soundness

`wide_lines`: local uniqueness in a small neighbourhood of the reference and a chain of passes from a wide neighbourhood into the small one give local uniqueness in the wide neighbourhood.
In every pass the relation of a row holds for the `2 n` points; for weights that are equal at antipodal points, half of it is the relation of the edges of the state (`half_zero`). -/

noncomputable section
namespace Lines.LocK
open Tammes Tammes.Loc Tammes.Loc.K Real
open scoped RealInnerProductSpace

/-- one pass, when the relation holds for its rows (see `Ps.Pass.sound`) -/
theorem soundRows {N m : ℕ} {E : List (ℕ × ℕ)} {es : List (Tm × Tm)} {Con : ℕ → ℕ → Bool} {X Y : ℕ → V} {p : Ps.Pass} {st : List Iv} {k : List Iv → Bool}
    (idx : es.map (fun e => e.1.ix) = List.range E.length) (good : ∀ e ∈ es, Ps.EdOk N Con X Y st e)
    (rep : ∀ e ∈ es, del X Y (E.getD e.1.ix (0, 0)).1 (E.getD e.1.ix (0, 0)).2 = del X Y e.1.k.b e.1.k.c)
    (ξ : ℕ → Bool → ℕ → ℝ) (hξ : ∀ W ∈ p.rows, ∀ leg, ∀ j < p.n, (j : ℝ) ≤ ξ W leg j * p.n ∧ ξ W leg j * p.n ≤ (j + 1 : ℕ))
    (z : ∀ W ∈ p.rows, (es.map fun e => Ps.Pe Con X Y m ξ p.n e W).sum = 0)
    (r : Rt X Y E st) (h : p.run N m es st k = true) : ∃ st', k st' = true ∧ Rt X Y E st' := by
  unfold Ps.Pass.run at h
  simp only [Ps.nd_iff] at h
  obtain ⟨n0, n1, m0, m1, el, h⟩ := h
  have n0 := (Nat.blt_eq).mp n0
  have n1 := Nat.le_of_ble_eq_true n1
  have m0 := (Nat.blt_eq).mp m0
  have m1 := Nat.le_of_ble_eq_true m1
  have el := Nat.le_of_ble_eq_true el
  rw [Ps.fc_eq, Ps.fc_eq, Ps.fc_eq, Ps.fc_eq, Ps.colsC_eq] at h
  rw [show Nat.mul Ps.HB (Ps.ones p.rows) = Ps.HB * Ps.ones p.rows from rfl, show Nat.pow 2 (Nat.sub m 1) = 2 ^ (m - 1) from rfl, Ps.nmul, Ps.nmul] at h
  rw [Ps.pk_zero p.rows] at h
  obtain ⟨R, f, g, h, len, s, rr⟩ := Ps.edges_sound m0 m1 n0 n1 (ξ := ξ) (fun W hw leg j hj => hξ W hw leg j hj) es good _ _ _ h
  rw [Ps.fc_eq, Ps.nd_iff, Ps.stC_eq, Ps.nmul, Ps.nsub] at h
  obtain ⟨ups, h⟩ := h
  refine ⟨_, h, Ps.upd_sound p.ups r fun q hq hi => ?_⟩
  have le : es.length = E.length := by simpa using congrArg List.length idx
  have i0 : q.i < es.length := by omega
  have ix : es[q.i].1.ix = q.i := by
    have := congrArg (fun l => l[q.i]?) idx
    simpa [i0, hi] using this
  have mem := List.getElem_mem i0
  have now := (good _ mem).w1.x
  rw [ix] at now
  have bd : ∀ W ∈ p.rows, f W < Ps.HB ∧ g W < Ps.HB := fun W hW => by
    obtain ⟨a, b, -, -⟩ := s W hW
    have : es.length * 2787593149816327892691964784081045188247552 ≤ 256 * 2787593149816327892691964784081045188247552 := Nat.mul_le_mul_right _ el
    have hb : 256 * 2787593149816327892691964784081045188247552 < Ps.HB := by unfold Ps.HB; norm_num
    omega
  have told := Ps.upOk_sound len bd rr z i0 now ((all_iff.mp ups) q hq)
  have e := rep _ mem
  rw [ix] at e
  rw [e]
  exact told

/-- the weights at antipodal points are equal -/
theorem symR_sound {n m W : ℕ} (h : symR n m W = true) {v : ℕ} (hv : v < n + n) : Ps.wr m W (mate n v) = Ps.wr m W v := by
  have key : ∀ v < n, (W >>> (m * (v + n))) % 2 ^ m = (W >>> (m * v)) % 2 ^ m := fun v hv => by
    unfold symR at h
    rw [Nat.beq_eq] at h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    by_cases hi : i < m
    · have a : m * (v + n) + i = m * n + (m * v + i) := by ring
      have b : m * v + i < m * n := by
        have : m * (v + 1) ≤ m * n := Nat.mul_le_mul_left m hv
        rw [Nat.mul_succ] at this; omega
      rw [a, ← Nat.testBit_shiftRight, h, Nat.testBit_mod_two_pow, decide_eq_true b, Bool.true_and]
    · simp [hi]
  have g : Ps.wo m (mate n v) W = Ps.wo m v W := by
    unfold Ps.wo
    rw [mate_eq]
    split_ifs with q
    · exact key v q
    · have := key (v - n) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this; exact this.symm
  unfold Ps.wr; rw [g]

section
variable {n0 n1 : ℕ} {es : List Edge} {M : List T3} {ch : List (ℕ × ℕ × List ℕ)} {cl : T3 → ℕ} {Con : ℕ → ℕ → Bool} {X Y : ℕ → V}

/-- the relation of the edges of the state -/
theorem half_zero (c : BaseW n1 (es ++ es.map (mateE n0)) M ch cl) (p : Two Con X Y (es ++ es.map (mateE n0)) M) (q : Mates n0 Con X Y es) (w : ℕ → ℝ)
    (hw : ∀ v < n0 + n0, w (mate n0 v) = w v) {n : ℕ} (hn : 0 < n) :
    ∃ ξ : Bool → ℕ → ℝ, (∀ leg, ∀ j < n, (j : ℝ) ≤ ξ leg j * n ∧ ξ leg j * n ≤ (j + 1 : ℕ)) ∧
      (es.map fun e => (∑ j ∈ Finset.range n, (Fg w (pth Con X Y (Con e.c1.b e.c1.c) (ξ (Con e.c1.b e.c1.c) j)) (tri e.c1)
        + Fg w (pth Con X Y (Con e.c2.b e.c2.c) (ξ (Con e.c2.b e.c2.c) j)) (tri e.c2))) * del X Y e.c1.b e.c1.c).sum = 0 := by
  obtain ⟨ξ, h1, zero⟩ := (⟨hn, c.corners, c.cls, c.twin, c.perm, c.chains, c.short⟩ : BaseW n (es ++ es.map (mateE n0)) M ch cl).relation p w
  refine ⟨ξ, fun leg j hj => ⟨(h1 leg j hj).1, (h1 leg j hj).2.1⟩, ?_⟩
  let J (e : Edge) : ℝ := ∑ j ∈ Finset.range n, (Fg w (pth Con X Y (Con e.c1.b e.c1.c) (ξ (Con e.c1.b e.c1.c) j)) (tri e.c1)
        + Fg w (pth Con X Y (Con e.c2.b e.c2.c) (ξ (Con e.c2.b e.c2.c) j)) (tri e.c2))
  have key : ∀ e ∈ es, J (mateE n0 e) * del X Y (mateE n0 e).c1.b (mateE n0 e).c1.c = J e * del X Y e.c1.b e.c1.c := fun e he => q.term p.symm w hw ξ he
  rw [List.map_append, List.sum_append, List.map_map] at zero
  have : (es.map ((fun e => J e * del X Y e.c1.b e.c1.c) ∘ mateE n0)).sum = (es.map fun e => J e * del X Y e.c1.b e.c1.c).sum := by
    congr 1; exact List.map_congr_left key
  have z : (es.map fun e => J e * del X Y e.c1.b e.c1.c).sum + (es.map ((fun e => J e * del X Y e.c1.b e.c1.c) ∘ mateE n0)).sum = 0 := zero
  rw [this] at z
  show (es.map fun e => J e * del X Y e.c1.b e.c1.c).sum = 0
  linarith
end

section
variable {n0 n1 m : ℕ} {es : List (Tm × Tm)} {M : List T3} {ch : List (ℕ × ℕ × List ℕ)} {cl : T3 → ℕ} {Con : ℕ → ℕ → Bool} {X Y : ℕ → V}

theorem mem_edgesT : ∀ {es : List (Tm × Tm)} (k : ℕ) {e : Tm × Tm}, e ∈ es → ∃ e' ∈ edgesT k es, e'.c1 = e.1.k ∧ e'.c2 = e.2.k
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, k, e, h => by
    unfold edgesT
    rcases List.mem_cons.mp h with rfl | h
    · split <;> exact ⟨_, List.mem_cons_self, rfl, rfl⟩
    · split
      · obtain ⟨e', m, r⟩ := mem_edgesT k h; exact ⟨e', List.mem_cons_of_mem _ m, r⟩
      · obtain ⟨e', m, r⟩ := mem_edgesT (k + 1) h; exact ⟨e', List.mem_cons_of_mem _ m, r⟩

theorem map_edgesT (G : Cor → Cor → ℝ) : ∀ (es : List (Tm × Tm)) (k : ℕ), (edgesT k es).map (fun e => G e.c1 e.c2) = es.map fun e => G e.1.k e.2.k
  | [], _ => rfl
  | a :: l, k => by
    unfold edgesT
    split
    · rw [List.map_cons, List.map_cons, map_edgesT G l k]
    · rw [List.map_cons, List.map_cons, map_edgesT G l (k + 1)]

/-- `X`, `Y` are antipodal -/
structure Anti (n0 : ℕ) (X Y : ℕ → V) : Prop where
  x : ∀ i < n0 + n0, X (mate n0 i) = -X i
  y : ∀ i < n0 + n0, Y (mate n0 i) = -Y i

theorem Anti.del (a : Anti n0 X Y) {i j : ℕ} (hi : i < n0 + n0) (hj : j < n0 + n0) : Loc.K.del X Y (mate n0 i) (mate n0 j) = Loc.K.del X Y i j := by
  unfold Loc.K.del ip; rw [a.x i hi, a.x j hj, a.y i hi, a.y j hj, inner_neg_neg, inner_neg_neg]

theorem placeOk.del {R : List (ℕ × ℕ)} (a : Anti n0 X Y) {i j x : ℕ} (hi : i < n0 + n0) (hj : j < n0 + n0) (h : placeOk n0 R i j x = true) :
    x < R.length ∧ Loc.K.del X Y (R.getD x (0, 0)).1 (R.getD x (0, 0)).2 = Loc.K.del X Y i j := by
  simp only [placeOk, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  refine ⟨h.1, ?_⟩
  rcases h.2 with q | q
  · exact del_has q
  · exact (del_has q).trans (a.del hi hj)

/-- **The chain of passes.** -/
theorem Path.sound (c : BaseW n1 (edgesT 0 es ++ (edgesT 0 es).map (mateE n0)) M ch cl) (p : Two Con X Y (edgesT 0 es ++ (edgesT 0 es).map (mateE n0)) M) (q : Mates n0 Con X Y (edgesT 0 es))
    (a : Anti n0 X Y) (pl : ∀ e ∈ es, tmOk n0 (reps es) e.1 = true ∧ tmOk n0 (reps es) e.2 = true) (idx : es.map (fun e => e.1.ix) = List.range (reps es).length)
    {s t : List Iv} (h : Path n0 m es s t) (r : Rt X Y (reps es) s) : Rt X Y (reps es) t := by
  induction h with
  | refl => exact r
  | @step s b t p' ok _ ih =>
    refine ih ?_
    unfold stepOk at ok
    rw [Bool.and_eq_true] at ok
    obtain ⟨run, sy⟩ := ok
    have pos : 0 < p'.n := by
      unfold Ps.Pass.run at run
      simp only [Ps.nd_iff] at run
      exact (Nat.blt_eq).mp run.1
    have now {t : Tm} (lt : t.k.a < n0 + n0 ∧ t.k.b < n0 + n0 ∧ t.k.c < n0 + n0) (h : tmOk n0 (reps es) t = true) : Now X Y t s := by
      simp only [tmOk, Bool.and_eq_true] at h
      have h1 := placeOk.del a lt.2.1 lt.2.2 h.1.1
      have h2 := placeOk.del a lt.1 lt.2.1 h.1.2
      have h3 := placeOk.del a lt.1 lt.2.2 h.2
      exact ⟨h1.2 ▸ r.get _ h1.1, h2.2 ▸ r.get _ h2.1, h3.2 ▸ r.get _ h3.1⟩
    have good : ∀ e ∈ es, Ps.EdOk (n0 + n0) Con X Y s e := fun e he => by
      obtain ⟨e', me, e1, e2⟩ := mem_edgesT 0 he
      have v := p.val _ (List.mem_append_left _ me)
      obtain ⟨q1, q2⟩ := q _ me
      rw [e1] at v q1
      rw [e2] at v q2
      have l1 : e.1.k.a < n0 + n0 ∧ e.1.k.b < n0 + n0 ∧ e.1.k.c < n0 + n0 := ⟨q1.a, q1.b, q1.c⟩
      have l2 : e.2.k.a < n0 + n0 ∧ e.2.k.b < n0 + n0 ∧ e.2.k.c < n0 + n0 := ⟨q2.a, q2.b, q2.c⟩
      exact ⟨v.1, v.2, now l1 (pl e he).1, now l2 (pl e he).2, l1, l2⟩
    have rep : ∀ e ∈ es, del X Y ((reps es).getD e.1.ix (0, 0)).1 ((reps es).getD e.1.ix (0, 0)).2 = del X Y e.1.k.b e.1.k.c := fun e he => by
      have h := (pl e he).1
      simp only [tmOk, Bool.and_eq_true] at h
      exact (placeOk.del a (good e he).n1.2.1 (good e he).n1.2.2 h.1.1).2
    have rel : ∀ W : ℕ, ∃ ξ : Bool → ℕ → ℝ, W ∈ p'.rows → (∀ leg, ∀ j < p'.n, (j : ℝ) ≤ ξ leg j * p'.n ∧ ξ leg j * p'.n ≤ (j + 1 : ℕ)) ∧
        ((edgesT 0 es).map fun e => (∑ j ∈ Finset.range p'.n, (Fg (Ps.wr m W) (pth Con X Y (Con e.c1.b e.c1.c) (ξ (Con e.c1.b e.c1.c) j)) (tri e.c1)
          + Fg (Ps.wr m W) (pth Con X Y (Con e.c2.b e.c2.c) (ξ (Con e.c2.b e.c2.c) j)) (tri e.c2))) * del X Y e.c1.b e.c1.c).sum = 0 := fun W => by
      by_cases hW : W ∈ p'.rows
      · obtain ⟨ξ, h⟩ := half_zero c p q (Ps.wr m W) (fun v hv => symR_sound (all_iff.mp sy W hW) hv) pos
        exact ⟨ξ, fun _ => h⟩
      · exact ⟨fun _ _ => 0, fun h => absurd h hW⟩
    choose ξ hξ using rel
    have z : ∀ W ∈ p'.rows, (es.map fun e => Ps.Pe Con X Y m ξ p'.n e W).sum = 0 := fun W hW => by
      let G (k k' : Cor) : ℝ := (∑ j ∈ Finset.range p'.n, (Fg (Ps.wr m W) (pth Con X Y (Con k.b k.c) (ξ W (Con k.b k.c) j)) (tri k)
          + Fg (Ps.wr m W) (pth Con X Y (Con k'.b k'.c) (ξ W (Con k'.b k'.c) j)) (tri k'))) * del X Y k.b k.c
      have zero : (es.map fun e => G e.1.k e.2.k).sum = 0 := by rw [← map_edgesT G es 0]; exact (hξ W hW).2
      have e : (es.map fun e => Ps.Pe Con X Y m ξ p'.n e W) = es.map fun e => u ^ 3 * G e.1.k e.2.k := by
        refine List.map_congr_left fun e _ => ?_
        unfold Ps.Pe Ps.Je Ps.Ft
        simp only [G, Finset.sum_add_distrib]
        ring
      rw [e, List.sum_map_mul_left, zero, mul_zero]
    obtain ⟨st', h1, h2⟩ := soundRows idx good rep ξ (fun W hW => (hξ W hW).1) z r run
    exact subs_sound h1 h2
end

/-- the start state contains the neighbourhood: inner products larger by at most `p / q`, for the edges `D.Dg` by any amount, and smaller by at most `p / q`;
all inner products are at most `ch / cd` -/
def startOk (D : Inst) (ch cd : Int) : List (Nat × Nat) → List Iv → Bool
  | [], [] => true
  | e :: l, d :: k => has e.1 e.2 D.E && !(Nat.beq e.1 e.2) && shiftOk D.p D.q false ⟨d.lo, -d.lo⟩
      && ((!(has e.1 e.2 D.Dg) && shiftOk D.p D.q false d) || startCap ch cd (gr D.T e.1 e.2) d) && startOk D ch cd l k
  | _, _ => false
/-- the bound `ch / cd` of all inner products gives the changes `pd / q` for the edges `D.Dg` -/
def capsOk (D : Inst) (ch cd : Int) : Bool := Nat.ble D.p D.pd && all (fun e => !(Nat.beq e.1 e.2) && le ((ch * (e12 * e12) - gr D.T e.1 e.2 * cd) * D.q) (D.pd * (cd * (e12 * e12)))) D.Dg

/-- `Y` lies in the neighbourhood of the reference: the inner products are smaller by at most `del`, for the edges `U` also larger by at most `del` -/
def NearU {N : ℕ} (E U : List (Fin N × Fin N)) (M : List (Triple N)) (p : Fin N → Fin N → ℝ) (del : ℝ) (Y : Fin N → V) : Prop :=
  (∀ e ∈ E, -del ≤ ⟪Y e.1, Y e.2⟫ - p e.1 e.2) ∧ (∀ e ∈ U, ⟪Y e.1, Y e.2⟫ - p e.1 e.2 ≤ del) ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ f ∈ M, 0 < s * det3 (Y f.1) (Y f.2.1) (Y f.2.2)

/-- the edges outside `D.Dg` belong to `U` -/
def upOk {N : ℕ} (D : Inst) (E U : List (Fin N × Fin N)) : Bool := E.all fun e => has e.1 e.2 D.Dg || U.elem e

/-- the products of the edges, from the neighbourhood and the bound of all products -/
theorem kn_of_near {D : Inst} (q0 : 0 < D.q) {Y : Fin D.N → V} {c : ℝ} (hY : Sep c Y) {hc hd : ℤ} (d0 : 0 < hd) (cu : c ≤ (hc : ℝ) / hd) (cap : capsOk D hc hd = true)
    {E U : List (Fin D.N × Fin D.N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E) (hU : upOk D E U = true)
    (lo : ∀ e ∈ E, -((D.p : ℝ) / D.q) ≤ ⟪Y e.1, Y e.2⟫ - (gr D.T e.1 e.2 : ℝ) / 10 ^ 24) (up : ∀ e ∈ U, ⟪Y e.1, Y e.2⟫ - (gr D.T e.1 e.2 : ℝ) / 10 ^ 24 ≤ (D.p : ℝ) / D.q) :
    D.Kn Y D.E ∧ ∀ i j, has i j D.E = true → ∃ a b : Fin D.N, (a : ℕ) = i ∧ (b : ℕ) = j ∧ -((D.p : ℝ) / D.q) ≤ ⟪Y a, Y b⟫ - (gr D.T i j : ℝ) / 10 ^ 24 ∧
      (has i j D.Dg = false → ⟪Y a, Y b⟫ - (gr D.T i j : ℝ) / 10 ^ 24 ≤ (D.p : ℝ) / D.q) := by
  simp only [capsOk, Bool.and_eq_true, all_iff, Nat.ble_eq, Bool.not_eq_true', le_iff] at cap
  obtain ⟨pp, cap⟩ := cap
  have q1 : (0:ℝ) < D.q := by exact_mod_cast q0
  have d1 : (0:ℝ) < hd := by exact_mod_cast d0
  have pq : (D.p : ℝ) / D.q ≤ (D.pd : ℝ) / D.q := div_le_div_of_nonneg_right (by exact_mod_cast pp) q1.le
  have p0 : (0:ℝ) ≤ (D.p : ℝ) / D.q := by positivity
  have main : ∀ e ∈ E, (has e.1 e.2 D.Dg = false → ⟪Y e.1, Y e.2⟫ - (gr D.T e.1 e.2 : ℝ) / 10 ^ 24 ≤ (D.p : ℝ) / D.q) := fun e he h => by
    have := List.all_eq_true.mp hU e he
    rw [h, Bool.false_or, List.elem_eq_mem, decide_eq_true_eq] at this
    exact up e this
  constructor
  · rw [← hE]
    refine Inst.Kn.of_list fun e he => ?_
    unfold Inst.size
    have l := lo e he
    cases h : has e.1 e.2 D.Dg with
    | false => exact abs_le.mpr ⟨l, main e he h⟩
    | true =>
      have h' := h
      rw [has_iff] at h'
      have key : ∀ a b : Fin D.N, ((a : ℕ), (b : ℕ)) ∈ D.Dg → ⟪Y a, Y b⟫ - (gr D.T a b : ℝ) / 10 ^ 24 ≤ (D.pd : ℝ) / D.q := fun a b m => by
        obtain ⟨n1, k⟩ := cap _ m
        have ne : a ≠ b := by rintro rfl; simp at n1
        have k' : ((hc : ℝ) * (1000000000000 * 1000000000000) - gr D.T a b * hd) * D.q ≤ D.pd * (hd * (1000000000000 * 1000000000000)) := by
          unfold e12 at k; exact_mod_cast k
        have s := (hY.2 _ _ ne).trans cu
        have e2 : (hc : ℝ) / hd - (gr D.T a b : ℝ) / 10 ^ 24 ≤ (D.pd : ℝ) / D.q := by
          rw [div_sub_div _ _ d1.ne' (by positivity), div_le_div_iff₀ (by positivity) q1]
          linarith
        linarith
      refine abs_le.mpr ⟨by show -((D.pd : ℝ) / D.q) ≤ _; linarith, ?_⟩
      rcases h' with m | m
      · exact key _ _ m
      · have := key _ _ m
        rw [real_inner_comm, gr_comm] at this; exact this
  · intro i j h
    rw [← hE, has_iff] at h
    rcases h with m | m <;> obtain ⟨e, he, hh⟩ := List.mem_map.mp m <;> rw [Prod.ext_iff] at hh <;> obtain ⟨rfl, rfl⟩ := hh
    · exact ⟨_, _, rfl, rfl, lo e he, main e he⟩
    · refine ⟨_, _, rfl, rfl, ?_, fun h' => ?_⟩
      · have := lo e he
        rw [real_inner_comm, gr_comm] at this; exact this
      · have := main e he (by rw [has_comm]; exact h')
        rw [real_inner_comm, gr_comm] at this; exact this

/-- the start state is right -/
theorem start_sound {D : Inst} (q0 : 0 < D.q) {X Y : Fin D.N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT D.T X) {c : ℝ} (hY : Sep c Y)
    (K : ∀ i j, has i j D.E = true → ∃ a b : Fin D.N, (a : ℕ) = i ∧ (b : ℕ) = j ∧ -((D.p : ℝ) / D.q) ≤ ⟪Y a, Y b⟫ - (gr D.T i j : ℝ) / 10 ^ 24 ∧
      (has i j D.Dg = false → ⟪Y a, Y b⟫ - (gr D.T i j : ℝ) / 10 ^ 24 ≤ (D.p : ℝ) / D.q))
    {hc hd : ℤ} (d0 : 0 < hd) (cu : c ≤ (hc : ℝ) / hd) : ∀ {R : List (ℕ × ℕ)} {s : List Iv}, startOk D hc hd R s = true → Rt (ex X) (ex Y) R s
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [startOk] at h
  | _ :: _, [], h => by simp [startOk] at h
  | e :: l, d :: k, h => by
    simp only [startOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    refine .cons ?_ (start_sound q0 hX hT hY K d0 cu h5)
    obtain ⟨a, b, ha, hb, w1, w2⟩ := K _ _ h1
    have ne : a ≠ b := by
      rintro rfl
      rw [← ha, ← hb] at h2
      simp at h2
    rw [← ha, ← hb] at w1 w2 h4 ⊢
    have g := gr_sound hT hX a b
    have g' := abs_le.mp g
    have p0 : (0:ℝ) ≤ (D.p : ℝ) / D.q := by positivity
    unfold Loc.K.del ip
    rw [ex_val, ex_val, ex_val, ex_val]
    constructor
    · have m := (shift_sound q0 h3 (r := min (⟪Y a, Y b⟫ - ⟪X a, X b⟫) 0) (abs_le.mpr ⟨le_min (by linarith [g'.1, g'.2]) (by linarith), (min_le_right _ _).trans (by linarith)⟩) (by simp)).1
      exact m.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) u_pos.le)
    · rcases h4 with ⟨h4, h6⟩ | h4
      · have m := (shift_sound q0 h6 (r := max (⟪Y a, Y b⟫ - ⟪X a, X b⟫) 0) (abs_le.mpr ⟨le_trans (by linarith) (le_max_right _ _), max_le (by linarith [w2 h4, g'.1, g'.2]) (by linarith)⟩) (by simp)).2
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) u_pos.le).trans m
      · exact startCap_sound d0 h4 ((hY.2 _ _ ne).trans cu) g

/-- **Local uniqueness in a wide neighbourhood.** -/
theorem wide_lines {n N : ℕ} (h : N = n + n) {m : ℕ} (es : List (Tm × Tm)) (D : Inst) (hes : D.corners = edgesT 0 es) {A : List N3} (h2 : ok2 n D A = true) (h3 : ok3 n D A = true)
    (pl : placesOk n es D.E = true) {hc hd : ℤ} (d0 : 0 < hd) (cap : capsOk D hc hd = true) {s t : List Iv} (st : startOk D hc hd (reps es) s = true) (path : Path n m es s t)
    {p' q' : ℕ} (q0' : 0 < q') (fin : finB p' q' t = true)
    {E U : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E) (hU : upOk D E U = true)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {p : Fin N → Fin N → ℝ} (hp : ∀ i j, p i j = (gr D.T i j : ℝ) / 10 ^ 24) {del del' : ℝ} (hdel : del = (D.p : ℝ) / D.q) (hdel' : del' = (p' : ℝ) / q')
    {c : ℝ} (hc1 : -1 ≤ c) (cu : c ≤ (hc : ℝ) / hd) {X : Fin n → V} (hX : OnSphere X) (hT : NearT D.T (lift h X))
    (hC : ∀ i j : Fin N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪lift h X i, lift h X j⟫ = c ∧ i ≠ j) (old : SUniqueL h c X E M p del') :
    ∀ Z : Fin n → V, SepL c Z → NearU E U M p del (lift h Z) → CongruentL Z X := by
  have ok2' := h2
  simp only [ok2, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at ok2'
  have eN : D.N = N := ok2'.1.1.1.1.1.trans h.symm
  have q0 : 0 < D.q := ok2'.1.2
  clear ok2'
  subst eN
  intro Z hZ near
  by_cases small : Near E M p del' (lift h Z)
  · exact old Z hZ small
  obtain ⟨n1, n1', σ, hs, n2⟩ := near
  have anti (W : Fin n → V) (i j : Fin D.N) (e : (j : ℕ) = mate n i) : lift h W j = -lift h W i := by
    have : j = tau h i := Fin.ext (by rw [e, mate_eq, tau_val])
    rw [this]; exact (lift_anti h W).neg i
  have sZ := hZ.lift h hc1
  obtain ⟨K, K'⟩ := kn_of_near q0 sZ d0 cu cap hE hU (fun e he => by rw [← hp, ← hdel]; exact n1 e he) (fun e he => by rw [← hp, ← hdel]; exact n1' e he)
  obtain ⟨R, hR⟩ := map_core D h2 h3 (D := full n D) rfl hM (lift_sphere h hX) hT sZ.1 (fun i j m => by obtain ⟨e, ne⟩ := hC i j m; rw [e]; exact sZ.2 _ _ ne) K hs n2 (anti X) (anti Z)
    fun c' pr mt own sW => absurd (by
      have ma {W : Fin n → V} (i : ℕ) (hi : i < n + n) : ex (lift h W) (mate n i) = -ex (lift h W) i := by
        have hj : mate n i < n + n := by rw [mate_eq]; split_ifs <;> omega
        have := anti W ⟨i, by omega⟩ ⟨mate n i, by omega⟩ rfl
        rw [← ex_val (lift h W) ⟨i, by omega⟩, ← ex_val (lift h W) ⟨mate n i, by omega⟩] at this; exact this
      have a : Anti n (ex (lift h X)) (ex (lift h Z)) := ⟨ma, ma⟩
      rw [hes] at c' pr mt
      simp only [placesOk, Bool.and_eq_true, all_iff, decide_eq_true_eq, List.any_eq_true, List.mem_range] at pl
      obtain ⟨⟨pl, idx⟩, cov⟩ := pl
      have r : Rt (ex (N := D.N) (lift h X)) (ex (N := D.N) (lift h Z)) (reps es) t := Path.sound c' pr.two mt a pl idx path (start_sound q0 (lift_sphere h hX) hT sZ K' d0 cu st)
      refine ⟨fun e he => ?_, σ, hs, n2⟩
      have mem : ((e.1 : ℕ), (e.2 : ℕ)) ∈ D.E := by rw [← hE]; exact List.mem_map.mpr ⟨e, he, rfl⟩
      obtain ⟨x, hx, px⟩ := cov _ mem
      have dx := placeOk.del a (by have := e.1.2; omega) (by have := e.2.2; omega) px
      have w := r.get x hx
      have hx' : x < t.length := by rw [← List.Forall₂.length_eq r]; exact hx
      have b := finB_sound fin (d := t.getD x ⟨0, 0⟩) (by rw [List.getD_eq_getElem _ _ hx']; exact List.getElem_mem hx')
      rw [dx.2] at w
      unfold In Loc.K.del ip at w
      rw [ex_val, ex_val, ex_val, ex_val] at w
      rw [hp, hdel']
      exact fin_arith (by exact_mod_cast q0') b.1 b.2 w.1 w.2 (gr_sound hT (lift_sphere h hX) e.1 e.2)) small
  refine ⟨R, Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun i => ?_⟩
  have := hR ⟨i, by have := i.2; show (i : ℕ) < D.N; omega⟩
  simp only [lift, i.2, dif_pos] at this
  simpa using this

/-- **Local uniqueness of the reference in a wide neighbourhood from the checks.** -/
theorem _root_.Lines.RefL.wide {n N : ℕ} {h : N = n + n} {D : Inst} {A : List N3} {lo hi : ℕ} {c : ℝ} {X : Fin n → V} (r : RefL h D.T D.C lo hi c X) {m : ℕ} {es : List (Tm × Tm)}
    (hes : D.corners = edgesT 0 es) (h2 : ok2 n D A = true) (h3 : ok3 n D A = true) (hd : difOk D.C = true) (pl : placesOk n es D.E = true) (cap : capsOk D hi (10 ^ 15) = true)
    {s t : List Iv} (st : startOk D hi (10 ^ 15) (reps es) s = true) (path : Path n m es s t) {p' q' : ℕ} (q0 : 0 < q') (fin : finB p' q' t = true)
    {E U : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E) (hU : upOk D E U = true)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {del' : ℝ} (old : SUniqueL h c X E M (prodT D.T) del') (hdel' : del' = (p' : ℝ) / q') {del : ℝ} (hdel : del = (D.p : ℝ) / D.q) :
    ∀ Z : Fin n → V, SepL c Z → NearU E U M (prodT D.T) del (lift h Z) → CongruentL Z X :=
  wide_lines h es D hes h2 h3 pl (by norm_num) cap st path q0 fin hE hU hM (fun _ _ => rfl) hdel hdel'
    (by have := r.lo; have : (0:ℝ) ≤ (lo : ℝ) / 10 ^ 15 := by positivity
        linarith) (by have := r.hi; norm_num at this ⊢; exact this) r.sph r.near
    (fun i j m => ⟨r.con i j m, fun e => by
      have := List.all_eq_true.mp hd _ m
      simp [e] at this⟩) old

/-- the neighbourhood with both bounds on all edges -/
theorem uniform_of_wide {n N : ℕ} {h : N = n + n} {c : ℝ} {X : Fin n → V} {E U : List (Fin N × Fin N)} {M : List (Triple N)} {p : Fin N → Fin N → ℝ} {del : ℝ}
    (H : ∀ Z : Fin n → V, SepL c Z → NearU E U M p del (lift h Z) → CongruentL Z X) (hU : ∀ e ∈ U, e ∈ E) : SUniqueL h c X E M p del :=
  fun Z hZ q => H Z hZ ⟨fun e he => (abs_le.mp (q.1 e he)).1, fun e he => (abs_le.mp (q.1 e (hU e he))).2, q.2⟩

end Lines.LocK
#print axioms Lines.RefL.wide
#print axioms Lines.LocK.uniform_of_wide
