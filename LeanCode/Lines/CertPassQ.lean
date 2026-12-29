import Lines.LocPass
import Lines.CertPassK
import Tammes.LocFastP
import Tammes.LocQuick

/-! # Contraction passes for lines with the quick checker: soundness

The proofs are those of `Lines/LocPass.lean`. -/

noncomputable section
namespace Lines.LocK
open Tammes Tammes.Loc Tammes.Loc.K Real
open scoped RealInnerProductSpace

/-- `soundRows` for the fast checker -/
theorem soundRowsF {N m : ℕ} {E : List (ℕ × ℕ)} {es : List (Tm × Tm)} {Con : ℕ → ℕ → Bool} {X Y : ℕ → V} {p : Ps.Pass} {st : List Iv} {k : List Iv → Bool}
    (idx : es.map (fun e => e.1.ix) = List.range E.length) (good : ∀ e ∈ es, Ps.EdOk N Con X Y st e)
    (rep : ∀ e ∈ es, del X Y (E.getD e.1.ix (0, 0)).1 (E.getD e.1.ix (0, 0)).2 = del X Y e.1.k.b e.1.k.c)
    (ξ : ℕ → Bool → ℕ → ℝ) (hξ : ∀ W ∈ p.rows, ∀ leg, ∀ j < p.n, (j : ℝ) ≤ ξ W leg j * p.n ∧ ξ W leg j * p.n ≤ (j + 1 : ℕ))
    (z : ∀ W ∈ p.rows, (es.map fun e => Ps.Pe Con X Y m ξ p.n e W).sum = 0)
    (r : Rt X Y E st) (h : p.runF N m es st k = true) : ∃ st', k st' = true ∧ Rt X Y E st' := by
  unfold Ps.Pass.runF at h
  simp only [Ps.nd_iff] at h
  obtain ⟨n0, n1, m0, m1, el, ne, h⟩ := h
  have ne : p.rows ≠ [] := fun e => by rw [e] at ne; cases ne
  have n0 := (Nat.blt_eq).mp n0
  have n1 := Nat.le_of_ble_eq_true n1
  have m0 := (Nat.blt_eq).mp m0
  have m1 := Nat.le_of_ble_eq_true m1
  have el := Nat.le_of_ble_eq_true el
  rw [Ps.fc_eq, Ps.fc_eq, Ps.fc_eq, Ps.fc_eq, Ps.fc_eq, Ps.fc_eq, Ps.fc_eq, Ps.colsC_eq] at h
  rw [show Nat.mul Ps.HB (Ps.ones p.rows) = Ps.HB * Ps.ones p.rows from rfl, show Nat.pow 2 (Nat.sub m 1) = 2 ^ (m - 1) from rfl,
    show Nat.mul 21267647932558653966460912964485513215 (Ps.ones p.rows) = 21267647932558653966460912964485513215 * Ps.ones p.rows from rfl,
    show Nat.mul (Nat.mul (2 ^ (m - 1)) 295147905162172956672) (Ps.ones p.rows) = 2 ^ (m - 1) * 295147905162172956672 * Ps.ones p.rows from rfl,
    show Nat.mul (Nat.add (Nat.mul (2 ^ (m - 1)) 295147905196532695040) 68719476735) (Ps.ones p.rows) = (2 ^ (m - 1) * 295147905196532695040 + 68719476735) * Ps.ones p.rows from rfl,
    show Nat.mul 2 (2 ^ (m - 1)) = 2 * 2 ^ (m - 1) from rfl, show Nat.mul (Nat.mul 2 p.n) 1267650600228229401496703205376 = 2 * p.n * 1267650600228229401496703205376 from rfl] at h
  rw [Ps.pk_zero p.rows] at h
  obtain ⟨R, f, g, h, len, s, rr⟩ := Ps.edgesF_sound ne m0 m1 n0 n1 (ξ := ξ) (fun W hw leg j hj => hξ W hw leg j hj) es good _ _ _ h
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

/-- **One pass with the quick checker.** -/
theorem stepQ_sound {n0 n1 m : ℕ} {es : List (Tm × Tm)} {M : List T3} {ch : List (ℕ × ℕ × List ℕ)} {cl : T3 → ℕ} {Con : ℕ → ℕ → Bool} {X Y : ℕ → V}
     (c : BaseW n1 (edgesT 0 es ++ (edgesT 0 es).map (mateE n0)) M ch cl) (p : Two Con X Y (edgesT 0 es ++ (edgesT 0 es).map (mateE n0)) M) (q : Mates n0 Con X Y (edgesT 0 es))
    (a : Anti n0 X Y) (pl : ∀ e ∈ es, tmOk n0 (reps es) e.1 = true ∧ tmOk n0 (reps es) e.2 = true) (idx : es.map (fun e => e.1.ix) = List.range (reps es).length)
    {s b : List Iv} {p' : Ps.Pass} (ok : stepQ n0 m es s b p' = true) (r : Rt X Y (reps es) s) : Rt X Y (reps es) b := by
    unfold stepQ at ok
    rw [Bool.and_eq_true, Ps.stC_eq] at ok
    obtain ⟨run, sy⟩ := ok
    have run := Ps.Pass.runQ_runF (k' := subs b) (fun _ h => h) run
    have pos : 0 < p'.n := by
      unfold Ps.Pass.runF at run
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
    obtain ⟨st', h1, h2⟩ := soundRowsF idx good rep ξ (fun W hW => (hξ W hW).1) z r run
    exact subs_sound h1 h2
end Lines.LocK
#print axioms Lines.LocK.stepQ_sound
