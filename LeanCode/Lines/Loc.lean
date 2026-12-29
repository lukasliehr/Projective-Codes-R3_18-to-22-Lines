import Lines.MainDef
import Lines.LocK
import Tammes.LocSeven
import Tammes.LocUnique
import Tammes.RefCase

/-! # Local uniqueness for lines, part 2: the theorem

The relations of `Tammes/LocSum.lean` hold for the `2 n` points `X, -X`; the terms of antipodal edges are equal (`Mates.term`), so half of the edges carry the whole relation.
`unique_lines`: when the three checks are true, `n` lines with coherence at most `c` in the neighbourhood of the reference are congruent to the reference. -/

noncomputable section
namespace Lines.LocK
open Tammes Tammes.Loc Tammes.Loc.K Real
open scoped RealInnerProductSpace

theorem mate_eq (n v : ℕ) : mate n v = if v < n then v + n else v - n := by
  unfold mate
  split
  · next h => rw [Nat.blt_eq] at h; rw [if_pos h]
  · next h => rw [← Bool.not_eq_true, Nat.blt_eq] at h; rw [if_neg h]

/-- the weights of a row are equal at antipodal labels -/
theorem sym_wt {n m W : ℕ} (h : symOk n m W = true) (v : ℕ) (hv : v < n + n) : (wt m W (mate n v) : ℝ) = wt m W v := by
  unfold symOk at h
  rw [all_iff] at h
  rw [mate_eq]
  split_ifs with q
  · have := h v (List.mem_range.mpr q)
    rw [beq_iff_eq] at this; rw [this]
  · have := h (v - n) (List.mem_range.mpr (by omega))
    rw [beq_iff_eq, Nat.sub_add_cancel (by omega)] at this; rw [this]

/-- what is needed about a corner and its antipodal image -/
structure MateC (n0 : ℕ) (Con : ℕ → ℕ → Bool) (X Y : ℕ → V) (k : Cor) : Prop where
  a : k.a < n0 + n0
  b : k.b < n0 + n0
  c : k.c < n0 + n0
  kx : Con (mate n0 k.c) (mate n0 k.b) = Con k.b k.c
  ky : Con (mate n0 k.a) (mate n0 k.b) = Con k.a k.b
  kz : Con (mate n0 k.a) (mate n0 k.c) = Con k.a k.c
  negX : ∀ i < n0 + n0, X (mate n0 i) = -X i
  negY : ∀ i < n0 + n0, Y (mate n0 i) = -Y i

def Mates (n0 : ℕ) (Con : ℕ → ℕ → Bool) (X Y : ℕ → V) (es : List Edge) : Prop := ∀ e ∈ es, MateC n0 Con X Y e.c1 ∧ MateC n0 Con X Y e.c2

theorem F_swap (wa wb wc x y z : ℝ) : F wa wc wb x z y = F wa wb wc x y z := by
  have d : S x z y = S x y z := by unfold S Loc.D; congr 2; ring
  have a : P x z y = Q x y z := by unfold P Q; rw [d]
  have b : Q x z y = P x y z := by unfold P Q; rw [d]
  unfold F; rw [a, b, d]; ring

section
variable {n0 : ℕ} {Con : ℕ → ℕ → Bool} {X Y : ℕ → V} {k : Cor}

theorem MateC.ipX (q : MateC n0 Con X Y k) {i j : ℕ} (hi : i < n0 + n0) (hj : j < n0 + n0) : ip X (mate n0 i) (mate n0 j) = ip X i j := by
  unfold ip; rw [q.negX i hi, q.negX j hj, inner_neg_neg]
theorem MateC.ipY (q : MateC n0 Con X Y k) {i j : ℕ} (hi : i < n0 + n0) (hj : j < n0 + n0) : ip Y (mate n0 i) (mate n0 j) = ip Y i j := by
  unfold ip; rw [q.negY i hi, q.negY j hj, inner_neg_neg]
theorem MateC.del (q : MateC n0 Con X Y k) {i j : ℕ} (hi : i < n0 + n0) (hj : j < n0 + n0) : Loc.K.del X Y (mate n0 i) (mate n0 j) = Loc.K.del X Y i j := by
  unfold Loc.K.del; rw [q.ipX hi hj, q.ipY hi hj]
theorem MateC.pth (q : MateC n0 Con X Y k) {i j : ℕ} (hi : i < n0 + n0) (hj : j < n0 + n0) (hc : Con (mate n0 i) (mate n0 j) = Con i j) (leg : Bool) (s : ℝ) :
    Loc.K.pth Con X Y leg s (mate n0 i) (mate n0 j) = Loc.K.pth Con X Y leg s i j := by
  unfold Loc.K.pth; rw [q.ipX hi hj, q.del hi hj, hc]

/-- the contributions of antipodal corners are equal -/
theorem MateC.fg (q : MateC n0 Con X Y k) (symm : ∀ i j, Con i j = Con j i) (w : ℕ → ℝ) (hw : ∀ v < n0 + n0, w (mate n0 v) = w v) (leg : Bool) (s : ℝ) :
    Fg w (Loc.K.pth Con X Y leg s) (tri (mateC n0 k)) = Fg w (Loc.K.pth Con X Y leg s) (tri k) := by
  have ps (i j : ℕ) : Loc.K.pth Con X Y leg s i j = Loc.K.pth Con X Y leg s j i := by unfold Loc.K.pth; rw [ip_comm X, del_comm X Y, symm i j]
  show F (w (mate n0 k.a)) (w (mate n0 k.c)) (w (mate n0 k.b)) (Loc.K.pth Con X Y leg s (mate n0 k.c) (mate n0 k.b)) (Loc.K.pth Con X Y leg s (mate n0 k.a) (mate n0 k.c))
    (Loc.K.pth Con X Y leg s (mate n0 k.a) (mate n0 k.b)) = F (w k.a) (w k.b) (w k.c) (Loc.K.pth Con X Y leg s k.b k.c) (Loc.K.pth Con X Y leg s k.a k.b) (Loc.K.pth Con X Y leg s k.a k.c)
  rw [q.pth q.c q.b (q.kx.trans (symm _ _)), q.pth q.a q.c q.kz, q.pth q.a q.b q.ky, hw _ q.a, hw _ q.b, hw _ q.c, ps k.c k.b]
  exact F_swap _ _ _ _ _ _

theorem Mates.term {es : List Edge} (q : Mates n0 Con X Y es) (symm : ∀ i j, Con i j = Con j i) {n : ℕ} (w : ℕ → ℝ) (hw : ∀ v < n0 + n0, w (mate n0 v) = w v)
    (ξ : Bool → ℕ → ℝ) {e : Edge} (he : e ∈ es) :
    (∑ j ∈ Finset.range n, (Fg w (Loc.K.pth Con X Y (Con (mateE n0 e).c1.b (mateE n0 e).c1.c) (ξ (Con (mateE n0 e).c1.b (mateE n0 e).c1.c) j)) (tri (mateE n0 e).c1)
        + Fg w (Loc.K.pth Con X Y (Con (mateE n0 e).c2.b (mateE n0 e).c2.c) (ξ (Con (mateE n0 e).c2.b (mateE n0 e).c2.c) j)) (tri (mateE n0 e).c2))) * Loc.K.del X Y (mateE n0 e).c1.b (mateE n0 e).c1.c
      = (∑ j ∈ Finset.range n, (Fg w (Loc.K.pth Con X Y (Con e.c1.b e.c1.c) (ξ (Con e.c1.b e.c1.c) j)) (tri e.c1)
        + Fg w (Loc.K.pth Con X Y (Con e.c2.b e.c2.c) (ξ (Con e.c2.b e.c2.c) j)) (tri e.c2))) * Loc.K.del X Y e.c1.b e.c1.c := by
  obtain ⟨q1, q2⟩ := q e he
  have c1 : Con (mateE n0 e).c1.b (mateE n0 e).c1.c = Con e.c1.b e.c1.c := q1.kx
  have c2 : Con (mateE n0 e).c2.b (mateE n0 e).c2.c = Con e.c2.b e.c2.c := q2.kx
  have d : Loc.K.del X Y (mateE n0 e).c1.b (mateE n0 e).c1.c = Loc.K.del X Y e.c1.b e.c1.c := (q1.del q1.c q1.b).trans (del_comm X Y _ _)
  rw [c1, c2, d]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (mateE n0 e).c1 = mateC n0 e.c1 from rfl, show (mateE n0 e).c2 = mateC n0 e.c2 from rfl, q1.fg symm w hw, q2.fg symm w hw]
end

section main
variable {n0 m n : ℕ} {Ws : List ℕ} {es : List Edge} {M : List T3} {ch : List (ℕ × ℕ × List ℕ)} {cl : T3 → ℕ} {Con : ℕ → ℕ → Bool} {X Y : ℕ → V}

/-- the linear relation of a row with the intervals of the cells -/
theorem relation_half (c : BaseW n (es ++ es.map (mateE n0)) M ch cl) (edges : ∀ e ∈ es, cellsOk e n n = true) (p : Two Con X Y (es ++ es.map (mateE n0)) M)
    (q : Mates n0 Con X Y es) (W : ℕ) (hW : symOk n0 m W = true) :
    ∃ J : Edge → ℝ, (∀ e ∈ es, (sumLo m W (cells e n n) : ℝ) ≤ J e * u ^ 2 ∧ J e * u ^ 2 ≤ (sumHi m W (cells e n n) : ℝ)) ∧
      (es.map fun e => J e * del X Y e.c1.b e.c1.c).sum = 0 := by
  let w : ℕ → ℝ := fun i => (wt m W i : ℝ)
  obtain ⟨ξ, h1, zero⟩ := c.relation p w
  let J (e : Edge) : ℝ := ∑ j ∈ Finset.range n, (Fg w (pth Con X Y (Con e.c1.b e.c1.c) (ξ (Con e.c1.b e.c1.c) j)) (tri e.c1)
        + Fg w (pth Con X Y (Con e.c2.b e.c2.c) (ξ (Con e.c2.b e.c2.c) j)) (tri e.c2))
  have half : (es.map fun e => J e * del X Y e.c1.b e.c1.c).sum = 0 := by
    have key : ∀ e ∈ es, J (mateE n0 e) * del X Y (mateE n0 e).c1.b (mateE n0 e).c1.c = J e * del X Y e.c1.b e.c1.c := fun e he => q.term p.symm w (sym_wt hW) ξ he
    rw [List.map_append, List.sum_append, List.map_map] at zero
    have : (es.map ((fun e => J e * del X Y e.c1.b e.c1.c) ∘ mateE n0)).sum = (es.map fun e => J e * del X Y e.c1.b e.c1.c).sum := by
      congr 1; exact List.map_congr_left key
    have z : (es.map fun e => J e * del X Y e.c1.b e.c1.c).sum + (es.map ((fun e => J e * del X Y e.c1.b e.c1.c) ∘ mateE n0)).sum = 0 := zero
    rw [this] at z; linarith
  refine ⟨J, fun e he => ?_, half⟩
  have he' : e ∈ es ++ es.map (mateE n0) := List.mem_append_left _ he
  have v := p.val e he'
  have k := c.corners e he'
  have cl : ∀ J ≤ n, cellsOk e n J = true →
      (sumLo m W (cells e n J) : ℝ) ≤ (∑ j ∈ Finset.range J, (Fg w (pth Con X Y (Con e.c1.b e.c1.c) (ξ (Con e.c1.b e.c1.c) j)) (tri e.c1)
        + Fg w (pth Con X Y (Con e.c2.b e.c2.c) (ξ (Con e.c2.b e.c2.c) j)) (tri e.c2))) * u ^ 2 ∧
      (∑ j ∈ Finset.range J, (Fg w (pth Con X Y (Con e.c1.b e.c1.c) (ξ (Con e.c1.b e.c1.c) j)) (tri e.c1)
        + Fg w (pth Con X Y (Con e.c2.b e.c2.c) (ξ (Con e.c2.b e.c2.c) j)) (tri e.c2))) * u ^ 2 ≤ (sumHi m W (cells e n J) : ℝ) := by
    intro J
    induction J with
    | zero => intro _ _; simp [cells, sumLo, sumHi]
    | succ J ih =>
      intro hJ ok
      simp only [cellsOk, Bool.and_eq_true] at ok
      obtain ⟨i1, i2⟩ := ih (by omega) ok.2
      obtain ⟨_, x1, x0, _⟩ := h1 (Con e.c1.b e.c1.c) J (by omega)
      obtain ⟨_, y1, y0, _⟩ := h1 (Con e.c2.b e.c2.c) J (by omega)
      obtain ⟨a1, a2⟩ := v.1.cell k.1 c.pos ok.1.1 x0 x1 (wt m W)
      obtain ⟨b1, b2⟩ := v.2.cell k.2 c.pos ok.1.2 y0 y1 (wt m W)
      rw [Finset.sum_range_succ]
      simp only [cells, sumLo, sumHi]
      push_cast
      constructor
      · refine (add_le_add a1 (add_le_add b1 i1)).trans_eq ?_
        simp only [w]; ring
      · refine le_trans (le_of_eq ?_) (add_le_add a2 (add_le_add b2 i2))
        simp only [w]; ring
  exact cl n le_rfl (edges e he)

/-- **All products on the edges agree.** -/
theorem equal_half (c : BaseW n (es ++ es.map (mateE n0)) M ch cl) (edges : ∀ e ∈ es, edgeOk m n Ws e = true) (own : ownOk 0 es = true)
    (p : Pair Con X Y (es ++ es.map (mateE n0)) M) (q : Mates n0 Con X Y es) (sW : ∀ W ∈ Ws, symOk n0 m W = true) : ∀ e ∈ es, ip Y e.c1.b e.c1.c = ip X e.c1.b e.c1.c := by
  classical
  let d (e : Edge) : ℝ := if e ∈ es then del X Y e.c1.b e.c1.c else 0
  have hd (e) (he : e ∈ es) : d e = del X Y e.c1.b e.c1.c := if_pos he
  have hc (e : Edge) (k : e.c1.kx = true) : d e ≤ 0 := by
    by_cases he : e ∈ es
    · rw [hd e he]; exact p.con _ _ (by rw [← (p.val e (List.mem_append_left _ he)).1.kx, k])
    · exact (if_neg he).le
  have win := (winner d hc es 0 own).2
  have u2 : 0 < u ^ 2 := pow_pos u_pos 2
  have row (r W : ℕ) (hW : symOk n0 m W = true) : (es.map fun e => (part m W (cells e n n) e.own r : ℝ) * |d e|).sum ≤ 0 := by
    obtain ⟨J, hJ, h0⟩ := relation_half c (fun e he => (Bool.and_eq_true _ _ ▸ edges e he : _ ∧ _).1) p.two q W hW
    obtain ⟨t, ht, hw⟩ := win r
    have le : (es.map fun e => (part m W (cells e n n) e.own r : ℝ) * |d e|).sum ≤ (es.map fun e => t * u ^ 2 * (J e * del X Y e.c1.b e.c1.c)).sum := by
      refine List.sum_le_sum fun e he => ?_
      obtain ⟨j1, j2⟩ := hJ e he
      rw [← hd e he]
      unfold part
      split
      · next hb =>
        rw [Nat.beq_eq] at hb
        have := hw e he hb
        calc (sumLo m W (cells e n n) : ℝ) * |d e| ≤ J e * u ^ 2 * |d e| := mul_le_mul_of_nonneg_right j1 (abs_nonneg _)
          _ = _ := by rw [← this]; ring
      · have m1 := le_mx (-sumLo m W (cells e n n)) (sumHi m W (cells e n n))
        have q1 : -(sumLo m W (cells e n n) : ℝ) ≤ (mx (-sumLo m W (cells e n n)) (sumHi m W (cells e n n)) : Int) := by exact_mod_cast m1.1
        have q2 : (sumHi m W (cells e n n) : ℝ) ≤ (mx (-sumLo m W (cells e n n)) (sumHi m W (cells e n n)) : Int) := by exact_mod_cast m1.2
        generalize mx (-sumLo m W (cells e n n)) (sumHi m W (cells e n n)) = Q at *
        have b : |J e * u ^ 2| ≤ Q := abs_le.mpr ⟨by linarith, by linarith⟩
        have b2 : |t * (J e * u ^ 2) * d e| ≤ Q * |d e| := by
          rw [abs_mul, abs_mul]
          have : |t| = 1 := by rcases ht with rfl | rfl <;> simp
          rw [this, one_mul]
          exact mul_le_mul_of_nonneg_right b (abs_nonneg _)
        push_cast
        have := (abs_le.mp b2).1
        linarith
    refine le.trans_eq ?_
    rw [List.sum_map_mul_left, h0, mul_zero]
  have tot : ∀ (Ws : List ℕ), (∀ W ∈ Ws, symOk n0 m W = true) → ∀ (r : ℕ), (es.map fun e => (total m (cells e n n) e.own r Ws : ℝ) * |d e|).sum ≤ 0 := by
    intro Ws
    induction Ws with
    | nil => intro _ r; simp [total]
    | cons W Ws ih =>
      intro sW r
      have := add_nonpos (row r W (sW W List.mem_cons_self)) (ih (fun W h => sW W (List.mem_cons_of_mem _ h)) (r + 1))
      rw [← List.sum_map_add] at this
      refine le_of_eq_of_le ?_ this
      congr 1
      refine List.map_congr_left fun e _ => ?_
      simp only [total]; push_cast; ring
  have pos (e) (he : e ∈ es) : (0:ℝ) < total m (cells e n n) e.own 0 Ws := by
    have := edges e he
    unfold edgeOk at this
    rw [Bool.and_eq_true, lt_iff] at this
    exact_mod_cast this.2
  intro e he
  have z : (total m (cells e n n) e.own 0 Ws : ℝ) * |d e| ≤ 0 := by
    refine le_trans ?_ (tot Ws sW 0)
    refine List.single_le_sum ?_ _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (pos e' he').le (abs_nonneg _)
  have z' : |d e| = 0 := le_antisymm (by by_contra! q; exact absurd z (not_le.mpr (mul_pos (pos e he) q))) (abs_nonneg _)
  have := abs_eq_zero.mp z'
  rw [hd e he] at this
  unfold del at this
  linarith
end main

/-- the intervals of an edge describe `X` and `Y`; contacts: not larger than in the reference -/
theorem side_sound_le {D : Inst} (q0 : 0 < D.q) {X Y : Fin D.N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT D.T X)
    (hC : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪Y i, Y j⟫ ≤ ⟪X i, X j⟫) {A : List (ℕ × ℕ)} (K : D.Kn Y A) {i j : ℕ} {x d : Iv} {k : Bool}
    (h : D.sideA A i j x d k = true) :
    In x (ip (ex X) i j) ∧ In d (Loc.K.del (ex X) (ex Y) i j) ∧ k = has i j D.C ∧ has i j A = true := by
  simp only [Inst.sideA, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hh, hk⟩, a⟩, b⟩ := h
  obtain ⟨a', b', rfl, rfl, w⟩ := K i j hh
  unfold Loc.K.del ip
  rw [ex_val, ex_val, ex_val, ex_val]
  refine ⟨near_sound hT hX a' b' a, shift_sound q0 b ?_ fun e => ?_, hk, hh⟩
  · have g := abs_le.mp (gr_sound hT hX a' b')
    have w' := abs_le.mp w
    exact abs_le.mpr ⟨by linarith [g.1, g.2, w'.1, w'.2], by linarith [g.1, g.2, w'.1, w'.2]⟩
  · rcases has_iff.mp (show has (a' : ℕ) b' D.C = true by rw [← hk]; exact e) with h | h
    · exact sub_nonpos.mpr (hC _ _ h)
    · rw [real_inner_comm (Y b'), real_inner_comm (X b')]; exact sub_nonpos.mpr (hC _ _ h)

/-- the contacts of the certificate -/
def conOf (D : Inst) (i j : ℕ) : Bool := has i j D.C && has i j D.E

/-- **The map, when the checks give equal products on the edges** (`eqv`). -/
theorem map_core {n0 : ℕ} (D0 : Inst) {A : List N3} (h2 : ok2 n0 D0 A = true) (h3 : (full n0 D0).ok37 A = true)
    {D : Inst} (hD : D = full n0 D0)
    {M : List (Triple D.N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {X : Fin D.N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT D.T X)
    {Y : Fin D.N → V} (hY : ∀ i, ‖Y i‖ = 1) (hC : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪Y i, Y j⟫ ≤ ⟪X i, X j⟫)
    (mE : D.Kn Y D.E) {s : ℝ} (hs : s = 1 ∨ s = -1) (n2 : ∀ f ∈ M, 0 < s * det3 (Y f.1) (Y f.2.1) (Y f.2.2))
    (aX : ∀ i j : Fin D.N, (j : ℕ) = mate n0 i → X j = -X i) (aY : ∀ i j : Fin D.N, (j : ℕ) = mate n0 i → Y j = -Y i)
    (eqv : BaseW D0.n (D0.corners ++ D0.corners.map (mateE n0)) D.M D.chains (cls A D.loose) →
      Pair (conOf D) (ex X) (ex Y) (D0.corners ++ D0.corners.map (mateE n0)) D.M → Mates n0 (conOf D) (ex X) (ex Y) D0.corners → ownOk 0 D0.corners = true →
      (∀ W ∈ D0.rows, symOk n0 D0.m W = true) → ∀ e ∈ D0.corners, ip (ex Y) e.c1.b e.c1.c = ip (ex X) e.c1.b e.c1.c) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, Y i = R (X i) := by
  rw [← hD] at h3
  simp only [ok2, Inst.ok37, Bool.and_eq_true, all_iff, Nat.blt_eq, Nat.beq_eq] at h2 h3
  obtain ⟨⟨⟨⟨⟨eN, sW⟩, own⟩, n0'⟩, q0⟩, cor'⟩ := h2
  rw [← hD] at cor'
  have cor (e) (he : e ∈ D.corners) := (cor' e he).1
  have tw (e) (he : e ∈ D.corners) := (cor' e he).2
  have hc : D.corners = D0.corners ++ D0.corners.map (mateE n0) := by rw [hD]; rfl
  replace q0 : 0 < D.q := by rw [hD]; exact q0
  have n0'' : 0 < D.n := by rw [hD]; exact n0'
  obtain ⟨⟨⟨⟨⟨perm, chains⟩, short⟩, pos⟩, f0⟩, cov⟩ := h3
  have mM (f : N3) (h : f ∈ D.M) : ∃ g ∈ M, f = ((g.1 : ℕ), (g.2.1 : ℕ), (g.2.2 : ℕ)) := by
    rw [← hM] at h
    obtain ⟨g, hg, e⟩ := List.mem_map.mp h
    exact ⟨g, hg, e.symm⟩
  have oX : ∀ f ∈ M, 0 < (1:ℝ) * det3 (X f.1) (X f.2.1) (X f.2.2) := by
    intro f hf
    have m : ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ)) ∈ D.M := hM ▸ List.mem_map.mpr ⟨f, hf, rfl⟩
    have q := pos _ m
    dsimp only at q
    rw [one_mul]
    exact dt_sound (T := D.T) hT hX f.1 f.2.1 f.2.2 q
  have side (i j : ℕ) (x d : Iv) (k : Bool) (h : D.side i j x d k = true) :
      In x (ip (ex X) i j) ∧ In d (Loc.K.del (ex X) (ex Y) i j) ∧ k = conOf D i j := by
    obtain ⟨a, b, e, f⟩ := side_sound_le q0 hX hT hC mE h
    exact ⟨a, b, by simp only [conOf, f, Bool.and_true]; exact e⟩
  have cv (k : Cor) (h : D.corOk7 A k = true) : Val (conOf D) (ex X) (ex Y) k ∧ cornerOk k = true ∧ Cls (cls A D.loose (tri k)) k := by
    simp only [Inst.corOk7, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, w⟩ := h
    have a' := side _ _ _ _ _ a
    have b' := side _ _ _ _ _ b
    have c' := side _ _ _ _ _ c
    exact ⟨⟨a'.1, b'.1, c'.1, a'.2.1, b'.2.1, c'.2.1, a'.2.2, b'.2.2, c'.2.2⟩, d, cls_sound w⟩
  have ck : BaseW D.n D.corners D.M D.chains (cls A D.loose) := by
    refine ⟨n0'', fun e he => ⟨(cv _ (cor e he).1).2.1, (cv _ (cor e he).2).2.1⟩,
      fun e he => ⟨(cv _ (cor e he).1).2.2, (cv _ (cor e he).2).2.2⟩, tw, List.isPerm_iff.mp perm, ?_, fun c hc => by have := short c hc; unfold shortOk at this; rw [arc_eq, Nat.ble_eq] at this; exact this⟩
    have := List.isPerm_iff.mp chains
    simp only [arc_eq] at this
    exact this
  have sgn {Z : Fin D.N → V} {t : ℝ} (h : ∀ f ∈ M, 0 < t * det3 (Z f.1) (Z f.2.1) (Z f.2.2)) :
      ∀ f ∈ D.M, 0 < t * det3 (ex Z f.1) (ex Z f.2.1) (ex Z f.2.2) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mM f hf
    simp only [ex_val]
    exact h g hg
  have pr : Pair (conOf D) (ex X) (ex Y) D.corners D.M := by
    refine ⟨ex_unit hX, ex_unit hY, ⟨1, Or.inl rfl, sgn oX⟩, ⟨s, hs, sgn n2⟩, fun e he => ⟨(cv _ (cor e he).1).1, (cv _ (cor e he).2).1⟩,
      fun i j => by simp only [conOf]; rw [has_comm i j, has_comm i j], fun i j h => ?_⟩
    unfold conOf at h
    rw [Bool.and_eq_true] at h
    obtain ⟨a, b, rfl, rfl, _⟩ := mE i j h.2
    unfold Loc.K.del ip
    rw [ex_val, ex_val, ex_val, ex_val]
    rcases has_iff.mp h.1 with h | h
    · exact sub_nonpos.mpr (hC _ _ h)
    · rw [real_inner_comm (Y b), real_inner_comm (X b)]; exact sub_nonpos.mpr (hC _ _ h)
  have lab (i j : ℕ) (h : conOf D i j = true ∨ has i j D.E = true) : i < D.N ∧ j < D.N := by
    have h' : has i j D.E = true := by
      rcases h with h | h
      · exact (Bool.and_eq_true _ _ ▸ h).2
      · exact h
    obtain ⟨a, b, rfl, rfl, _⟩ := mE i j h'; exact ⟨a.2, b.2⟩
  have eN' : D.N = n0 + n0 := by rw [hD]; exact eN
  have ma {Z : Fin D.N → V} (aZ : ∀ i j : Fin D.N, (j : ℕ) = mate n0 i → Z j = -Z i) (i : ℕ) (hi : i < D.N) : ex Z (mate n0 i) = -ex Z i := by
    have hj : mate n0 i < D.N := by rw [mate_eq]; split_ifs <;> omega
    have := aZ ⟨i, hi⟩ ⟨mate n0 i, hj⟩ rfl
    rw [← ex_val Z ⟨i, hi⟩, ← ex_val Z ⟨mate n0 i, hj⟩] at this; exact this
  have hs3 (k : Cor) (h : D.corOk7 A k = true) : has k.b k.c D.E = true ∧ has k.a k.b D.E = true ∧ has k.a k.c D.E = true := by
    simp only [Inst.corOk7, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, w⟩ := h
    exact ⟨(side_sound_le q0 hX hT hC mE a).2.2.2, (side_sound_le q0 hX hT hC mE b).2.2.2, (side_sound_le q0 hX hT hC mE c).2.2.2⟩
  have mt : Mates n0 (conOf D) (ex X) (ex Y) D0.corners := fun e he => by
    have he1 : e ∈ D.corners := by rw [hc]; exact List.mem_append_left _ he
    have he2 : mateE n0 e ∈ D.corners := by rw [hc]; exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    have one (k : Cor) (h1 : D.corOk7 A k = true) (h2 : D.corOk7 A (mateC n0 k) = true) : MateC n0 (conOf D) (ex X) (ex Y) k := by
      obtain ⟨p1, p2, p3⟩ := hs3 k h1
      have a1 := (cv _ h1).1
      have a2 := (cv _ h2).1
      have l1 := lab _ _ (Or.inr p1)
      have l2 := lab _ _ (Or.inr p2)
      rw [eN'] at l1 l2
      exact ⟨l2.1, l1.1, l1.2, a2.kx.symm.trans a1.kx, a2.kz.symm.trans a1.ky, a2.ky.symm.trans a1.kz,
        fun i hi => ma aX i (by omega), fun i hi => ma aY i (by omega)⟩
    have c1 := cor e he1
    have c2 := cor _ he2
    exact ⟨one _ c1.1 c2.1, one _ c1.2 c2.2⟩
  have eq : ∀ e ∈ D.corners, ip (ex Y) e.c1.b e.c1.c = ip (ex X) e.c1.b e.c1.c := by
    have en : D0.n = D.n := by rw [hD]; rfl
    have z := eqv (by rw [en, ← hc]; exact ck) (hc ▸ pr) mt own sW
    intro e he
    rw [hc] at he
    rcases List.mem_append.mp he with h | h
    · exact z e h
    · obtain ⟨e', h', rfl⟩ := List.mem_map.mp h
      have m := (mt e' h').1
      show ip (ex Y) (mate n0 e'.c1.c) (mate n0 e'.c1.b) = ip (ex X) (mate n0 e'.c1.c) (mate n0 e'.c1.b)
      rw [m.ipX m.c m.b, m.ipY m.c m.b, ip_comm (ex Y), ip_comm (ex X)]
      exact z e' h'
  have eqr : ∀ g ∈ D.M.flatMap rot3, ip (ex Y) g.2.1 g.2.2 = ip (ex X) g.2.1 g.2.2 := by
    intro g hg
    obtain ⟨e, he, h⟩ := List.mem_flatMap.mp (ck.perm.symm.subset hg)
    have w := eq e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact w
    · have t := tw e he
      unfold K.twin at t
      simp only [Bool.and_eq_true, Nat.beq_eq] at t
      show ip (ex Y) e.c2.b e.c2.c = ip (ex X) e.c2.b e.c2.c
      rw [t.1.1, t.1.2, ip_comm (ex Y), ip_comm (ex X)]
      exact w
  have ip_val (Z : Fin D.N → V) (a b : Fin D.N) : ip (ex Z) a b = ⟪Z a, Z b⟫ := by unfold ip; rw [ex_val, ex_val]
  have eqf : ∀ f ∈ M, ⟪Y f.1, Y f.2.1⟫ = ⟪X f.1, X f.2.1⟫ ∧ ⟪Y f.2.1, Y f.2.2⟫ = ⟪X f.2.1, X f.2.2⟫ ∧ ⟪Y f.2.2, Y f.1⟫ = ⟪X f.2.2, X f.1⟫ := by
    intro f hf
    have m : ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ)) ∈ D.M := hM ▸ List.mem_map.mpr ⟨f, hf, rfl⟩
    have r (g : T3) (h : g ∈ rot3 ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) := eqr g (List.mem_flatMap.mpr ⟨_, m, h⟩)
    have a1 := r ((f.2.2 : ℕ), (f.1 : ℕ), (f.2.1 : ℕ)) (by simp [rot3])
    have a2 := r ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ)) (by simp [rot3])
    have a3 := r ((f.2.1 : ℕ), (f.2.2 : ℕ), (f.1 : ℕ)) (by simp [rot3])
    simp only [ip_val] at a1 a2 a3
    exact ⟨a1, a2, a3⟩
  obtain ⟨g0, hg0, e0⟩ := mM D.f0 (by simpa using f0)
  refine map_of_edges hX hY (Or.inl rfl) oX n2 eqf hg0 fun P p1 p2 p3 step i => ?_
  let P' (i : ℕ) : Prop := ∀ h : i < D.N, P ⟨i, h⟩
  have hR : ∀ g ∈ D.M.flatMap Inst.rot, P' g.1 → P' g.2.1 → P' g.2.2 := by
    intro g hg q1 q2
    obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp hg
    obtain ⟨f', hf', rfl⟩ := mM f hf
    have st := step f' hf'
    simp only [Inst.rot, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact fun _ => st f' (by simp [rots]) (q1 f'.1.2) (q2 f'.2.1.2)
    · exact fun _ => st (f'.2.1, f'.2.2, f'.1) (by simp [rots]) (q1 f'.2.1.2) (q2 f'.2.2.2)
    · exact fun _ => st (f'.2.2, f'.1, f'.2.1) (by simp [rots]) (q1 f'.2.2.2) (q2 f'.1.2)
  have fin := place_sound (P := P') hR D.order [D.f0.1, D.f0.2.1, D.f0.2.2] fun i hi => by
    rw [e0] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact fun _ => p1
    · exact fun _ => p2
    · exact fun _ => p3
  exact fin i (by simpa using cov i (List.mem_range.mpr i.2)) i.2

/-- **The map from the checks.** `E`, `M`: edges and faces; `T`: the table (unit `10⁻¹²`); `C`: contacts of the reference. -/
theorem map_half {n0 : ℕ} (D0 : Inst) {A : List N3} (h1 : D0.ok1 = true) (h2 : ok2 n0 D0 A = true) (h3 : (full n0 D0).ok37 A = true)
    {D : Inst} (hD : D = full n0 D0)
    {M : List (Triple D.N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {c : ℝ} {X : Fin D.N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT D.T X) (hC : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪X i, X j⟫ = c ∧ i ≠ j)
    {Y : Fin D.N → V} (hY : Sep c Y) (mE : D.Kn Y D.E) {s : ℝ} (hs : s = 1 ∨ s = -1) (n2 : ∀ f ∈ M, 0 < s * det3 (Y f.1) (Y f.2.1) (Y f.2.2))
    (aX : ∀ i j : Fin D.N, (j : ℕ) = mate n0 i → X j = -X i) (aY : ∀ i j : Fin D.N, (j : ℕ) = mate n0 i → Y j = -Y i) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, Y i = R (X i) :=
  map_core D0 h2 h3 hD hM hX hT hY.1 (fun i j h => by obtain ⟨e, ne⟩ := hC i j h; rw [e]; exact hY.2 _ _ ne) mE hs n2 aX aY fun c p q own sW =>
    equal_half c (all_iff.mp h1) own p q sW

/-- **Local uniqueness for lines from the checks.** -/
theorem unique_lines {n N : ℕ} (h : N = n + n) (D : Inst) {A : List N3} (h1 : D.ok1 = true) (h2 : ok2 n D A = true) (h3 : ok3 n D A = true)
    {E : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {p : Fin N → Fin N → ℝ} (hp : ∀ i j, p i j = (gr D.T i j : ℝ) / 10 ^ 24) {del : ℝ} (hdel : del = (D.p : ℝ) / D.q)
    {c : ℝ} (hc : -1 ≤ c) {X : Fin n → V} (hX : OnSphere X) (hT : NearT D.T (lift h X))
    (hC : ∀ i j : Fin N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪lift h X i, lift h X j⟫ = c ∧ i ≠ j) (hD : D.Dg = [] := by rfl) : SUniqueL h c X E M p del := by
  have eN : D.N = N := by
    simp only [ok2, Bool.and_eq_true, Nat.beq_eq] at h2
    exact h2.1.1.1.1.1.trans h.symm
  subst eN
  intro Z hZ near
  obtain ⟨n1, s, hs, n2⟩ := near
  have anti (W : Fin n → V) (i j : Fin D.N) (e : (j : ℕ) = mate n i) : lift h W j = -lift h W i := by
    have : j = tau h i := Fin.ext (by rw [e, mate_eq, tau_val])
    rw [this]; exact (lift_anti h W).neg i
  obtain ⟨R, hR⟩ := map_half D h1 h2 h3 (D := full n D) rfl hM (lift_sphere h hX) hT hC (hZ.lift h hc) (by
    show (full n D).Kn _ D.E
    rw [← hE]
    refine Inst.Kn.of_list fun e he => ?_
    have : (full n D).size e.1 e.2 = D.p := by unfold Inst.size full; simp only [hD]; rfl
    rw [this]
    show |_ - (gr D.T e.1 e.2 : ℝ) / 10 ^ 24| ≤ (D.p : ℝ) / D.q
    have := n1 e he
    rw [hp, hdel] at this
    exact this) hs n2 (anti X) (anti Z)
  refine ⟨R, Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun i => ?_⟩
  have := hR ⟨i, by have := i.2; show (i : ℕ) < D.N; omega⟩
  simp only [lift, i.2, dif_pos] at this
  simpa using this

end Lines.LocK
#print axioms Lines.LocK.unique_lines
