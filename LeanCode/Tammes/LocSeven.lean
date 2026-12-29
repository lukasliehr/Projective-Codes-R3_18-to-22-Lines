import Tammes.LocHoles
import Tammes.LocSum
import Tammes.LocSevenK

/-! # Local uniqueness with vertices of degree 7

The theorems `Checks.equal`, `Inst.map`, `Inst.unique_part` with three classes of corners (`Tammes/LocSum.lean`). -/

noncomputable section
namespace Tammes.Loc.K
open Real
open scoped RealInnerProductSpace

section main
variable {m n : ℕ} {Ws : List ℕ} {es : List Edge} {M : List T3} {ch : List (ℕ × ℕ × List ℕ)} {cl : T3 → ℕ} {Con : ℕ → ℕ → Bool} {X Y : ℕ → V}

theorem Pair.two (p : Pair Con X Y es M) : Two Con X Y es M := ⟨p.nX, p.nY, p.oX, p.oY, p.val, p.symm⟩

/-- the linear relation of a row with the intervals of the cells -/
theorem BaseW.relation_cells (c : BaseW n es M ch cl) (edges : ∀ e ∈ es, edgeOk m n Ws e = true) (p : Two Con X Y es M) (W : ℕ) :
    ∃ J : Edge → ℝ, (∀ e ∈ es, (sumLo m W (cells e n n) : ℝ) ≤ J e * u ^ 2 ∧ J e * u ^ 2 ≤ (sumHi m W (cells e n n) : ℝ)) ∧
      (es.map fun e => J e * del X Y e.c1.b e.c1.c).sum = 0 := by
  let w : ℕ → ℝ := fun i => (wt m W i : ℝ)
  obtain ⟨ξ, h1, zero⟩ := c.relation p w
  refine ⟨_, fun e he => ?_, zero⟩
  have v := p.val e he
  have k := c.corners e he
  have eo := edges e he
  unfold edgeOk at eo
  rw [Bool.and_eq_true] at eo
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
  exact cl n le_rfl eo.1

/-- **All products on the edges agree.** -/
theorem BaseW.equal (c : BaseW n es M ch cl) (edges : ∀ e ∈ es, edgeOk m n Ws e = true) (own : ownOk 0 es = true) (p : Pair Con X Y es M) : ∀ e ∈ es, ip Y e.c1.b e.c1.c = ip X e.c1.b e.c1.c := by
  classical
  let d (e : Edge) : ℝ := if e ∈ es then del X Y e.c1.b e.c1.c else 0
  have hd (e) (he : e ∈ es) : d e = del X Y e.c1.b e.c1.c := if_pos he
  have hc (e : Edge) (k : e.c1.kx = true) : d e ≤ 0 := by
    by_cases he : e ∈ es
    · rw [hd e he]; exact p.con _ _ (by rw [← (p.val e he).1.kx, k])
    · exact (if_neg he).le
  have win := (winner d hc es 0 own).2
  have u2 : 0 < u ^ 2 := pow_pos u_pos 2
  have row (r W : ℕ) : (es.map fun e => (part m W (cells e n n) e.own r : ℝ) * |d e|).sum ≤ 0 := by
    obtain ⟨J, hJ, h0⟩ := c.relation_cells edges p.two W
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
  have tot : ∀ (Ws : List ℕ) (r : ℕ), (es.map fun e => (total m (cells e n n) e.own r Ws : ℝ) * |d e|).sum ≤ 0 := by
    intro Ws
    induction Ws with
    | nil => intro r; simp [total]
    | cons W Ws ih =>
      intro r
      have := add_nonpos (row r W) (ih (r + 1))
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
    refine le_trans ?_ (tot Ws 0)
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

/-- **The map from the checks.** `E`, `M`: edges and faces; `T`: the table (unit `10⁻¹²`); `C`: contacts of the reference. -/
theorem Inst.map7 (D : Inst) {A : List N3} (h1 : D.ok1 = true) (h2 : D.ok27 A = true) (h3 : D.ok37 A = true)
    {M : List (Triple D.N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {c : ℝ} {X : Fin D.N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT D.T X) (hC : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪X i, X j⟫ = c ∧ i ≠ j)
    {Y : Fin D.N → V} (hY : Sep c Y) (mE : D.Kn Y D.E) {s : ℝ} (hs : s = 1 ∨ s = -1) (n2 : ∀ f ∈ M, 0 < s * det3 (Y f.1) (Y f.2.1) (Y f.2.2)) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, Y i = R (X i) := by
  simp only [Inst.ok1, Inst.ok27, Inst.ok37, Bool.and_eq_true, all_iff, Nat.blt_eq] at h1 h2 h3
  obtain ⟨⟨⟨⟨n0, q0⟩, cor⟩, own⟩, tw⟩ := h2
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
  let Con (i j : ℕ) : Bool := has i j D.C && has i j D.E
  have side (i j : ℕ) (x d : Iv) (k : Bool) (h : D.side i j x d k = true) :
      In x (ip (ex X) i j) ∧ In d (Loc.K.del (ex X) (ex Y) i j) ∧ k = Con i j := by
    obtain ⟨a, b, e, f⟩ := side_sound q0 hX hT hC hY mE h
    exact ⟨a, b, by simp only [Con, f, Bool.and_true]; exact e⟩
  have cv (k : Cor) (h : D.corOk7 A k = true) : Val Con (ex X) (ex Y) k ∧ cornerOk k = true ∧ Cls (cls A D.loose (tri k)) k := by
    simp only [Inst.corOk7, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, w⟩ := h
    have a' := side _ _ _ _ _ a
    have b' := side _ _ _ _ _ b
    have c' := side _ _ _ _ _ c
    exact ⟨⟨a'.1, b'.1, c'.1, a'.2.1, b'.2.1, c'.2.1, a'.2.2, b'.2.2, c'.2.2⟩, d, cls_sound w⟩
  have ck : BaseW D.n D.corners D.M D.chains (cls A D.loose) := by
    refine ⟨n0, fun e he => ⟨(cv _ (cor e he).1).2.1, (cv _ (cor e he).2).2.1⟩,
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
  have pr : Pair Con (ex X) (ex Y) D.corners D.M := by
    refine ⟨ex_unit hX, ex_unit hY.1, ⟨1, Or.inl rfl, sgn oX⟩, ⟨s, hs, sgn n2⟩, fun e he => ⟨(cv _ (cor e he).1).1, (cv _ (cor e he).2).1⟩,
      fun i j => by simp only [Con]; rw [has_comm i j, has_comm i j], fun i j h => ?_⟩
    rw [Bool.and_eq_true] at h
    obtain ⟨a, b, rfl, rfl, _⟩ := mE i j h.2
    unfold Loc.K.del ip
    rw [ex_val, ex_val, ex_val, ex_val]
    exact sub_nonpos.mpr (con_le hC hY a b h.1)
  have eq := ck.equal h1 own pr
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
  refine map_of_edges hX hY.1 (Or.inl rfl) oX n2 eqf hg0 fun P p1 p2 p3 step i => ?_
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

/-- **Local uniqueness for a part of the points, whose hull has edges that are not known (diagonals of holes).** `s`: numbers of the part. -/
theorem Inst.unique_part7 (D : Inst) (H : Holes) {A : List N3} (h1 : D.ok1 = true) (h2 : D.ok27 A = true) (h3 : D.ok37 A = true) (h4 : D.holesOk H = true) {N' : ℕ}
    {table : Fin N' → Fin 3 → ℤ} {K Z : List (ℕ × ℕ)} {lo hi : ℕ} {c : ℝ} {X : Fin N' → V} (hX : RefK.IsRef table K Z lo hi c X) (s : Fin D.N → Fin N')
    (inj : ∀ i j, i ≠ j → s i ≠ s j) (hs : ∀ i m, table (s i) m = co D.T i m)
    (hK : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → (((s i : ℕ), (s j : ℕ)) ∈ K ∨ ((s j : ℕ), (s i : ℕ)) ∈ K) ∧ i ≠ j)
    {M : List (Triple D.N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {E0 : List (Fin D.N × Fin D.N)} (hE0 : (E0.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = H.E0) (size0 : ∀ e ∈ E0, D.p ≤ D.size e.1 e.2)
    {M0 : List (Triple D.N)} (hM0 : (M0.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = H.M0)
    {E' : List (Fin N' × Fin N')} (sE : ∀ e ∈ E0, (s e.1, s e.2) ∈ E') {M' : List (Triple N')} (sM : ∀ f ∈ M0, (s f.1, s f.2.1, s f.2.2) ∈ M')
    {del : ℝ} (hdel : del = (D.p : ℝ) / D.q) {Y : Fin N' → V} (hY : Sep c Y) (near : Near E' M' (fun i j => (RefK.tp table i j : ℝ) / 10 ^ 24) del Y) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, Y (s i) = R (X (s i)) := by
  obtain ⟨n1, e, he, n2⟩ := near
  have q0 : 0 < D.q := by
    simp only [Inst.ok27, Bool.and_eq_true, Nat.blt_eq] at h2
    exact h2.1.1.1.2
  have uX : ∀ i, ‖(fun i => X (s i)) i‖ = 1 := fun i => hX.sph _
  have hT : NearT D.T (fun i => X (s i)) := fun i m => by
    have h := hX.tab (s i) m
    rw [hs] at h; exact h.le
  have hC : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪X (s i), X (s j)⟫ = c ∧ i ≠ j := fun i j h => ⟨by
    rcases (hK i j h).1 with h | h
    · exact hX.con _ _ h
    · rw [real_inner_comm]; exact hX.con _ _ h, (hK i j h).2⟩
  have sY : Sep c (fun i => Y (s i)) := ⟨fun i => hY.1 _, fun i j ij => hY.2 _ _ (inj i j ij)⟩
  have tpg (i j : Fin D.N) : RefK.tp table (s i) (s j) = gr D.T i j := by
    unfold RefK.tp gr
    rw [hs, hs, hs, hs, hs, hs]; rfl
  have kn : D.Kn (fun i => Y (s i)) H.E0 := by
    rw [← hE0]
    refine Inst.Kn.of_list fun f hf => ?_
    have := n1 _ (sE f hf)
    rw [← tpg]
    refine this.trans (hdel.trans_le ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast size0 f hf) (Nat.cast_nonneg _)
  have oM {Z : Fin D.N → V} {t : ℝ} {L : List (Triple D.N)} (h : ∀ f ∈ L, 0 < t * det3 (Z f.1) (Z f.2.1) (Z f.2.2)) :
      ∀ f ∈ L.map (fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))), 0 < t * det3 (ex Z f.1) (ex Z f.2.1) (ex Z f.2.2) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    simp only [ex_val]; exact h g hg
  unfold Inst.holesOk at h4
  rw [Bool.and_eq_true, all_iff] at h4
  have F : KnF (ex fun i => X (s i)) (ex fun i => Y (s i)) e (H.M0.flatMap Inst.rot) := by
    intro g hg
    obtain ⟨f, hf, hg⟩ := List.mem_flatMap.mp hg
    refine KnF.rot ⟨?_, ?_⟩ g hg
    · have q := h4.1 f hf
      rw [← hM0] at hf
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
      dsimp only at q ⊢
      rw [ex_val, ex_val, ex_val, one_mul]
      exact dt_sound (T := D.T) hT uX g.1 g.2.1 g.2.2 q
    · rw [← hM0] at hf
      exact oM (Z := fun i => Y (s i)) (fun f hf => n2 _ (sM f hf)) f hf
  obtain ⟨kE, kM⟩ := run_sound q0 uX hT hC sY he H.steps _ _ kn F h4.2
  refine D.map7 h1 h2 h3 hM uX hT hC sY kE he fun f hf => ?_
  have := kM ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ)) (hM ▸ List.mem_map.mpr ⟨f, hf, rfl⟩)
  dsimp only at this
  rwa [ex_val, ex_val, ex_val] at this


end Tammes.Loc.K
