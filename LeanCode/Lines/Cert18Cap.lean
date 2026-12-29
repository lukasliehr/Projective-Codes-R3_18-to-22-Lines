import Lines.RegionTree
import Lines.Cert18CapK

/-! # Wide cells: the coherence bounds the sides of the corners

The checks of `Lines/RegionTree.lean` give every edge the room `p / q` above and below the reference. All inner products are at most `c`, so an edge near `c` needs only the room up to `c` above.
`goes_ownC`, `goes_refC`: the theorems `goes_own`, `goes_ref` with the check `ok2C` in place of `ok2`. The proofs follow `map_core` and `cell_lines` word by word; new is `sideC_sound`. -/

noncomputable section
namespace Lines.LocK
open Tammes Tammes.Loc Tammes.Loc.K Real
open scoped RealInnerProductSpace

theorem loC_sound {p q : ℕ} (hq : 0 < q) {a : ℤ} (ok : loC p q a = true) {r : ℝ} (h : -((p : ℝ) / q + 61 / 10 ^ 12) ≤ r) : (a : ℝ) ≤ r * u := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have e : ((p:ℝ) / q + 61 / 10 ^ 12) * (q * 1000000000000) = p * 1000000000000 + 61 * q := by field_simp; ring
  unfold loC e12 sc at ok
  rw [le_iff] at ok
  have a' : (a : ℝ) * (q * 1000000000000) ≤ -(p * 1000000000000 + 61 * q) * 4294967296 := by exact_mod_cast ok
  have w : (0:ℝ) < q * 1000000000000 := by positivity
  unfold u
  refine le_of_mul_le_mul_right (a'.trans ?_) w
  rw [← e]
  nlinarith [mul_le_mul_of_nonneg_right h w.le]

theorem hiC_sound {p q : ℕ} (hq : 0 < q) {a : ℤ} (ok : hiC p q a = true) {r : ℝ} (h : r ≤ (p : ℝ) / q + 61 / 10 ^ 12) : r * u ≤ (a : ℝ) := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have e : ((p:ℝ) / q + 61 / 10 ^ 12) * (q * 1000000000000) = p * 1000000000000 + 61 * q := by field_simp; ring
  unfold hiC e12 sc at ok
  rw [le_iff] at ok
  have b : ((p:ℝ) * 1000000000000 + 61 * q) * 4294967296 ≤ (a : ℝ) * (q * 1000000000000) := by exact_mod_cast ok
  have w : (0:ℝ) < q * 1000000000000 := by positivity
  unfold u
  refine le_of_mul_le_mul_right (le_trans ?_ b) w
  rw [← e]
  nlinarith [mul_le_mul_of_nonneg_right h w.le]

/-- what is known about the products of `Y` on the edges -/
def KnC (D : Inst) (Y : Fin D.N → V) : Prop :=
  ∀ i j, has i j D.E = true → ∃ a b : Fin D.N, (a : ℕ) = i ∧ (b : ℕ) = j ∧ -((D.p : ℝ) / D.q) ≤ ⟪Y a, Y b⟫ - (gr D.T i j : ℝ) / 10 ^ 24 ∧
    (has i j D.Dg = false → ⟪Y a, Y b⟫ - (gr D.T i j : ℝ) / 10 ^ 24 ≤ (D.p : ℝ) / D.q)

/-- the intervals of an edge describe `X` and `Y` -/
theorem sideC_sound {D : Inst} (q0 : 0 < D.q) {X Y : Fin D.N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT D.T X)
    (hC : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪Y i, Y j⟫ ≤ ⟪X i, X j⟫) {hc hd : ℤ} (d0 : 0 < hd) (cu : ∀ i j, i ≠ j → ⟪Y i, Y j⟫ ≤ (hc : ℝ) / hd) (K : KnC D Y) {i j : ℕ} {x d : Iv} {k : Bool}
    (h : sideC D hc hd i j x d k = true) :
    In x (Loc.K.ip (ex X) i j) ∧ In d (Loc.K.del (ex X) (ex Y) i j) ∧ k = has i j D.C ∧ has i j D.E = true := by
  simp only [sideC, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hh, hk⟩, a⟩, l⟩, b⟩ := h
  obtain ⟨a', b', rfl, rfl, w1, w2⟩ := K i j hh
  unfold Loc.K.del Loc.K.ip
  rw [ex_val, ex_val, ex_val, ex_val]
  have gg := gr_sound hT hX a' b'
  have g := abs_le.mp gg
  refine ⟨near_sound hT hX a' b' a, ⟨loC_sound q0 l (by linarith [g.1, g.2]), ?_⟩, hk, hh⟩
  rw [Bool.or_eq_true, Bool.or_eq_true] at b
  rcases b with b | b | b
  · rw [Bool.and_eq_true, le_iff] at b
    have z : ⟪Y a', Y b'⟫ - ⟪X a', X b'⟫ ≤ 0 := by
      rcases has_iff.mp (show has (a' : ℕ) b' D.C = true by rw [← hk]; exact b.1) with h | h
      · exact sub_nonpos.mpr (hC _ _ h)
      · rw [real_inner_comm (Y b'), real_inner_comm (X b')]; exact sub_nonpos.mpr (hC _ _ h)
    have : (0:ℝ) ≤ d.hi := by exact_mod_cast b.2
    unfold u
    nlinarith
  · rw [Bool.and_eq_true, Bool.not_eq_true'] at b
    exact hiC_sound q0 b.2 (by linarith [w2 b.1, g.1, g.2])
  · rw [Bool.and_eq_true, Bool.not_eq_true'] at b
    have ne : a' ≠ b' := by
      intro e
      have := b.1
      rw [e] at this
      simp at this
    exact startCap_sound d0 b.2 (cu _ _ ne) gg

/-- **The map, when the checks give equal products on the edges** (`eqv`): `map_core` with the corners of `ok2C`. -/
theorem map_coreC {n0 : ℕ} (D0 : Inst) {A : List N3} {hc hd : ℤ} (d0 : 0 < hd) (h2 : ok2C n0 hc hd D0 A = true) (h3 : (full n0 D0).ok37 A = true)
    {D : Inst} (hD : D = full n0 D0)
    {M : List (Triple D.N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {X : Fin D.N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT D.T X)
    {Y : Fin D.N → V} (hY : ∀ i, ‖Y i‖ = 1) (hC : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪Y i, Y j⟫ ≤ ⟪X i, X j⟫)
    (cu : ∀ i j, i ≠ j → ⟪Y i, Y j⟫ ≤ (hc : ℝ) / hd) (mE : KnC D Y) {s : ℝ} (hs : s = 1 ∨ s = -1) (n2 : ∀ f ∈ M, 0 < s * det3 (Y f.1) (Y f.2.1) (Y f.2.2))
    (aX : ∀ i j : Fin D.N, (j : ℕ) = mate n0 i → X j = -X i) (aY : ∀ i j : Fin D.N, (j : ℕ) = mate n0 i → Y j = -Y i)
    (eqv : BaseW D0.n (D0.corners ++ D0.corners.map (mateE n0)) D.M D.chains (cls A D.loose) →
      Pair (conOf D) (ex X) (ex Y) (D0.corners ++ D0.corners.map (mateE n0)) D.M → Mates n0 (conOf D) (ex X) (ex Y) D0.corners → ownOk 0 D0.corners = true →
      (∀ W ∈ D0.rows, symOk n0 D0.m W = true) → ∀ e ∈ D0.corners, Loc.K.ip (ex Y) e.c1.b e.c1.c = Loc.K.ip (ex X) e.c1.b e.c1.c) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, Y i = R (X i) := by
  rw [← hD] at h3
  simp only [ok2C, Inst.ok37, Bool.and_eq_true, all_iff, Nat.blt_eq, Nat.beq_eq] at h2 h3
  obtain ⟨⟨⟨⟨⟨eN, sW⟩, own⟩, n0'⟩, q0⟩, cor'⟩ := h2
  rw [← hD] at cor'
  have cor (e) (he : e ∈ D.corners) := (cor' e he).1
  have tw (e) (he : e ∈ D.corners) := (cor' e he).2
  have hcor : D.corners = D0.corners ++ D0.corners.map (mateE n0) := by rw [hD]; rfl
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
  have side (i j : ℕ) (x d : Iv) (k : Bool) (h : sideC D hc hd i j x d k = true) :
      In x (Loc.K.ip (ex X) i j) ∧ In d (Loc.K.del (ex X) (ex Y) i j) ∧ k = conOf D i j := by
    obtain ⟨a, b, e, f⟩ := sideC_sound q0 hX hT hC d0 cu mE h
    exact ⟨a, b, by simp only [conOf, f, Bool.and_true]; exact e⟩
  have cv (k : Cor) (h : corC D hc hd A k = true) : Val (conOf D) (ex X) (ex Y) k ∧ cornerOk k = true ∧ Cls (cls A D.loose (tri k)) k := by
    simp only [corC, Bool.and_eq_true] at h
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
    unfold Loc.K.del Loc.K.ip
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
  have hs3 (k : Cor) (h : corC D hc hd A k = true) : has k.b k.c D.E = true ∧ has k.a k.b D.E = true ∧ has k.a k.c D.E = true := by
    simp only [corC, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, w⟩ := h
    exact ⟨(sideC_sound q0 hX hT hC d0 cu mE a).2.2.2, (sideC_sound q0 hX hT hC d0 cu mE b).2.2.2, (sideC_sound q0 hX hT hC d0 cu mE c).2.2.2⟩
  have mt : Mates n0 (conOf D) (ex X) (ex Y) D0.corners := fun e he => by
    have he1 : e ∈ D.corners := by rw [hcor]; exact List.mem_append_left _ he
    have he2 : mateE n0 e ∈ D.corners := by rw [hcor]; exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    have one (k : Cor) (h1 : corC D hc hd A k = true) (h2 : corC D hc hd A (mateC n0 k) = true) : MateC n0 (conOf D) (ex X) (ex Y) k := by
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
  have eq : ∀ e ∈ D.corners, Loc.K.ip (ex Y) e.c1.b e.c1.c = Loc.K.ip (ex X) e.c1.b e.c1.c := by
    have en : D0.n = D.n := by rw [hD]; rfl
    have z := eqv (by rw [en, ← hcor]; exact ck) (hcor ▸ pr) mt own sW
    intro e he
    rw [hcor] at he
    rcases List.mem_append.mp he with h | h
    · exact z e h
    · obtain ⟨e', h', rfl⟩ := List.mem_map.mp h
      have m := (mt e' h').1
      show Loc.K.ip (ex Y) (mate n0 e'.c1.c) (mate n0 e'.c1.b) = Loc.K.ip (ex X) (mate n0 e'.c1.c) (mate n0 e'.c1.b)
      rw [m.ipX m.c m.b, m.ipY m.c m.b, Loc.K.ip_comm (ex Y), Loc.K.ip_comm (ex X)]
      exact z e' h'
  have eqr : ∀ g ∈ D.M.flatMap rot3, Loc.K.ip (ex Y) g.2.1 g.2.2 = Loc.K.ip (ex X) g.2.1 g.2.2 := by
    intro g hg
    obtain ⟨e, he, h⟩ := List.mem_flatMap.mp (ck.perm.symm.subset hg)
    have w := eq e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact w
    · have t := tw e he
      unfold K.twin at t
      simp only [Bool.and_eq_true, Nat.beq_eq] at t
      show Loc.K.ip (ex Y) e.c2.b e.c2.c = Loc.K.ip (ex X) e.c2.b e.c2.c
      rw [t.1.1, t.1.2, Loc.K.ip_comm (ex Y), Loc.K.ip_comm (ex X)]
      exact w
  have ip_val (Z : Fin D.N → V) (a b : Fin D.N) : Loc.K.ip (ex Z) a b = ⟪Z a, Z b⟫ := by unfold Loc.K.ip; rw [ex_val, ex_val]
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

/-- **A cell**: lines in the region are congruent to the reference `X`, or a leaf of the tree of passes contains them. -/
theorem cell_linesC {n N : ℕ} (h : N = n + n) {m : ℕ} (es : List (Tm × Tm)) (D : Inst) (hes : D.corners = edgesT 0 es) {A : List N3} {hc hd : ℤ} (d0 : 0 < hd) (h2 : ok2C n hc hd D A = true) (h3 : ok3 n D A = true)
    (pl : placesOk n es D.E = true) {B : List (Rg N)} {q : ℕ} (qp : 0 < q) (inn : rgInA D q hc hd B = true) {s : List Iv} (st : rgOkA D q hc hd B (reps es) s = true)
    {Leaf : List Iv → Prop} (tr : TreeL n m es Leaf s)
    {E : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E) (hB : (B.map fun r => (r.a, r.b)) = E)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {c : ℝ} (hc1 : -1 ≤ c) (cu : c ≤ (hc : ℝ) / hd) {X : Fin n → V} (hX : OnSphere X) (hT : NearT D.T (lift h X))
    (hC : ∀ i j : Fin N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪lift h X i, lift h X j⟫ = c ∧ i ≠ j) (Z : Fin n → V) (hZ : SepL c Z) (near : NearR B q M (prodI fun _ _ => 0) (lift h Z)) :
    CongruentL Z X ∨ ∃ t, Leaf t ∧ Anti n (ex (lift h X)) (ex (lift h Z)) ∧ Rt (ex (lift h X)) (ex (lift h Z)) (reps es) t := by
  have ok2' := h2
  simp only [ok2C, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at ok2'
  have eN : D.N = N := ok2'.1.1.1.1.1.trans h.symm
  have q0 : 0 < D.q := ok2'.1.2
  clear ok2'
  subst eN
  by_cases small : ∃ t, Leaf t ∧ Anti n (ex (lift h X)) (ex (lift h Z)) ∧ Rt (ex (lift h X)) (ex (lift h Z)) (reps es) t
  · exact Or.inr small
  left
  obtain ⟨n1, σ, hs, n2⟩ := near
  have anti (W : Fin n → V) (i j : Fin D.N) (e : (j : ℕ) = mate n i) : lift h W j = -lift h W i := by
    have : j = tau h i := Fin.ext (by rw [e, mate_eq, tau_val])
    rw [this]; exact (lift_anti h W).neg i
  have sZ := hZ.lift h hc1
  have uni := rgA_uniform q0 qp sZ d0 cu inn n1
  obtain ⟨_, K⟩ := kn_of_near (E := E) (U := E.filter fun e => !(has e.1.1 e.2.1 D.Dg)) q0 sZ d0 cu (cap := by simp only [rgInA, Bool.and_eq_true] at inn; exact inn.1) hE
    (by
      simp only [upOk, List.all_eq_true, Bool.or_eq_true]
      intro e he
      cases k : has e.1.1 e.2.1 D.Dg with
      | true => exact Or.inl rfl
      | false => exact Or.inr (by rw [List.elem_eq_mem]; simp [he, k]))
    (fun e he => by rw [← hB] at he; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he; exact (uni r hr).1)
    (fun e he => by
      obtain ⟨he, hD⟩ := List.mem_filter.mp he
      rw [← hB] at he; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he; exact (uni r hr).2 (by simpa using hD))
  obtain ⟨R, hR⟩ := map_coreC D d0 h2 h3 (D := full n D) rfl hM (lift_sphere h hX) hT sZ.1 (fun i j m => by obtain ⟨e, ne⟩ := hC i j m; rw [e]; exact sZ.2 _ _ ne) (fun i j ne => (sZ.2 i j ne).trans cu) K hs n2 (anti X) (anti Z)
    fun c' pr mt own sW => absurd (by
      have ma {W : Fin n → V} (i : ℕ) (hi : i < n + n) : ex (lift h W) (mate n i) = -ex (lift h W) i := by
        have hj : mate n i < n + n := by rw [mate_eq]; split_ifs <;> omega
        have := anti W ⟨i, by omega⟩ ⟨mate n i, by omega⟩ rfl
        rw [← ex_val (lift h W) ⟨i, by omega⟩, ← ex_val (lift h W) ⟨mate n i, by omega⟩] at this; exact this
      have a : Anti n (ex (lift h X)) (ex (lift h Z)) := ⟨ma, ma⟩
      rw [hes] at c' pr mt
      simp only [placesOk, Bool.and_eq_true, all_iff, decide_eq_true_eq, List.any_eq_true, List.mem_range] at pl
      obtain ⟨⟨pl, idx⟩, cov⟩ := pl
      obtain ⟨t, l, r⟩ := TreeL.sound c' pr.two mt a pl idx tr (rgA_start qp (lift_sphere h hX) hT sZ n1 d0 cu st)
      exact ⟨t, l, a, r⟩) small
  refine ⟨R, Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun i => ?_⟩
  have := hR ⟨i, by have := i.2; show (i : ℕ) < D.N; omega⟩
  simp only [lift, i.2, dif_pos] at this
  simpa using this

/-- **A cell with the reference `X`** -/
theorem goes_refC {h : N = n + n} {D : Inst} {A : List N3} {lo hi : ℕ} {c : ℝ} {X : Fin n → V} (r : RefL h D.T D.C lo hi c X) {m : ℕ} {es : List (Tm × Tm)}
    (hes : D.corners = edgesT 0 es) (h2 : ok2C n hi (10 ^ 15) D A = true) (h3 : ok3 n D A = true) (hd : difOk D.C = true) (pl : placesOk n es D.E = true) {B : List (Rg N)} {q : ℕ} (qp : 0 < q)
    (inn : rgInA D q hi (10 ^ 15) B = true) {s : List Iv} (st : rgOkA D q hi (10 ^ 15) B (reps es) s = true) {p' q' : ℕ} (q0' : 0 < q') {Bs : List (List (Rg N))}
    (tr : TreeL n m es (leafQ n p' q' D.T es q Bs) s) {E : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E) (hB : (B.map fun r => (r.a, r.b)) = E)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M) {del' : ℝ} (old : SUniqueL h c X E M (prodT D.T) del') (hdel' : del' = (p' : ℝ) / q')
    (go : ∀ B' ∈ Bs, Goes h c X q M B') : Goes h c X q M B := fun Z hZ near => by
  have c1 : -1 ≤ c := by
    have := r.lo; have : (0:ℝ) ≤ (lo : ℝ) / 10 ^ 15 := by positivity
    linarith
  rcases cell_linesC h es D hes (by norm_num) h2 h3 pl qp inn st tr hE hB hM c1 (by have := r.hi; norm_num at this ⊢; exact this) r.sph r.near
    (fun i j m => ⟨r.con i j m, fun e => by have := List.all_eq_true.mp hd _ m; simp [e] at this⟩) Z hZ near with g | ⟨t, l | ⟨B', hB', o⟩, a, w⟩
  · exact g
  · refine old Z hZ ⟨fun e he => ?_, near.2⟩
    have cov := pl
    simp only [placesOk, Bool.and_eq_true, all_iff, decide_eq_true_eq, List.any_eq_true, List.mem_range] at cov
    have mem : ((e.1 : ℕ), (e.2 : ℕ)) ∈ D.E := by rw [← hE]; exact List.mem_map.mpr ⟨e, he, rfl⟩
    obtain ⟨x, hx, px⟩ := cov.2 _ mem
    have dx := placeOk.del a (by have := e.1.2; omega) (by have := e.2.2; omega) px
    have w := w.get x hx
    have hx' : x < t.length := by rw [← List.Forall₂.length_eq (by assumption)]; exact hx
    have b := finB_sound l (d := t.getD x ⟨0, 0⟩) (by rw [List.getD_eq_getElem _ _ hx']; exact List.getElem_mem hx')
    rw [dx.2] at w
    unfold In Loc.K.del Loc.K.ip at w
    rw [ex_val, ex_val, ex_val, ex_val] at w
    rw [hdel']
    exact fin_arith (by exact_mod_cast q0') b.1 b.2 w.1 w.2 (gr_sound r.near (lift_sphere h r.sph) e.1 e.2)
  · exact go B' hB' Z hZ ⟨outOk_sound qp (lift_sphere h r.sph) r.near h a w o, near.2⟩

/-- **A cell with another reference** -/
theorem goes_ownC {h : N = n + n} {D : Inst} {A : List N3} {lo hi : ℕ} {c : ℝ} (cl : (lo : ℝ) / 10 ^ 15 ≤ c) (ch : c ≤ (hi : ℝ) / 10 ^ 15) {X : Fin n → V} (dir : dirOk n D.T = true) (con : D.C = [])
    {m : ℕ} {es : List (Tm × Tm)} (hes : D.corners = edgesT 0 es) (h2 : ok2C n hi (10 ^ 15) D A = true) (h3 : ok3 n D A = true) (pl : placesOk n es D.E = true) {B : List (Rg N)} {q : ℕ} (qp : 0 < q)
    (inn : rgInA D q hi (10 ^ 15) B = true) {s : List Iv} (st : rgOkA D q hi (10 ^ 15) B (reps es) s = true) {Bs : List (List (Rg N))}
    (tr : TreeL n m es (leafO n D.T es q Bs) s) {E : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E) (hB : (B.map fun r => (r.a, r.b)) = E) (ov : overOk D.T hi E = true)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    (go : ∀ B' ∈ Bs, Goes h c X q M B') : Goes h c X q M B := fun Z hZ near => by
  obtain ⟨sp, ne⟩ := dir_ok dir h
  have c1 : -1 ≤ c := by
    have : (0:ℝ) ≤ (lo : ℝ) / 10 ^ 15 := by positivity
    linarith
  rcases cell_linesC h es D hes (by norm_num) h2 h3 pl qp inn st tr hE hB hM c1 (by norm_num at ch ⊢; exact ch) sp ne (fun i j k => by rw [con] at k; cases k) Z hZ near with g | ⟨t, ⟨B', hB', o⟩, a, w⟩
  · exfalso
    obtain ⟨e, he, o⟩ := List.any_eq_true.mp ov
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at o
    obtain ⟨o1, o2⟩ := o
    have ne' : e.1 ≠ e.2 := by intro q; rw [q] at o1; simp at o1
    have big : c + 61 / 10 ^ 12 < prodT D.T e.1 e.2 := by
      unfold prodT
      have o2' : (hi : ℝ) * 10 ^ 9 + 61 * 10 ^ 12 < gr D.T e.1 e.2 := by exact_mod_cast o2
      rw [lt_div_iff₀ (by positivity)]
      have : c * 10 ^ 15 ≤ hi := by rw [← le_div_iff₀ (by positivity)]; exact ch
      nlinarith
    have sY := (CongruentL.sepL g.symm hZ).lift h c1
    have k := abs_le.mp (gr_sound ne sY.1 e.1 e.2)
    have := sY.2 _ _ ne'
    unfold prodT at big
    linarith [k.1]
  · exact go B' hB' Z hZ ⟨outOk_sound qp (lift_sphere h sp) ne h a w o, near.2⟩

end Lines.LocK
#print axioms Lines.LocK.goes_refC
#print axioms Lines.LocK.goes_ownC
