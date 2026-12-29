import Tammes.LocHole
import Tammes.RefCase

/-! # Local uniqueness, part 11: all steps, the theorem for a triangulation with holes -/

noncomputable section
namespace Tammes.Loc.K
open Real
open scoped RealInnerProductSpace

/-! ## all steps -/

theorem fits_sound {D : Inst} {i j : ℕ} {d : Iv} (k8 : D.fits i j d = true) :
   -((D.size i j : ℝ) * 1000000000000 - 61 * D.q) * u ≤ d.lo * (D.q * 1000000000000) ∧ (d.hi : ℝ) * (D.q * 1000000000000) ≤ ((D.size i j : ℝ) * 1000000000000 - 61 * D.q) * u := by
  simp only [Inst.fits, Bool.and_eq_true, le_iff] at k8
  generalize D.size i j = S at *
  generalize D.q = q at *
  obtain ⟨a, b⟩ := k8
  have a' : (((-(S * e12 - 61 * q) * sc : Int)) : ℝ) ≤ ((d.lo * (q * e12) : Int) : ℝ) := Int.cast_le.mpr a
  have b' : (((d.hi * (q * e12) : Int)) : ℝ) ≤ (((S * e12 - 61 * q) * sc : Int) : ℝ) := Int.cast_le.mpr b
  have e : ((e12 : Int) : ℝ) = 1000000000000 := by unfold e12; norm_num
  push_cast at a' b'
  rw [e, sc_u] at a' b'
  exact ⟨a', b'⟩

/-- the faces that are known, with their rotations, for `X` and `Y` -/
def KnF (X Y : ℕ → V) (eY : ℝ) (F : List N3) : Prop :=
  ∀ f ∈ F, 0 < (1:ℝ) * det3 (X f.1) (X f.2.1) (X f.2.2) ∧ 0 < eY * det3 (Y f.1) (Y f.2.1) (Y f.2.2)

theorem KnF.rot {X Y : ℕ → V} {eY : ℝ} {f : N3} (h : 0 < (1:ℝ) * det3 (X f.1) (X f.2.1) (X f.2.2) ∧ 0 < eY * det3 (Y f.1) (Y f.2.1) (Y f.2.2)) :
    KnF X Y eY (Inst.rot f) := by
  intro g hg
  simp only [Inst.rot, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact h
  · refine ⟨h.1.trans_eq ?_, h.2.trans_eq ?_⟩ <;> unfold det3 <;> ring
  · refine ⟨h.1.trans_eq ?_, h.2.trans_eq ?_⟩ <;> unfold det3 <;> ring

theorem run_sound {D : Inst} (q0 : 0 < D.q) {c : ℝ} {X Y : Fin D.N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT D.T X)
    (hC : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪X i, X j⟫ = c ∧ i ≠ j) (hY : Sep c Y) {eY : ℝ} (heY : eY = 1 ∨ eY = -1) :
    ∀ (l : List Step) (A : List (ℕ × ℕ)) (F : List N3), D.Kn Y A → KnF (ex X) (ex Y) eY F → D.run A F l = true →
      D.Kn Y D.E ∧ ∀ f ∈ D.M, 0 < eY * det3 (ex Y f.1) (ex Y f.2.1) (ex Y f.2.2)
  | [], A, F, hA, hF, h => by
    unfold Inst.run at h
    simp only [Bool.and_eq_true, all_iff] at h
    refine ⟨fun i j k => ?_, fun f hf => (hF f (by simpa using h.2 f hf)).2⟩
    rw [has_iff] at k
    rcases k with k | k
    · exact hA i j (h.1 _ k)
    · exact hA i j (by rw [has_comm]; exact h.1 _ k)
  | s :: l, A, F, hA, hF, h => by
    unfold Inst.run at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    unfold Inst.stepOk at h1
    simp only [Bool.and_eq_true, all_iff, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩ := h1
    have ss {i j : ℕ} {x d : Iv} {k : Bool} := side_sound (i := i) (j := j) (x := x) (d := d) (k := k) q0 hX hT hC hY hA
    have y := ss k3
    have z := ss k4
    obtain ⟨a, b, ha, hb, _⟩ := hA _ _ y.2.2.2
    obtain ⟨a', b', ha', hb', _⟩ := hA _ _ z.2.2.2
    have x0 : In s.k.x (ip (ex X) s.k.b s.k.c) := by
      rw [← hb, ← hb'] at k2 ⊢
      unfold ip; rw [ex_val, ex_val]; exact near_sound hT hX b b' k2
    have ck (k : Cor) (hk : k ∈ s.ks) : Val (fun i j => has i j D.C) (ex X) (ex Y) k ∧ (k.a, k.b, k.c) ∈ F := by
      have := k1 k hk
      simp only [Inst.chainOk, Bool.and_eq_true] at this
      obtain ⟨⟨⟨u1, u2⟩, u3⟩, u4⟩ := this
      have u1 := ss u1
      have u2 := ss u2
      have u3 := ss u3
      exact ⟨⟨u1.1, u2.1, u3.1, u1.2.1, u2.2.1, u3.2.1, u1.2.2.1, u2.2.2.1, u3.2.2.1⟩, by simpa using u4⟩
    have pX : 0 < (1:ℝ) * det3 (ex X s.k.a) (ex X s.k.b) (ex X s.k.c) := by
      rw [← ha, ← hb, ← hb'] at k6 ⊢
      rw [ex_val, ex_val, ex_val, one_mul]
      exact dt_sound (T := D.T) hT hX a b b' k6
    have oX : ∀ k ∈ s.ks, 0 < (1:ℝ) * det3 (ex X k.a) (ex X k.b) (ex X k.c) := fun k hk => (hF _ (ck k hk).2).1
    have oY : ∀ k ∈ s.ks, 0 < eY * det3 (ex Y k.a) (ex Y k.b) (ex Y k.c) := fun k hk => (hF _ (ck k hk).2).2
    have k5' : s.ks.map tri = (arcs s.k.b s.k.c s.l).map fun g => (s.k.a, g) := by rw [arc_eq] at k5; exact k5
    obtain ⟨p1, p2⟩ := Step.sound (eX := 1) (ex_unit hX) (ex_unit hY.1) (Or.inl rfl) heY k7 x0 y.1 z.1 y.2.1 z.2.1 (fun k hk => (ck k hk).1) k5' oX oY pX
    refine run_sound q0 hX hT hC hY heY l _ _ ?_ ?_ h2
    · unfold Inst.addE
      split
      · next he =>
        rw [he] at k8
        have p2 := p2 he
        intro i j k
        have new : |⟪Y b, Y b'⟫ - (gr D.T b b' : ℝ) / 10 ^ 24| ≤ (D.size b b' : ℝ) / D.q := by
          rw [← hb, ← hb'] at k8 p2
          unfold Loc.K.del ip at p2
          rw [ex_val, ex_val, ex_val, ex_val] at p2
          have g := abs_le.mp (gr_sound hT hX b b')
          obtain ⟨w1, w2⟩ := fits_sound k8
          have q0' : (0:ℝ) < D.q := by exact_mod_cast q0
          have e : (D.size b b' : ℝ) / D.q * D.q = D.size b b' := div_mul_cancel₀ _ q0'.ne'
          generalize (D.size b b' : ℝ) / D.q = S at *
          rw [← e] at w1 w2
          have u0 := u_pos
          have m0 : 0 < (D.q : ℝ) * 1000000000000 * u := by positivity
          generalize hδ : ⟪Y b, Y b'⟫ - ⟪X b, X b'⟫ = δ at *
          have v1 : -(S - 61 / 10 ^ 12) ≤ δ := by
            refine le_of_mul_le_mul_right ?_ m0
            calc -(S - 61 / 10 ^ 12) * ((D.q : ℝ) * 1000000000000 * u) = -(S * D.q * 1000000000000 - 61 * D.q) * u := by ring
              _ ≤ _ := w1
              _ ≤ _ := mul_le_mul_of_nonneg_right p2.1 (by positivity : (0:ℝ) ≤ D.q * 1000000000000)
              _ = _ := by ring
          have v2 : δ ≤ S - 61 / 10 ^ 12 := by
            refine le_of_mul_le_mul_right ?_ m0
            calc δ * ((D.q : ℝ) * 1000000000000 * u) = δ * u * (D.q * 1000000000000) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right p2.2 (by positivity : (0:ℝ) ≤ D.q * 1000000000000)
              _ ≤ _ := w2
              _ = _ := by ring
          exact abs_le.mpr ⟨by linarith only [g.1, v1, hδ], by linarith only [g.2, v2, hδ]⟩
        unfold has at k
        rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at k
        rcases k with (⟨e1, e2⟩ | ⟨e1, e2⟩) | k
        · refine ⟨b, b', hb.trans e1, hb'.trans e2, ?_⟩
          rw [← e1, ← e2, ← hb, ← hb']; exact new
        · refine ⟨b', b, hb'.trans e2, hb.trans e1, ?_⟩
          rw [← e1, ← e2, ← hb, ← hb', real_inner_comm, gr_comm, D.size_comm]; exact new
        · exact hA i j k
      · exact hA
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact KnF.rot ⟨pX, p1⟩ f hf
      · exact hF f hf

/-- **Local uniqueness for a part of the points, whose hull has edges that are not known (diagonals of holes).** `s`: numbers of the part. -/
theorem Inst.unique_part (D : Inst) (H : Holes) (h1 : D.ok1 = true) (h2 : D.ok2 = true) (h3 : D.ok3 = true) (h4 : D.holesOk H = true) {N' : ℕ}
    {table : Fin N' → Fin 3 → ℤ} {K Z : List (ℕ × ℕ)} {lo hi : ℕ} {c : ℝ} {X : Fin N' → V} (hX : RefK.IsRef table K Z lo hi c X) (s : Fin D.N → Fin N')
    (inj : ∀ i j, i ≠ j → s i ≠ s j) (hs : ∀ i m, table (s i) m = co D.T i m)
    (hK : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → (((s i : ℕ), (s j : ℕ)) ∈ K ∨ ((s j : ℕ), (s i : ℕ)) ∈ K) ∧ i ≠ j)
    {M : List (Triple D.N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {E0 : List (Fin D.N × Fin D.N)} (hE0 : (E0.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = H.E0) (size0 : ∀ e ∈ E0, D.size e.1 e.2 = D.p)
    {M0 : List (Triple D.N)} (hM0 : (M0.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = H.M0)
    {E' : List (Fin N' × Fin N')} (sE : ∀ e ∈ E0, (s e.1, s e.2) ∈ E') {M' : List (Triple N')} (sM : ∀ f ∈ M0, (s f.1, s f.2.1, s f.2.2) ∈ M')
    {del : ℝ} (hdel : del = (D.p : ℝ) / D.q) {Y : Fin N' → V} (hY : Sep c Y) (near : Near E' M' (fun i j => (RefK.tp table i j : ℝ) / 10 ^ 24) del Y) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, Y (s i) = R (X (s i)) := by
  obtain ⟨n1, e, he, n2⟩ := near
  have q0 : 0 < D.q := by
    simp only [Inst.ok2, Bool.and_eq_true, Nat.blt_eq] at h2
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
  have A : D.Kn (fun i => Y (s i)) H.E0 := by
    rw [← hE0]
    refine Inst.Kn.of_list fun f hf => ?_
    have := n1 _ (sE f hf)
    rw [size0 f hf, ← hdel, ← tpg]
    exact this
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
  obtain ⟨kE, kM⟩ := run_sound q0 uX hT hC sY he H.steps _ _ A F h4.2
  refine D.map h1 h2 h3 hM uX hT hC sY kE he fun f hf => ?_
  have := kM ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ)) (hM ▸ List.mem_map.mpr ⟨f, hf, rfl⟩)
  dsimp only at this
  rwa [ex_val, ex_val, ex_val] at this

end Tammes.Loc.K
