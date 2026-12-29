import Tammes.Main

/-! # Certificates for single triangulations

A certificate for a triangulation `l` (list of triples): integer weights `w` of the vertices, `n, q ≥ 0` of the edges, transfers `b` of the darts, one bound `M` for every
triple. `Shows.cert`: `2 π ∑ w + ∑ over the darts of b x ≤ ∑ M` (unit `2 ^ -16`), `x = (c0 - inner product) / (1 - c0)` the coordinate of the edge.
`SOut.of_cert`: the triangulation is excluded. `Box`: bounds of the coordinates of all edges, `Box.cut`: one certificate improves the bound of one edge. -/

namespace Tammes
open Hull27
open scoped RealInnerProductSpace

variable {N : ℕ}

/-- the weights of one triangulation; `n`, `q`: edge weights of the convexity, `b`: transfer, `M`: bounds for the triples -/
structure Wts (N : ℕ) where
  w : Fin N → ℤ
  n : Fin N → Fin N → ℤ
  q : Fin N → Fin N → ℤ
  b : Fin N → Fin N → ℤ

namespace Wts
variable (C : Wts N)
/-- the function of the dart `x u` -/
def f (x u : Fin N) : ℤ × ℤ × ℤ × ℤ := (C.w x + C.w u, C.n x u, C.q x u, C.b x u)
def bound (c0 : ℝ) (M : Triple N → ℤ) (t : Triple N) : Prop := TileBound c0 (C.f t.1 t.2.1) (C.f t.2.1 t.2.2) (C.f t.2.2 t.1) (M t)
structure Ok : Prop where
  n0 : ∀ x u, 0 ≤ C.n x u
  q0 : ∀ x u, 0 ≤ C.q x u
  ns : ∀ x u, C.n u x = C.n x u
  qs : ∀ x u, C.q u x = C.q x u
end Wts

/-- the coordinate of an inner product -/
noncomputable def xc (c0 t : ℝ) : ℝ := (c0 - t) / (1 - c0)

theorem xc_nonneg {c0 t : ℝ} (h : c0 < 1) (ht : t ≤ c0) : 0 ≤ xc c0 t := div_nonneg (by linarith) (by linarith)

/-- **The inequality of one certificate.** -/
theorem Shows.cert {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {σ : Equiv.Perm (Fin N)} {l : List (Triple N)} (h1 : c0 < 1)
    (S : Shows T σ l) (r : T.Regular) (m : Metric T c0 Y R g) (s : Sep c0 Y) (C : Wts N) (ok : C.Ok) (M : Triple N → ℤ) (h : ∀ t ∈ l, C.bound c0 M t) :
    2 * Real.pi * ((∑ x, C.w x : ℤ) : ℝ) + (l.map fun t => (C.b t.1 t.2.1 : ℝ) * xc c0 ⟪Y (σ t.1), Y (σ t.2.1)⟫ + C.b t.2.1 t.2.2 * xc c0 ⟪Y (σ t.2.1), Y (σ t.2.2)⟫
      + C.b t.2.2 t.1 * xc c0 ⟪Y (σ t.2.2), Y (σ t.1)⟫).sum ≤ (((l.map M).sum : ℤ) : ℝ) / 2 ^ 16 := by
  have a := S.basic r m s (fun _ _ t => t ≤ c0) (fun x u e => s.2 _ _ (r.ne e)) (fun v => (C.w v : ℝ))
    (fun x u t => (C.n x u * xc c0 t + C.q x u * xc c0 t ^ 2) / 2) (fun x u t => C.b x u * xc c0 t)
    (fun x u t ht => by
      have := xc_nonneg h1 ht
      have a1 : (0 : ℝ) ≤ C.n x u := by exact_mod_cast ok.n0 x u
      have a2 : (0 : ℝ) ≤ C.q x u := by exact_mod_cast ok.q0 x u
      positivity)
    (fun x u t => by simp only [ok.ns, ok.qs]) (fun t => (M t : ℝ) / 2 ^ 16)
    (fun f hf R g0 g1 g2 t _ _ _ => by
      have := h f hf R g0 g1 g2 t
      simp only [side_eq] at this
      convert this using 2 <;> (simp only [Wts.f, xs, xc]; try push_cast) <;> rfl)
  refine le_trans (le_of_eq ?_) (a.trans (le_of_eq ?_))
  · push_cast; rfl
  · have : ∀ L : List (Triple N), (L.map fun t => (M t : ℝ) / 2 ^ 16).sum = (((L.map M).sum : ℤ) : ℝ) / 2 ^ 16 := by
      intro L; induction L with
      | nil => simp
      | cons x L ih => simp only [List.map_cons, List.sum_cons]; rw [ih, Int.cast_add]; ring
    exact this l

/-- In a list that shows a triangulation the opposite dart of every dart occurs; with antisymmetric weights the sum over the darts vanishes. -/
theorem Shows.sum_anti {T : Atlas N} {σ : Equiv.Perm (Fin N)} {l : List (Triple N)} (S : Shows T σ l) (r : T.Regular) (F : Fin N → Fin N → ℝ)
    (h : ∀ x u, x ≠ u → F u x = - F x u) : (l.map fun t => F t.1 t.2.1 + F t.2.1 t.2.2 + F t.2.2 t.1).sum = 0 := by
  classical
  have a := S.sum fun x u => F (σ.symm x) (σ.symm u)
  simp only [Equiv.symm_apply_apply] at a
  rw [← a]
  have swap : ∑ x, ∑ u ∈ T.nbr x, F (σ.symm x) (σ.symm u) = ∑ x, ∑ u ∈ T.nbr x, F (σ.symm u) (σ.symm x) := by
    simp only [Atlas.nbr, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
    by_cases e : T.edge x u
    · rw [if_pos e, if_pos (r.rev e)]
    · rw [if_neg e, if_neg fun h => e (r.rev h)]
  have b : ∑ x, ∑ u ∈ T.nbr x, F (σ.symm u) (σ.symm x) = - ∑ x, ∑ u ∈ T.nbr x, F (σ.symm x) (σ.symm u) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u hu => h _ _ (σ.symm.injective.ne (r.ne (Atlas.mem_nbr.mp hu)))
  linarith [swap.trans b]

/-- The triples of a list that shows a triangulation are different. -/
theorem Shows.nodup {T : Atlas N} {σ : Equiv.Perm (Fin N)} {l : List (Triple N)} (S : Shows T σ l) : l.Nodup := by
  classical
  let D := l.flatMap fun f => [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]
  have nd : D.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro p
    by_cases hp : p ∈ D
    · obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp hp
      have t := S.tri f hf
      have e : T.edge (σ p.1) (σ p.2) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact t.xu
        · exact t.uy
        · exact t.yx
      have := S.all _ _ e
      simp only [Equiv.symm_apply_apply] at this
      exact this.le
    · rw [List.count_eq_zero.mpr hp]; exact zero_le_one
  have := (List.nodup_flatMap.mp nd).2
  refine this.imp fun {a b} h e => ?_
  subst e
  exact h (List.mem_cons_self ..) (List.mem_cons_self ..)

/-- the weight of a pair in a list of pairs -/
def getZ {α : Type} [DecidableEq α] (L : List (α × ℤ)) (t : α) : ℤ := (L.lookup t).getD 0

theorem getZ_mem {α : Type} [DecidableEq α] {L : List (α × ℤ)} (nd : (L.map Prod.fst).Nodup) {p : α × ℤ} (hp : p ∈ L) : getZ L p.1 = p.2 := by
  induction L with
  | nil => simp at hp
  | cons a L ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    unfold getZ
    rcases List.mem_cons.mp hp with rfl | h
    · simp [List.lookup]
    · have ne : p.1 ≠ a.1 := fun e => nd.1 (e ▸ List.mem_map_of_mem h)
      have : (p.1 == a.1) = false := by simpa using ne
      simp only [List.lookup, this]
      exact ih nd.2 h

/-- **A triangulation is excluded by one certificate** (antisymmetric transfers); `L` the triples with their bounds. -/
theorem SOut.of_cert {c0 : ℝ} (h1 : c0 < 1) (L : List (Triple N × ℤ)) (C : Wts N) (ok : C.Ok) (bs : ∀ x u, x ≠ u → C.b u x = - C.b x u)
    (h : ∀ t ∈ L, TileBound c0 (C.f t.1.1 t.1.2.1) (C.f t.1.2.1 t.1.2.2) (C.f t.1.2.2 t.1.1) t.2)
    (room : ((L.map Prod.snd).sum : ℝ) / 2 ^ 16 < 2 * Real.pi * ((∑ x, C.w x : ℤ) : ℝ)) : SOut c0 (L.map Prod.fst) := by
  classical
  intro Y T R g σ s r m S
  have nd := S.nodup
  have e : ((L.map Prod.fst).map (getZ L)) = L.map Prod.snd := by
    rw [List.map_map]; exact List.map_congr_left fun p hp => getZ_mem nd hp
  have a := S.cert h1 r m s C ok (getZ L) fun t ht => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    unfold Wts.bound
    rw [getZ_mem nd hp]; exact h p hp
  have b := S.sum_anti r (fun x u => (C.b x u : ℝ) * xc c0 ⟪Y (σ x), Y (σ u)⟫) (fun x u ne => by rw [bs x u ne, real_inner_comm]; push_cast; ring)
  rw [b, e] at a
  push_cast at a room
  linarith

end Tammes
