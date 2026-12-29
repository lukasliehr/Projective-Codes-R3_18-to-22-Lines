import Lines.ForbidDart

/-! # The triangles of a small map on both sheets -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas Star Lines.Gen
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {p : Pat} {ψ : ℕ → Fin N}
variable {F : List (ℕ × ℕ × ℕ)}

/-- corner `j` of the triangle `i` -/
def cr (F : List (ℕ × ℕ × ℕ)) (i : Fin F.length) (j : Fin 3) : ℕ := ![F[i].1, F[i].2.1, F[i].2.2] j
/-- the triangles of the list and their antipodal images -/
def lab (F : List (ℕ × ℕ × ℕ)) : Fin F.length × Bool → Fin 3 → ℕ
  | (i, false) => cr F i
  | (i, true) => ![anti (cr F i 1), anti (cr F i 0), anti (cr F i 2)]
def sg : Fin 3 → Fin 3 := ![0, 2, 1]
theorem sg_sg (j : Fin 3) : sg (sg j) = j := by fin_cases j <;> rfl
theorem sg_inj : Function.Injective sg := fun a b h => by rw [← sg_sg a, h, sg_sg]
def sgE : Equiv.Perm (Fin 3) := ⟨sg, sg, sg_sg, sg_sg⟩
theorem lab_true (i : Fin F.length) (j : Fin 3) : lab F (i, true) j = anti (cr F i (sg j + 1)) ∧ lab F (i, true) (j + 1) = anti (cr F i (sg j)) := by fin_cases j <;> exact ⟨rfl, rfl⟩

/-! ### Sums over the corners -/
theorem sum_crns {M : Type*} [AddCommMonoid M] (G : ℕ × ℕ × ℕ → M) : ((crns F).map G).sum = ∑ i : Fin F.length, ∑ j : Fin 3, G (cr F i j, cr F i (j + 1), cr F i (j + 2)) := by
  have e (l : List (ℕ × ℕ × ℕ)) : ((crns l).map G).sum = (l.map fun f => G f + (G (f.2.1, f.2.2, f.1) + G (f.2.2, f.1, f.2.1))).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have : crns (a :: l) = [a, (a.2.1, a.2.2, a.1), (a.2.2, a.1, a.2.1)] ++ crns l := rfl
      rw [this, List.map_append, List.sum_append, ih]; simp [add_assoc]
  rw [e, ← Fin.sum_univ_fun_getElem]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three]
  simp only [cr, Fin.isValue, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.getElem_fin, add_assoc]

theorem mem_crns {q : ℕ × ℕ × ℕ} : q ∈ crns F ↔ ∃ i j, q = (cr F i j, cr F i (j + 1), cr F i (j + 2)) := by
  unfold crns
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨⟨n, hn⟩, 0, rfl⟩
    · exact ⟨⟨n, hn⟩, 1, rfl⟩
    · exact ⟨⟨n, hn⟩, 2, rfl⟩
  · rintro ⟨i, j, rfl⟩
    refine ⟨F[i], List.getElem_mem _, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    fin_cases j
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

theorem countP_sum {α : Type*} (P : α → Bool) (l : List α) : l.countP P = (l.map fun a => if P a = true then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.countP_cons, ih, List.map_cons, List.sum_cons, add_comm]

/-- the labels are numbers below 64, the darts are different -/
structure Fine (F : List (ℕ × ℕ × ℕ)) (n : ℕ) : Prop where
  rng : ∀ i j, cr F i j < 64 ∧ cr F i j / 2 < n ∧ cr F i j / 2 ≠ cr F i (j + 1) / 2
  nd : (codes F).Nodup
variable {n : ℕ}

theorem Fine.code_ne (H : Fine F n) {i i' : Fin F.length} {j j' : Fin 3} (h : code (cr F i j) (cr F i (j + 1)) = code (cr F i' j') (cr F i' (j' + 1))) : i = i' ∧ j = j' := by
  by_contra no
  have a := List.nodup_iff_count_le_one.mp H.nd (code (cr F i j) (cr F i (j + 1)))
  rw [List.count, codes, List.countP_map, countP_sum, sum_crns] at a
  have s : ∑ q ∈ ({(i, j), (i', j')} : Finset (Fin F.length × Fin 3)), 1 ≤ ∑ q : Fin F.length × Fin 3, if code (cr F q.1 q.2) (cr F q.1 (q.2 + 1)) = code (cr F i j) (cr F i (j + 1)) then 1 else 0 := by
    refine le_trans (sum_le_sum fun q hq => ?_) (sum_le_sum_of_subset (subset_univ _))
    rcases mem_insert.mp hq with rfl | hq
    · rw [if_pos rfl]
    · rw [mem_singleton.mp hq, if_pos h.symm]
  rw [sum_const, card_pair fun e => no (Prod.mk.inj e), Fintype.sum_prod_type] at s
  simp only [Function.comp_apply, beq_iff_eq] at a
  simp only [smul_eq_mul, mul_one] at s
  omega

theorem Fine.lab_rng (H : Fine F n) (e : Fin F.length × Bool) (j : Fin 3) : lab F e j < 64 ∧ lab F e j / 2 < n ∧ lab F e j / 2 ≠ lab F e (j + 1) / 2 := by
  obtain ⟨i, s⟩ := e
  cases s
  · exact H.rng i j
  · obtain ⟨e1, e2⟩ := lab_true i j
    have a := H.rng i (sg j)
    have b := H.rng i (sg j + 1)
    have l := anti_lt b.1
    rw [e1, e2, anti_div, anti_div]
    exact ⟨l, b.2.1, a.2.2.symm⟩

/-- the number of a dart does not depend on the sheet -/
theorem Fine.code_lab (H : Fine F n) (i : Fin F.length) (s : Bool) (j : Fin 3) :
    code (lab F (i, s) j) (lab F (i, s) (j + 1)) = code (cr F i (if s = true then sg j else j)) (cr F i ((if s = true then sg j else j) + 1)) := by
  cases s
  · rfl
  · obtain ⟨e1, e2⟩ := lab_true i j
    rw [e1, e2, if_pos rfl]
    exact code_anti (H.rng i (sg j)).2.2

theorem lab_mem (e : Fin p.faces.length × Bool) (j : Fin 3) : Lab p (lab p.faces e j) := by
  obtain ⟨i, s⟩ := e
  refine ⟨p.faces[i], List.getElem_mem _, ?_⟩
  cases s <;> fin_cases j <;> simp [lab, cr]
theorem lab_iff {x : ℕ} : Lab p x ↔ ∃ e j, lab p.faces e j = x := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hf
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(⟨n, hn⟩, false), 0, rfl⟩
    · exact ⟨(⟨n, hn⟩, false), 1, rfl⟩
    · exact ⟨(⟨n, hn⟩, false), 2, rfl⟩
    · exact ⟨(⟨n, hn⟩, true), 1, rfl⟩
    · exact ⟨(⟨n, hn⟩, true), 0, rfl⟩
    · exact ⟨(⟨n, hn⟩, true), 2, rfl⟩
  · rintro ⟨e, j, rfl⟩; exact lab_mem e j
theorem lab_anti {x : ℕ} (h : Lab p x) : Lab p (anti x) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨f, hf, ?_⟩
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [anti_anti]

/-- the triangles on the sphere -/
def tr (p : Pat) (ψ : ℕ → Fin N) (e : Fin p.faces.length × Bool) (j : Fin 3) : Fin N := ψ (lab p.faces e j)

theorem tr_tri (E : Embeds T τ p ψ) (m : AntiMap τ T) (r : T.Regular) (e : Fin p.faces.length × Bool) : T.Tri (tr p ψ e 0) (tr p ψ e 1) (tr p ψ e 2) := by
  obtain ⟨i, s⟩ := e
  have h := E.face p.faces[i] (List.getElem_mem _)
  have l (j) : Lab p (cr p.faces i j) := lab_mem (i, false) j
  cases s
  · exact h
  · show T.Tri (ψ (anti (cr p.faces i 1))) (ψ (anti (cr p.faces i 0))) (ψ (anti (cr p.faces i 2)))
    rw [E.anti _ (l 1), E.anti _ (l 0), E.anti _ (l 2)]
    have := m.turn h.a.edge
    rw [h.a.next] at this
    have e := m.edge (r.rev h.a.edge)
    have t := r.corner e
    rwa [this] at t

theorem dart_inj (E : Embeds T τ p ψ) (H : Fine p.faces n) : Function.Injective (dart (tr p ψ)) := by
  rintro ⟨⟨i, s⟩, j⟩ ⟨⟨i', s'⟩, j'⟩ h
  have e1 : lab p.faces (i, s) j = lab p.faces (i', s') j' := E.inj _ _ (lab_mem _ _) (lab_mem _ _) (congrArg Prod.fst h)
  have e2 : lab p.faces (i, s) (j + 1) = lab p.faces (i', s') (j' + 1) := E.inj _ _ (lab_mem _ _) (lab_mem _ _) (congrArg Prod.snd h)
  have k := H.code_lab i s j
  rw [e1, e2, H.code_lab i' s' j'] at k
  obtain ⟨rfl, q⟩ := H.code_ne k
  clear k
  cases s <;> cases s' <;> simp only [Bool.false_eq_true, if_true, if_false] at q
  · rw [q]
  · subst q
    rw [(lab_true i' j').1] at e1
    have := (H.rng i' (sg j')).2.2
    exact absurd (by rw [show cr p.faces i' (sg j') = _ from e1, anti_div]) this
  · subst q
    rw [(lab_true i' j).1] at e1
    have := (H.rng i' (sg j)).2.2
    exact absurd (by rw [show cr p.faces i' (sg j) = _ from e1.symm, anti_div]) this
  · rw [sg_inj q]

/-- how many corners of both sheets have the label `x` -/
theorem count_lab (x : ℕ) : ∑ e : (Fin F.length × Bool) × Fin 3, (if lab F e.1 e.2 = x then 1 else 0) = nc F (x / 2) := by
  rw [nc, countP_sum, sum_crns, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  have a : ∑ j, (if lab F (i, true) j = x then 1 else 0) = ∑ j, if cr F i j = anti x then 1 else 0 := by
    rw [← Equiv.sum_comp (sgE.trans (Equiv.addRight 1)) fun j => if cr F i j = anti x then 1 else 0]
    refine sum_congr rfl fun j _ => ?_
    rw [(lab_true i j).1]
    show _ = if cr F i (sg j + 1) = anti x then 1 else 0
    congr 1
    exact propext ⟨fun h => by rw [← h, anti_anti], fun h => by rw [h, anti_anti]⟩
  rw [a, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  show _ + (if cr F i j = x then 1 else 0) = if Nat.beq (cr F i j / 2) (x / 2) = true then 1 else 0
  simp only [Nat.beq_eq]
  have := anti_eq x
  split_ifs <;> omega

end Lines.Forbid
end
