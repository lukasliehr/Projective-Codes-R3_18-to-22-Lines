import Lines.ForbidLen

/-! # The multipliers of a row: paths between antipodes and complete stars -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas Star Lines.Gen
variable {N n : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {p : Pat} {ψ : ℕ → Fin N} {r : Row}

/-! ### The corners at one vertex -/
/-- the corners at the vertex `v` -/
def cs (p : Pat) (ψ : ℕ → Fin N) (v : Fin N) : Finset ((Fin p.faces.length × Bool) × Fin 3) := univ.filter fun e => tr p ψ e.1 e.2 = v
/-- the neighbour before `v` in the triangle -/
def pv (p : Pat) (ψ : ℕ → Fin N) (e : (Fin p.faces.length × Bool) × Fin 3) : Fin N := tr p ψ e.1 (e.2 + 2)

theorem j3 (j : Fin 3) : j + 2 + 1 = j := by fin_cases j <;> rfl
theorem j4 (j : Fin 3) : j + 1 + 1 = j + 2 := by fin_cases j <;> rfl
theorem pv_inj (E : Embeds T τ p ψ) (F : Fine p.faces n) (v : Fin N) : Set.InjOn (pv p ψ) (cs p ψ v : Set _) := by
  intro a ha b hb h
  have ha : tr p ψ a.1 a.2 = v := (mem_filter.mp (mem_coe.mp ha)).2
  have hb : tr p ψ b.1 b.2 = v := (mem_filter.mp (mem_coe.mp hb)).2
  have := dart_inj E F (a₁ := (a.1, a.2 + 2)) (a₂ := (b.1, b.2 + 2)) (Prod.ext h (by
    show tr p ψ a.1 (a.2 + 2 + 1) = tr p ψ b.1 (b.2 + 2 + 1)
    rw [j3, j3, ha, hb]))
  have h1 := congrArg Prod.fst this
  have h2 := congrArg Prod.snd this
  dsimp only at h1 h2
  exact Prod.ext h1 (by rw [← j3 a.2, h2, j3])
theorem pv_nbr (E : Embeds T τ p ψ) (H : IsHullA τ T c Y R g) (v : Fin N) : (cs p ψ v).image (pv p ψ) ⊆ T.nbr v := by
  intro u hu
  obtain ⟨e, he, rfl⟩ := mem_image.mp hu
  have he : tr p ψ e.1 e.2 = v := (mem_filter.mp he).2
  rw [← he, mem_nbr]
  exact H.reg.rev (tri_all (tr_tri E H.map H.reg) e.1 e.2).yx
theorem pv_card (E : Embeds T τ p ψ) (F : Fine p.faces n) {x : ℕ} (hx : Lab p x) : ((cs p ψ (ψ x)).image (pv p ψ)).card = nc p.faces (x / 2) ∧ (cs p ψ (ψ x)).card = nc p.faces (x / 2) := by
  have : (cs p ψ (ψ x)).card = nc p.faces (x / 2) := by
    rw [cs, card_filter, ← count_lab]
    exact sum_congr rfl fun e _ => by
      have : tr p ψ e.1 e.2 = ψ x ↔ lab p.faces e.1 e.2 = x := ⟨fun h => E.inj _ _ (lab_mem _ _) hx h, fun h => by unfold tr; rw [h]⟩
      simp only [this]
  exact ⟨by rw [card_image_of_injOn (pv_inj E F _), this], this⟩

/-- the vertices of the triangles -/
theorem lab_of {i : ℕ} (h : 1 ≤ nc p.faces i) : Lab p (2 * i) ∧ Lab p (2 * i + 1) := by
  rw [nc, countP_sum, sum_crns] at h
  obtain ⟨a, ha⟩ : ∃ a, ∃ j, cr p.faces a j / 2 = i := by
    by_contra no
    push_neg at no
    exact absurd (h.trans_eq (sum_eq_zero fun a _ => sum_eq_zero fun j _ => if_neg fun k => no a j (Nat.beq_eq.mp k))) (by norm_num)
  obtain ⟨j, hj⟩ := ha
  have l1 : Lab p (cr p.faces a j) := lab_mem (a, false) j
  have l2 := lab_anti l1
  have e := anti_eq (cr p.faces a j)
  rcases Nat.mod_two_eq_zero_or_one (cr p.faces a j) with q | q
  · rw [show 2 * i = cr p.faces a j by omega, show cr p.faces a j + 1 = anti (cr p.faces a j) by omega]; exact ⟨l1, l2⟩
  · rw [show 2 * i + 1 = cr p.faces a j by omega, show 2 * i = anti (cr p.faces a j) by omega]; exact ⟨l2, l1⟩

theorem sum_filt {α : Type*} (P : α → Bool) (f : α → ℝ) : ∀ l : List α, ((l.filter P).map f).sum = (l.map fun q => if P q = true then f q else 0).sum
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← sum_filt P f l]
    split_ifs <;> simp

/-- **A complete star** -/
theorem star_pay {pr : Rows.Sparse.Prices} (E : Embeds T τ p ψ) (F : Fine p.faces n) (H : IsHullA τ T c Y R g) (B : Rows.Sparse.Bounds pr T c Y) {i d : ℕ} (d1 : 1 ≤ d) (hd : nc p.faces i = d)
    (dv : (T.nbr (ψ (2 * i))).card = d) (pos : 0 < pr.star d) : (pr.star d : ℝ) ≤ 1000000 * ((star p.faces i d).map (xc c Y ψ)).sum := by
  have lx := (lab_of (hd ▸ d1)).1
  have b := B.star (ψ (2 * i))
  dsimp only at b
  rw [dv] at b
  refine (b pos).trans_eq ?_
  congr 1
  have full : (cs p ψ (ψ (2 * i))).image (pv p ψ) = T.nbr (ψ (2 * i)) :=
    eq_of_subset_of_card_le (pv_nbr E H _) (by rw [dv, (pv_card E F lx).1, show 2 * i / 2 = i by omega, hd])
  rw [← full, sum_image (pv_inj E F _), cs, sum_filter, star]
  rw [List.map_map, sum_filt, sum_crns, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  -- the value at one corner
  have val (s : Bool) (j : Fin 3) (h : tr p ψ (a, s) j = ψ (2 * i)) : (if d ≤ 5 then Rows.ex c Y (T.turn (pv p ψ ((a, s), j)) (ψ (2 * i))) (pv p ψ ((a, s), j)) else Rows.ex c Y (ψ (2 * i)) (pv p ψ ((a, s), j))) =
      if d ≤ 5 then Rows.ex c Y (tr p ψ (a, s) (j + 1)) (tr p ψ (a, s) (j + 2)) else Rows.ex c Y (tr p ψ (a, s) j) (tr p ψ (a, s) (j + 2)) := by
    have t := (tri_all (tr_tri E H.map H.reg) (a, s) j).rot.rot.a.next
    rw [show T.turn (pv p ψ ((a, s), j)) (ψ (2 * i)) = tr p ψ (a, s) (j + 1) by rw [← h]; exact t, h]; rfl
  have lt (s : Bool) (j : Fin 3) := (F.lab_rng (a, s) j).1
  have xk (s : Bool) (j k : Fin 3) : xc c Y ψ (key (code (lab p.faces (a, s) j) (lab p.faces (a, s) k))) = Rows.ex c Y (tr p ψ (a, s) j) (tr p ψ (a, s) k) :=
    ex_key E H.anti (lab_mem _ _) (lab_mem _ _) (lt s j) (lt s k)
  have xk' (j k : Fin 3) : xc c Y ψ (key (code (cr p.faces a j) (cr p.faces a k))) = Rows.ex c Y (tr p ψ (a, false) j) (tr p ψ (a, false) k) := xk false j k
  have an (k : Fin 3) : tr p ψ (a, true) k = τ (tr p ψ (a, false) (sg k + 1)) := by
    unfold tr; rw [(lab_true a k).1]; exact E.anti _ (lab_mem (a, false) _)
  have eqv (s : Bool) (j : Fin 3) : tr p ψ (a, s) j = ψ (2 * i) ↔ lab p.faces (a, s) j = 2 * i := ⟨fun h => E.inj _ _ (lab_mem _ _) lx h, fun h => by unfold tr; rw [h]⟩
  set A : Fin 3 → ℝ := fun j => if d ≤ 5 then Rows.ex c Y (tr p ψ (a, false) (j + 1)) (tr p ψ (a, false) (j + 2)) else Rows.ex c Y (tr p ψ (a, false) j) (tr p ψ (a, false) (j + 2)) with hA
  set B : Fin 3 → ℝ := fun j => if d ≤ 5 then Rows.ex c Y (tr p ψ (a, false) (j + 1)) (tr p ψ (a, false) (j + 2)) else Rows.ex c Y (tr p ψ (a, false) j) (tr p ψ (a, false) (j + 1)) with hB
  have right (j : Fin 3) : (if Nat.beq (Nat.div (cr p.faces a j) 2) i = true then xc c Y ψ (bif Nat.ble d 5 then key (code (cr p.faces a (j + 1)) (cr p.faces a (j + 2)))
      else bif Nat.beq (Nat.land (cr p.faces a j) 1) 0 then key (code (cr p.faces a (j + 2)) (cr p.faces a j)) else key (code (cr p.faces a j) (cr p.faces a (j + 1)))) else 0) =
      (if cr p.faces a j = 2 * i + 1 then B j else 0) + if cr p.faces a j = 2 * i then A j else 0 := by
    have dv : Nat.div (cr p.faces a j) 2 = cr p.faces a j / 2 := rfl
    have ld : Nat.land (cr p.faces a j) 1 = cr p.faces a j % 2 := Nat.and_one_is_mod _
    simp only [Nat.beq_eq, dv, ld]
    by_cases h : cr p.faces a j / 2 = i
    · rw [if_pos h]
      by_cases h5 : d ≤ 5
      · rw [Nat.ble_eq.mpr h5, cond_true, xk', hA, hB]
        simp only [if_pos h5]
        split_ifs <;> first | omega | simp
      · rw [show Nat.ble d 5 = false by rw [Bool.eq_false_iff]; exact fun k => h5 (Nat.ble_eq.mp k), cond_false, hA, hB]
        simp only [if_neg h5]
        rcases Nat.mod_two_eq_zero_or_one (cr p.faces a j) with q | q
        · rw [q, if_neg (by omega), if_pos (by omega), show Nat.beq 0 0 = true from rfl, cond_true, xk', ex_comm, zero_add]
        · rw [q, if_pos (by omega), if_neg (by omega), show Nat.beq 1 0 = false from rfl, cond_false, xk', add_zero]
    · rw [if_neg h, if_neg (by omega), if_neg (by omega), add_zero]
  refine Eq.trans ?_ (sum_congr rfl fun j _ => right j).symm
  rw [sum_add_distrib, ← Equiv.sum_comp (sgE.trans (Equiv.addRight 1)) fun j => if cr p.faces a j = 2 * i + 1 then B j else 0]
  have l1 : ∀ x, (anti x = 2 * i ↔ x = 2 * i + 1) := fun x => by have := anti_eq x; omega
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    show _ = if cr p.faces a (sg j + 1) = 2 * i + 1 then B (sg j + 1) else 0
    by_cases h : cr p.faces a (sg j + 1) = 2 * i + 1
    · have h' : tr p ψ (a, true) j = ψ (2 * i) := (eqv true j).mpr (by rw [(lab_true a j).1]; exact (l1 _).mpr h)
      rw [if_pos h, if_pos h', val true j h', hB]
      dsimp only
      rw [an, an, an, ex_anti H.anti, ex_anti H.anti, show sg (j + 1) + 1 = sg j + 1 + 2 by fin_cases j <;> rfl, show sg (j + 2) + 1 = sg j + 1 + 1 by fin_cases j <;> rfl]
      split_ifs
      · rw [ex_comm]
      · rfl
    · rw [if_neg h, if_neg fun k => h ((l1 _).mp (by rw [← (lab_true a j).1]; exact (eqv true j).mp k))]
  · refine sum_congr rfl fun j _ => ?_
    by_cases h : cr p.faces a j = 2 * i
    · have h' : tr p ψ (a, false) j = ψ (2 * i) := (eqv false j).mpr h
      rw [if_pos h, if_pos h', val false j h']
    · rw [if_neg h, if_neg fun k => h ((eqv false j).mp k)]

/-! ### Paths -/
theorem code_swap {x y : ℕ} (hx : x < 64) (hy : y < 64) (h : x / 2 ≠ y / 2) : code x y ^^^ 65 = code y x := by
  have a := anti_lt hx
  have b := anti_lt hy
  rw [code_eq, code_eq]
  split_ifs
  · omega
  · exact xor65 hy
  · rw [xor65 a, anti_anti, anti_anti]
  · omega
/-- a key of the table is an edge -/
theorem edge_of (E : Embeds T τ p ψ) (F : Fine p.faces n) (H : IsHullA τ T c Y R g) {a b k : ℕ} (ha : a < 64) (hb : b < 64) (hk : key (code a b) = k) (seen : k ∈ codes p.faces ∨ k ^^^ 65 ∈ codes p.faces) :
    Lab p a ∧ Lab p b ∧ T.edge (ψ a) (ψ b) := by
  have s : code a b ∈ codes p.faces ∨ code a b ^^^ 65 ∈ codes p.faces := by
    rcases of_key (code a b) with h | h <;> rw [hk] at h
    · rw [h]; exact seen
    · rw [h, xor_xor65]; exact seen.symm
  have get {k : ℕ} (hk : k ∈ codes p.faces) : ∃ x y, k = code x y ∧ x < 64 ∧ y < 64 ∧ x / 2 ≠ y / 2 ∧ Lab p x ∧ Lab p y ∧ T.edge (ψ x) (ψ y) := by
    unfold codes at hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
    obtain ⟨i, j, rfl⟩ := mem_crns.mp hq
    exact ⟨_, _, rfl, (F.rng i j).1, (F.rng i (j + 1)).1, (F.rng i j).2.2, lab_mem (i, false) j, lab_mem (i, false) (j + 1), (tri_all (tr_tri E H.map H.reg) (i, false) j).a.edge⟩
  have fin {x y : ℕ} (lx : x < 64) (ly : y < 64) (hx : Lab p x) (hy : Lab p y) (e : T.edge (ψ x) (ψ y)) (h : code a b = code x y) : Lab p a ∧ Lab p b ∧ T.edge (ψ a) (ψ b) := by
    rcases code_inj ha hb lx ly h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy, e⟩
    · refine ⟨lab_anti hy, lab_anti hx, ?_⟩
      rw [E.anti _ hy, E.anti _ hx]; exact H.map.edge (H.reg.rev e)
  rcases s with h | h
  · obtain ⟨x, y, h, lx, ly, -, hx, hy, e⟩ := get h
    exact fin lx ly hx hy e h
  · obtain ⟨x, y, h, lx, ly, ne, hx, hy, e⟩ := get h
    exact fin ly lx hy hx (H.reg.rev e) (by rw [← code_swap lx ly ne, ← h, xor_xor65])

theorem walk (E : Embeds T τ p ψ) (F : Fine p.faces n) (H : IsHullA τ T c Y R g) : ∀ (l : List ℕ) (a : ℕ), a < 64 → (∀ b ∈ l, b < 64) → (∀ k ∈ steps a l, k ∈ codes p.faces ∨ k ^^^ 65 ∈ codes p.faces) →
    Lines.Path T.edge (ψ a) (l.map ψ) ∧ ((steps a l).map (xc c Y ψ)).sum = pathSum (Rows.ex c Y) (ψ a) (l.map ψ)
  | [], _, _, _, _ => ⟨trivial, rfl⟩
  | b :: l, a, ha, hl, h => by
    have hb := hl b List.mem_cons_self
    obtain ⟨la, lb, e⟩ := edge_of E F H ha hb rfl (h _ List.mem_cons_self)
    obtain ⟨i1, i2⟩ := walk E F H l b hb (fun x hx => hl x (List.mem_cons_of_mem _ hx)) fun k hk => h k (List.mem_cons_of_mem _ hk)
    refine ⟨⟨e, i1⟩, ?_⟩
    show xc c Y ψ (key (code a b)) + ((steps b l).map (xc c Y ψ)).sum = Rows.ex c Y (ψ a) (ψ b) + pathSum (Rows.ex c Y) (ψ b) (l.map ψ)
    rw [i2, ex_key E H.anti la lb ha hb]

theorem path_pay {pr : Rows.Sparse.Prices} (E : Embeds T τ p ψ) (F : Fine p.faces n) (H : IsHullA τ T c Y R g) (sep : Sep c Y) (h0 : 0 ≤ c) (hc : c < 1) (h2 : 1 ≤ 2 * c ^ 2) (B : Rows.Sparse.Bounds pr T c Y)
    {a : ℕ} {l : List ℕ} (ha : a < 64) (hl : ∀ b ∈ l, b < 64) (len : 2 ≤ l.length) (last : l.getLastD a = anti a) (pos : 0 < pr.path l.length)
    (h : ∀ k ∈ steps a l, k ∈ codes p.faces ∨ k ^^^ 65 ∈ codes p.faces) : (pr.path l.length : ℝ) ≤ 1000000 * ((steps a l).map (xc c Y ψ)).sum := by
  obtain ⟨w1, w2⟩ := walk E F H l a ha hl h
  have la : Lab p a := by
    cases l with
    | nil => simp at len
    | cons b l => exact (edge_of E F H ha (hl b List.mem_cons_self) rfl (h _ List.mem_cons_self)).1
  have en : (l.map ψ).getLastD (ψ a) = τ (ψ a) := by rw [List.getLastD_map, last, E.anti _ la]
  have q := H.path_x hc (H.path_prod sep.1 h0 h2 w1 en (by simpa using len))
  have w := B.path l.length pos
  simp only [List.length_map] at q
  rw [w2]
  exact w.trans (mul_le_mul_of_nonneg_left q (by norm_num))

end Lines.Forbid
end
