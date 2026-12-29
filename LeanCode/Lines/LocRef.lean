import Lines.Loc

/-! # The reference configuration of a case, and the two facts that follow from its table

`RefL h T C lo hi c X`: the `n` unit vectors `X` agree with the table `T` (integers, unit `10⁻¹²`, the points and their antipodes) up to `10⁻¹¹`, `lo ≤ 10¹⁵ c ≤ hi`, and the inner products
of the pairs `C` of labels are exactly `c`.
`RefL.unique`: local uniqueness from the three kernel checks. `RefL.sep`, `RefL.pairs`: all other coherences are smaller than `c`. -/

noncomputable section
namespace Lines
open Tammes Tammes.Loc.K Lines.LocK
open scoped RealInnerProductSpace

variable {n N : ℕ}

structure RefL (h : N = n + n) (T : List (List Int)) (C : List (ℕ × ℕ)) (lo hi : ℕ) (c : ℝ) (X : Fin n → V) : Prop where
  lo : (lo : ℝ) / 10 ^ 15 ≤ c
  hi : c ≤ (hi : ℝ) / 10 ^ 15
  sph : OnSphere X
  near : NearT T (lift h X)
  con : ∀ i j : Fin N, ((i : ℕ), (j : ℕ)) ∈ C → ⟪lift h X i, lift h X j⟫ = c

/-- the inner products of the table -/
def prodT (T : List (List Int)) (i j : Fin N) : ℝ := (gr T i j : ℝ) / 10 ^ 24

/-- the pairs of `C` consist of different labels -/
def difOk (C : List (ℕ × ℕ)) : Bool := C.all fun e => !Nat.beq e.1 e.2

/-- **Local uniqueness of the reference from the checks.** -/
theorem RefL.unique {h : N = n + n} {D : Inst} {A : List N3} {lo hi : ℕ} {c : ℝ} {X : Fin n → V} (r : RefL h D.T D.C lo hi c X)
    (h1 : D.ok1 = true) (h2 : ok2 n D A = true) (h3 : ok3 n D A = true) (hd : difOk D.C = true)
    {E : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {del : ℝ} (hdel : del = (D.p : ℝ) / D.q) (hD : D.Dg = [] := by rfl) : SUniqueL h c X E M (prodT D.T) del :=
  unique_lines h D h1 h2 h3 hE hM (fun _ _ => rfl) hdel (by have := r.lo; have : (0:ℝ) ≤ (lo : ℝ) / 10 ^ 15 := by positivity
                                                            linarith) r.sph r.near
    (fun i j m => ⟨r.con i j m, fun e => by
      have := List.all_eq_true.mp hd _ m
      simp [e] at this⟩) hD

/-- a pair of lines is a contact -/
def conL (n : ℕ) (C : List (ℕ × ℕ)) (i j : ℕ) : Bool := has i j C || has i (j + n) C
/-- all pairs of lines outside the list have a smaller coherence; the number of contacts is `k` -/
def sepOk (n : ℕ) (T : List (List Int)) (C : List (ℕ × ℕ)) (lo k : ℕ) : Bool :=
  ((List.range n).all fun j => (List.range j).all fun i => conL n C i j || decide (|gr T i j| + 61 * 10 ^ 12 < lo * 10 ^ 9)) &&
    decide (((List.finRange n ×ˢ List.finRange n).countP fun p => decide (p.1 < p.2) && conL n C p.1 p.2) = k)

theorem RefL.pair {h : N = n + n} {T : List (List Int)} {C : List (ℕ × ℕ)} {lo hi k : ℕ} {c : ℝ} {X : Fin n → V} (r : RefL h T C lo hi c X)
    (ok : sepOk n T C lo k = true) (i j : Fin n) (ij : i < j) : (conL n C i j = true ∧ |⟪X i, X j⟫| = c) ∨ (conL n C i j = false ∧ |⟪X i, X j⟫| < c) := by
  have c0 : 0 ≤ c := le_trans (by positivity) r.lo
  have li (i : Fin n) (hi : (i : ℕ) < N) : lift h X ⟨i, hi⟩ = X i := by simp [lift]
  have la (i : Fin n) (hi : (i : ℕ) + n < N) : lift h X ⟨i + n, hi⟩ = -X i := by simp [lift]
  have hi := i.2
  have hj := j.2
  cases q : conL n C i j
  · right
    refine ⟨rfl, ?_⟩
    simp only [sepOk, Bool.and_eq_true] at ok
    have o := List.all_eq_true.mp (List.all_eq_true.mp ok.1 j (List.mem_range.mpr j.2)) i (List.mem_range.mpr ij)
    simp only [q, Bool.false_or, decide_eq_true_eq] at o
    have g := gr_sound r.near (lift_sphere h r.sph) ⟨i, by omega⟩ ⟨j, by omega⟩
    rw [li, li] at g
    have o' : |(gr T i j : ℝ)| + 61 * 10 ^ 12 < lo * 10 ^ 9 := by exact_mod_cast o
    have l := r.lo
    have g' := (abs_sub_abs_le_abs_sub _ _).trans g
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 10 ^ 24)] at g'
    have : |(gr T i j : ℝ)| / 10 ^ 24 + 61 / 10 ^ 12 < (lo : ℝ) / 10 ^ 15 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  · left
    refine ⟨rfl, ?_⟩
    have both : ∀ a b : Fin N, has a b C = true → ⟪lift h X a, lift h X b⟫ = c := fun a b m => by
      rcases has_iff.mp m with m | m
      · exact r.con a b m
      · rw [real_inner_comm]; exact r.con b a m
    unfold conL at q
    rcases Bool.or_eq_true _ _ ▸ q with q | q
    · have := both ⟨i, by omega⟩ ⟨j, by omega⟩ q
      rw [li, li] at this; rw [this, abs_of_nonneg c0]
    · have := both ⟨i, by omega⟩ ⟨j + n, by omega⟩ q
      rw [li, la, inner_neg_right] at this
      rw [← abs_neg, this, abs_of_nonneg c0]

/-- the coherence of the reference is `c` -/
theorem RefL.sep {h : N = n + n} {T : List (List Int)} {C : List (ℕ × ℕ)} {lo hi k : ℕ} {c : ℝ} {X : Fin n → V} (r : RefL h T C lo hi c X)
    (ok : sepOk n T C lo k = true) : SepL c X := by
  refine ⟨r.sph, fun i j ij => ?_⟩
  rcases lt_or_gt_of_ne ij with q | q
  · rcases r.pair ok i j q with q | q; exacts [q.2.le, q.2.le]
  · rw [real_inner_comm]; rcases r.pair ok j i q with q | q; exacts [q.2.le, q.2.le]

/-- exactly `k` pairs of lines are contacts -/
theorem RefL.contacts {h : N = n + n} {T : List (List Int)} {C : List (ℕ × ℕ)} {lo hi k : ℕ} {c : ℝ} {X : Fin n → V} (r : RefL h T C lo hi c X)
    (ok : sepOk n T C lo k = true) : {p : Fin n × Fin n | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = k := by
  have e : {p : Fin n × Fin n | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}
      = ((List.finRange n ×ˢ List.finRange n).filter fun p => decide (p.1 < p.2) && conL n C p.1 p.2).toFinset := by
    ext ⟨a, b⟩
    have m : (a, b) ∈ List.finRange n ×ˢ List.finRange n := List.pair_mem_product.mpr ⟨List.mem_finRange a, List.mem_finRange b⟩
    simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_filter, m, true_and, Bool.and_eq_true, decide_eq_true_eq]
    refine and_congr_right fun q => ?_
    rcases r.pair ok a b q with w | w
    · simp [w.1, w.2]
    · simp [w.1, w.2.ne]
  rw [e, Set.ncard_coe_finset, List.toFinset_card_of_nodup (((List.nodup_finRange n).product (List.nodup_finRange n)).filter _), ← List.countP_eq_length_filter]
  simp only [sepOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2

end Lines
#print axioms Lines.RefL.unique
#print axioms Lines.RefL.contacts
