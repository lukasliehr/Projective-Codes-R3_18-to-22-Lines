import Lines.GeoAnti
import Tammes.GeoCount

/-! # The quotient of the hull by the antipodal map: neighbours, degrees, sums over pairs

`H : IsHullA τ T c0 Y R g`. A set of representatives is a map `r : Fin n → Fin N`, `N = n + n`, such that every label is `r i` or `τ (r i)` (for `τ = tau h`: `rep h i = i`). -/

set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Lines
open Tammes Hull27 Hull27.Atlas
variable {n N : ℕ}

/-! ## Antipodal labels -/
namespace Anti
variable {τ : Equiv.Perm (Fin N)} {Y : Fin N → V} (an : Anti τ Y)
include an

theorem prod (x u : Fin N) : ⟪Y (τ x), Y (τ u)⟫ = ⟪Y x, Y u⟫ := by rw [an.neg, an.neg, inner_neg_neg]
theorem prod_right (x u : Fin N) : ⟪Y x, Y (τ u)⟫ = -⟪Y x, Y u⟫ := by rw [an.neg, inner_neg_right]
theorem len_eq (x u : Fin N) : len Y (τ x) (τ u) = len Y x u := by unfold len; rw [an.prod]
theorem apply_eq_iff {x u : Fin N} : τ x = u ↔ x = τ u := ⟨fun e => by rw [← e, an.inv], fun e => by rw [e, an.inv]⟩

/-- `n` labels of which every label is one or the antipode of one: a bijection of two copies with all labels -/
theorem reps_bijective (h : N = n + n) (r : Fin n → Fin N) (cov : ∀ k, ∃ i, k = r i ∨ k = τ (r i)) :
    Function.Bijective (Sum.elim r fun i => τ (r i) : Fin n ⊕ Fin n → Fin N) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun k => ?_, by simp [h]⟩
  obtain ⟨i, e | e⟩ := cov k
  · exact ⟨Sum.inl i, e.symm⟩
  · exact ⟨Sum.inr i, e.symm⟩

/-- a sum over all labels is a sum over the representatives and their antipodes -/
theorem sum_reps (h : N = n + n) (r : Fin n → Fin N) (cov : ∀ k, ∃ i, k = r i ∨ k = τ (r i)) {M : Type*} [AddCommMonoid M] (f : Fin N → M) :
    ∑ k, f k = ∑ i, (f (r i) + f (τ (r i))) := by
  rw [← (Equiv.ofBijective _ (an.reps_bijective h r cov)).sum_comp f, Fintype.sum_sum_type, sum_add_distrib]
  rfl

/-- **an invariant sum over all labels is twice the sum over the representatives** -/
theorem sum_two (h : N = n + n) (r : Fin n → Fin N) (cov : ∀ k, ∃ i, k = r i ∨ k = τ (r i)) {M : Type*} [AddCommMonoid M] (f : Fin N → M)
    (inv : ∀ k, f (τ k) = f k) : ∑ k, f k = 2 • ∑ i, f (r i) := by
  rw [an.sum_reps h r cov, smul_sum]
  exact sum_congr rfl fun i _ => by rw [inv, two_nsmul]

theorem sum_two_nat (h : N = n + n) (r : Fin n → Fin N) (cov : ∀ k, ∃ i, k = r i ∨ k = τ (r i)) (f : Fin N → ℕ) (inv : ∀ k, f (τ k) = f k) :
    ∑ k, f k = 2 * ∑ i, f (r i) := (an.sum_two h r cov f inv).trans (smul_eq_mul ..)

theorem sum_two_real (h : N = n + n) (r : Fin n → Fin N) (cov : ∀ k, ∃ i, k = r i ∨ k = τ (r i)) (f : Fin N → ℝ) (inv : ∀ k, f (τ k) = f k) :
    ∑ k, f k = 2 * ∑ i, f (r i) := by rw [an.sum_two h r cov f inv, nsmul_eq_mul]; norm_num

/-- if the slacks of all vertices together cost at most `B`, the least slack of each pair costs at most half of `B` on the representatives (no invariance needed) -/
theorem half_budget (h : N = n + n) (r : Fin n → Fin N) (cov : ∀ k, ∃ i, k = r i ∨ k = τ (r i)) (s : Fin N → ℕ) {B : ℕ} (b : ∑ k, s k ≤ B) :
    ∑ i, min (s (r i)) (s (τ (r i))) ≤ B / 2 := by
  rw [Nat.le_div_iff_mul_le (by decide), mul_comm, mul_sum]
  refine le_trans (sum_le_sum fun i _ => ?_) ((an.sum_reps h r cov s).symm.le.trans b)
  omega

end Anti

/-- the representatives `0, ..., n - 1` for the numbering `tau` -/
def rep (h : N = n + n) (i : Fin n) : Fin N := ⟨i, by omega⟩

theorem rep_cover (h : N = n + n) (k : Fin N) : ∃ i, k = rep h i ∨ k = tau h (rep h i) := by
  by_cases q : k.1 < n
  · exact ⟨⟨k, q⟩, Or.inl rfl⟩
  · refine ⟨⟨k - n, by omega⟩, Or.inr (Fin.ext ?_)⟩
    rw [tau_val, rep, if_pos (by show k.1 - n < n; omega)]
    show k.1 = k.1 - n + n
    omega

/-- the representatives behind a numbering `σ` that respects the antipodes -/
theorem rep_cover_comp (h : N = n + n) {τ σ : Equiv.Perm (Fin N)} (eq : ∀ k, τ (σ k) = σ (tau h k)) (k : Fin N) :
    ∃ i, k = σ (rep h i) ∨ k = τ (σ (rep h i)) := by
  obtain ⟨i, e⟩ := rep_cover h (σ.symm k)
  refine ⟨i, e.imp (fun e => ?_) fun e => ?_⟩
  · rw [← e, Equiv.apply_symm_apply]
  · rw [eq, ← e, Equiv.apply_symm_apply]

/-! ## The triangulation -/
namespace AntiMap
variable {τ : Equiv.Perm (Fin N)} {T : Atlas N} (m : AntiMap τ T) (inv : ∀ k, τ (τ k) = k)
include m inv

theorem edge_iff {x u : Fin N} : T.edge (τ x) (τ u) ↔ T.edge x u := ⟨fun e => by have := m.edge e; rwa [inv, inv] at this, m.edge⟩

theorem edge_swap {x u : Fin N} : T.edge x (τ u) ↔ T.edge (τ x) u := by rw [← m.edge_iff inv, inv]

theorem nbr (x : Fin N) : T.nbr (τ x) = (T.nbr x).image τ := by
  ext u
  rw [mem_nbr, mem_image]
  constructor
  · intro e; exact ⟨τ u, mem_nbr.mpr ((m.edge_swap inv).mpr e), inv u⟩
  · rintro ⟨w, e, rfl⟩; exact m.edge (mem_nbr.mp e)

/-- antipodal vertices have the same degree -/
theorem degree (x : Fin N) : (T.nbr (τ x)).card = (T.nbr x).card := by rw [m.nbr inv, card_image_of_injective _ τ.injective]

/-- a sum over the neighbours of the antipode -/
theorem sum_nbr {M : Type*} [AddCommMonoid M] (x : Fin N) (f : Fin N → M) : ∑ u ∈ T.nbr (τ x), f u = ∑ u ∈ T.nbr x, f (τ u) := by
  rw [m.nbr inv, sum_image fun _ _ _ _ e => τ.injective e]

/-- the face to the right of `x u`: `turn u x` -/
theorem turn_right (r : T.Regular) {x u : Fin N} (e : T.edge x u) : T.turn (τ x) (τ u) = τ (T.turn u x) := m.turn (r.rev e)

/-- faces go to faces, with the reversed order of the vertices -/
theorem tri (r : T.Regular) {x u y : Fin N} (t : T.Tri x u y) : T.Tri (τ u) (τ x) (τ y) := by
  have c := r.corner (m.edge (r.rev t.a.edge))
  rwa [m.turn t.a.edge, t.a.next] at c

theorem tri_iff (r : T.Regular) {x u y : Fin N} : T.Tri (τ u) (τ x) (τ y) ↔ T.Tri x u y :=
  ⟨fun t => by have := m.tri inv r t; rwa [inv, inv, inv] at this, m.tri inv r⟩

/-- the sum over all darts of a function that is equal on a dart and its antipode (the reversed image): twice over the darts of the quotient -/
theorem sum_darts (r : T.Regular) (h : N = n + n) {Y : Fin N → V} (an : Anti τ Y) (p : Fin n → Fin N) (cov : ∀ k, ∃ i, k = p i ∨ k = τ (p i))
    (f : Fin N → Fin N → ℝ) (hf : ∀ {x u}, T.edge x u → f (τ u) (τ x) = f x u) :
    ∑ x, ∑ u ∈ T.nbr x, f x u = ∑ i, ∑ u ∈ T.nbr (p i), (f (p i) u + f u (p i)) := by
  have rev : ∑ x, ∑ u ∈ T.nbr x, f u x = ∑ x, ∑ u ∈ T.nbr x, f x u := by
    rw [sum_comm' (t' := univ) (s' := fun u => T.nbr u) fun x u => by simp only [mem_univ, true_and, and_true, mem_nbr]; exact ⟨r.rev, r.rev⟩]
  have two := an.sum_two_real h p cov (fun x => ∑ u ∈ T.nbr x, (f x u + f u x)) fun x => by
    rw [m.sum_nbr inv]
    refine sum_congr rfl fun u hu => ?_
    rw [hf (r.rev (mem_nbr.mp hu)), hf (mem_nbr.mp hu), add_comm]
  simp only [sum_add_distrib] at two ⊢
  linarith

end AntiMap

/-! ## The hull -/
namespace IsHullA
variable {τ : Equiv.Perm (Fin N)} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} (H : IsHullA τ T c0 Y R g)
include H

theorem reg : T.Regular := H.sphere.toRegular
theorem edge_iff {x u : Fin N} : T.edge (τ x) (τ u) ↔ T.edge x u := H.map.edge_iff H.anti.inv
theorem edge_swap {x u : Fin N} : T.edge x (τ u) ↔ T.edge (τ x) u := H.map.edge_swap H.anti.inv
theorem degree (x : Fin N) : (T.nbr (τ x)).card = (T.nbr x).card := H.map.degree H.anti.inv x
theorem tri {x u y : Fin N} (t : T.Tri x u y) : T.Tri (τ u) (τ x) (τ y) := H.map.tri H.anti.inv H.reg t

/-- `x` is not adjacent to its antipode -/
theorem not_tau (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) (x : Fin N) : ¬ T.edge x (τ x) := fun e => by
  have a := H.prod_lo h0 e
  rw [H.anti.prod_right, real_inner_self_eq_norm_sq] at a
  linarith [sq_nonneg ‖Y x‖]

/-- **no vertex is adjacent to both points of a pair**: the quotient has no double edges -/
theorem not_both (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) {x u : Fin N} (e : T.edge x u) : ¬ T.edge x (τ u) := fun f => by
  have a := H.prod_lo h0 e
  have b := H.prod_lo h0 f
  rw [H.anti.prod_right] at b
  linarith

/-- the third vertex of a face at `x u` is not `τ x` or `τ u` -/
theorem turn_ne (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) {x u : Fin N} (e : T.edge x u) : T.turn x u ≠ τ x ∧ T.turn x u ≠ τ u :=
  ⟨fun q => H.not_tau h0 h1 x (by rw [← q]; exact H.reg.rev (H.reg.corner e).c.edge), fun q => H.not_tau h0 h1 u (by rw [← q]; exact (H.reg.corner e).b.edge)⟩

/-- a vertex with its neighbours, and the antipodes of these labels, are disjoint -/
theorem star_disjoint (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) (x : Fin N) : Disjoint (insert x (T.nbr x)) (insert (τ x) (T.nbr (τ x))) := by
  rw [disjoint_left]
  intro k a b
  rw [mem_insert, mem_nbr] at a b
  rcases a with rfl | a <;> rcases b with b | b
  · exact H.anti.ne _ b.symm
  · exact H.not_tau h0 h1 _ (H.reg.rev b)
  · exact H.not_tau h0 h1 _ (by rw [← b]; exact a)
  · exact H.not_both h0 h1 (H.reg.rev a) (H.reg.rev b)

/-- hence a degree is at most `n - 1` -/
theorem degree_lt (h : N = n + n) (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) (x : Fin N) : (T.nbr x).card + 1 ≤ n := by
  have a := card_le_card (subset_univ (insert x (T.nbr x) ∪ insert (τ x) (T.nbr (τ x))))
  rw [card_union_of_disjoint (H.star_disjoint h0 h1 x), card_insert_of_notMem fun e => H.reg.ne (mem_nbr.mp e) rfl,
    card_insert_of_notMem fun e => H.reg.ne (mem_nbr.mp e) rfl, H.degree, card_univ, Fintype.card_fin] at a
  omega

/-- the degrees of the representatives: `6 n - 6` -/
theorem degree_sum (h : N = n + n) (p : Fin n → Fin N) (cov : ∀ k, ∃ i, k = p i ∨ k = τ (p i)) : ∑ i, (T.nbr (p i)).card + 6 = 6 * n := by
  have a := H.degsum
  rw [H.anti.sum_two_nat h p cov (fun v => (T.nbr v).card) H.degree] at a
  omega

/-- all darts: twice the darts of the quotient -/
theorem sum_darts (h : N = n + n) (p : Fin n → Fin N) (cov : ∀ k, ∃ i, k = p i ∨ k = τ (p i))
    (f : Fin N → Fin N → ℝ) (hf : ∀ {x u}, T.edge x u → f (τ u) (τ x) = f x u) :
    ∑ x, ∑ u ∈ T.nbr x, f x u = ∑ i, ∑ u ∈ T.nbr (p i), (f (p i) u + f u (p i)) := H.map.sum_darts H.anti.inv H.reg h H.anti p cov f hf

end IsHullA
end Lines
