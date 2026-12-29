import Lines.ForbidSheet
import Lines.PriceCls
import Lines.GeoPair

/-! # The degrees of a class and the vertices of a small map -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas Star Lines.Gen
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {p : Pat} {ψ : ℕ → Fin N}

/-- the vertices have the degrees `ds` (pairs: degree, number of lines) -/
structure Cls (T : Atlas N) (ds : List (ℕ × ℕ)) : Prop where
  mem : ∀ v, ∃ q, ((T.nbr v).card, q) ∈ ds
  num : ∀ e ∈ ds, (univ.filter fun v => (T.nbr v).card = e.1).card = 2 * e.2
  nd : (ds.map Prod.fst).Nodup

/-- the pairs of a list `l` as in `Deg` -/
def pairs (lo : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | q :: l => if q = 0 then pairs (lo + 1) l else (lo, q) :: pairs (lo + 1) l
theorem mem_pairs {l : List ℕ} : ∀ {lo : ℕ} {e : ℕ × ℕ}, e ∈ pairs lo l ↔ ∃ j < l.length, e = (lo + j, l.getD j 0) ∧ l.getD j 0 ≠ 0 := by
  induction l with
  | nil => intro lo e; simp [pairs]
  | cons q l ih =>
    intro lo e
    have step : e ∈ pairs lo (q :: l) ↔ (e = (lo, q) ∧ q ≠ 0) ∨ e ∈ pairs (lo + 1) l := by
      rw [show pairs lo (q :: l) = if q = 0 then pairs (lo + 1) l else (lo, q) :: pairs (lo + 1) l from rfl]
      split_ifs with h
      · simp [h]
      · simp [h]
    rw [step, ih]
    constructor
    · rintro (⟨h, q0⟩ | ⟨j, hj, h, h0⟩)
      · exact ⟨0, by simp, by simpa using h, by simpa using q0⟩
      · exact ⟨j + 1, by simpa using hj, by rw [h]; simp; omega, by simpa using h0⟩
    · rintro ⟨j, hj, h, h0⟩
      cases j with
      | zero => exact .inl ⟨by simpa using h, by simpa using h0⟩
      | succ j => exact .inr ⟨j, by simpa using hj, by rw [h]; simp; omega, by simpa using h0⟩
theorem pairs_nd (l : List ℕ) : ∀ lo, ((pairs lo l).map Prod.fst).Nodup := by
  induction l with
  | nil => intro lo; simp [pairs]
  | cons q l ih =>
    intro lo
    rw [show pairs lo (q :: l) = if q = 0 then pairs (lo + 1) l else (lo, q) :: pairs (lo + 1) l from rfl]
    split_ifs with h
    · exact ih _
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun k => ?_, ih _⟩
      obtain ⟨e, he, h1⟩ := List.mem_map.mp k
      obtain ⟨j, -, rfl, -⟩ := mem_pairs.mp he
      dsimp only at h1; omega

theorem Cls.of {lo : ℕ} {l : List ℕ} (D : Price.Deg T lo l) : Cls T (pairs lo l) where
  mem v := by
    obtain ⟨h1, h2⟩ := D.bd v
    have k := D.num ((T.nbr v).card - lo) (by omega)
    rw [show lo + ((T.nbr v).card - lo) = (T.nbr v).card by omega] at k
    have pos : 0 < (univ.filter fun u => (T.nbr u).card = (T.nbr v).card).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact ⟨_, mem_pairs.mpr ⟨(T.nbr v).card - lo, by omega, by rw [show lo + ((T.nbr v).card - lo) = (T.nbr v).card by omega], by omega⟩⟩
  num e he := by
    obtain ⟨j, hj, rfl, -⟩ := mem_pairs.mp he
    exact D.num j hj
  nd := pairs_nd l lo

variable {ds : List (ℕ × ℕ)}
theorem Cls.sum (C : Cls T ds) (f : ℕ → ℝ) : ∑ v, f (T.nbr v).card = (ds.map fun e => 2 * (e.2 : ℝ) * f e.1).sum := by
  have h1 : ∑ v, f (T.nbr v).card = ∑ d ∈ (ds.map Prod.fst).toFinset, ∑ v ∈ univ.filter (fun v => (T.nbr v).card = d), f (T.nbr v).card :=
    (sum_fiberwise_of_maps_to (fun v _ => List.mem_toFinset.mpr (by obtain ⟨q, hq⟩ := C.mem v; exact List.mem_map.mpr ⟨_, hq, rfl⟩)) _).symm
  have h2 (d : ℕ) : ∑ v ∈ univ.filter (fun v => (T.nbr v).card = d), f (T.nbr v).card = ((univ.filter fun v => (T.nbr v).card = d).card : ℝ) * f d := by
    rw [sum_congr rfl (g := fun _ => f d) fun v hv => by rw [(mem_filter.mp hv).2], sum_const, nsmul_eq_mul]
  rw [h1, List.sum_toFinset _ C.nd, List.map_map]
  congr 1
  refine List.map_congr_left fun e he => ?_
  show ∑ v ∈ univ.filter (fun v => (T.nbr v).card = e.1), _ = _
  rw [h2, C.num e he]; push_cast; ring

/-- at most `q` of the vertices of a closed star have the same degree `d` -/
theorem closed_count (H : IsHullA τ T c Y R g) (h0 : 0 ≤ c) (h2 : 1 ≤ 2 * c ^ 2) (C : Cls T ds) {d q : ℕ} (dq : (d, q) ∈ ds) (x : Fin N) {s : Finset (Fin N)} (sub : s ⊆ insert x (T.nbr x))
    (mono : ∀ y ∈ s, (T.nbr y).card = d) : s.card ≤ q := by
  have dis : Disjoint s (s.image τ) := disjoint_left.mpr fun y hy ht => by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    apply disjoint_left.mp (H.star_disjoint h0 h2 x) (sub hy)
    rcases mem_insert.mp (sub hz) with rfl | hz
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_nbr.mpr (H.map.edge (mem_nbr.mp hz)))
  have k := card_le_card (show s ∪ s.image τ ⊆ univ.filter (fun y => (T.nbr y).card = d) from fun y hy => by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hy with hs | ha
    · exact mono _ hs
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
      rw [H.degree, mono _ hz])
  rw [card_union_of_disjoint dis, card_image_of_injective _ τ.injective, C.num _ dq] at k
  dsimp only at k; omega

theorem fits_of (H : IsHullA τ T c Y R g) (h0 : 0 ≤ c) (h2 : 1 ≤ 2 * c ^ 2) (C : Cls T ds) {x u y : Fin N} (t : T.Tri x u y) {a b e : Cl} (ha : (a.d, a.q) ∈ ds) (hb : (b.d, b.q) ∈ ds) (he : (e.d, e.q) ∈ ds)
    (da : (T.nbr x).card = a.d) (db : (T.nbr u).card = b.d) (de : (T.nbr y).card = e.d) : fits a b e = true := by
  have sub : ({x, u, y} : Finset (Fin N)) ⊆ insert x (T.nbr x) := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_nbr.mpr t.xu)
    · exact mem_insert_of_mem (mem_nbr.mpr (H.reg.rev t.yx))
  have n1 := H.reg.ne t.xu
  have n2 := H.reg.ne t.yx
  have n3 := H.reg.ne t.uy
  have key {d q : ℕ} (dq : (d, q) ∈ ds) : (if a.d = d then 1 else 0) + ((if b.d = d then 1 else 0) + if e.d = d then 1 else 0) ≤ q := by
    have k := closed_count H h0 h2 C dq x ((filter_subset (fun v => (T.nbr v).card = d) _).trans sub) fun _ hv => (mem_filter.mp hv).2
    rw [card_filter, sum_insert (by simpa using And.intro n1 n2.symm), sum_insert (by simpa using n3), sum_singleton, da, db, de] at k
    exact k
  have ka := key ha
  have kb := key hb
  have ke := key he
  have q (i j : Cl) : (bif Nat.beq i.d j.d then 1 else 0) = if i.d = j.d then 1 else 0 := by
    by_cases h : i.d = j.d
    · rw [if_pos h, Nat.beq_eq.mpr h]; rfl
    · rw [if_neg h, show Nat.beq i.d j.d = false by rw [Bool.eq_false_iff]; exact fun k => h (Nat.beq_eq.mp k)]; rfl
  unfold fits
  simp only [q, Bool.and_eq_true, Nat.ble_eq]
  rw [if_pos rfl] at ka
  rw [if_pos (rfl : b.d = b.d)] at kb
  rw [if_pos (rfl : e.d = e.d)] at ke
  have s1 : (if b.d = a.d then 1 else 0) = if a.d = b.d then 1 else 0 := by simp only [eq_comm]
  have s2 : (if e.d = a.d then 1 else 0) = if a.d = e.d then 1 else 0 := by simp only [eq_comm]
  have s3 : (if e.d = b.d then 1 else 0) = if b.d = e.d then 1 else 0 := by simp only [eq_comm]
  rw [s1, s2] at ka
  rw [s3] at kb
  rw [s1, s2, s3]
  refine ⟨?_, ?_, ?_⟩ <;> omega

end Lines.Forbid
end
