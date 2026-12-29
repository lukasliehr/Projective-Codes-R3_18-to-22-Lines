import Tammes.GeoClique

/-! # The rim layer: known, missing and marked corners at one vertex

`K x u`: the tile on the left of the dart `x → u` is known. The corners at `u` are numbered by the neighbours `x` (corner at `u` of the tile on the left of `x → u`); the next corner is that of `turn x u`.
`Rm x u`: the tile of `x → u` is missing and that of `u → x` is known. `Mk x u`: the corner is missing and one of the two next corners is known. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Forbid.Rim
open Tammes Hull27 Hull27.Atlas
variable {N : ℕ} {T : Atlas N} {K : Fin N → Fin N → Prop}

def Rm (K : Fin N → Fin N → Prop) (x u : Fin N) : Prop := ¬ K x u ∧ K u x
def Mk (T : Atlas N) (K : Fin N → Fin N → Prop) (x u : Fin N) : Prop := Rm K x u ∨ Rm K u (T.turn x u)
/-- the known corners, the gaps, the marked corners at `u` -/
def kn (T : Atlas N) (K : Fin N → Fin N → Prop) (u : Fin N) : Finset (Fin N) := (T.nbr u).filter fun x => K x u
def gp (T : Atlas N) (K : Fin N → Fin N → Prop) (u : Fin N) : Finset (Fin N) := (T.nbr u).filter fun x => Rm K x u
def gq (T : Atlas N) (K : Fin N → Fin N → Prop) (u : Fin N) : Finset (Fin N) := (T.nbr u).filter fun x => Rm K u (T.turn x u)
def ma (T : Atlas N) (K : Fin N → Fin N → Prop) (u : Fin N) : Finset (Fin N) := (T.nbr u).filter fun x => Mk T K x u

/-- the known tiles are tiles -/
def Whole (T : Atlas N) (K : Fin N → Fin N → Prop) : Prop := ∀ x u y, T.Tri x u y → K x u → K u y

variable (r : T.Regular) (w : Whole T K) (u : Fin N)
include r w

theorem Whole.iff {x y : Fin N} (t : T.Tri x u y) : K u y ↔ K x u := ⟨fun h => w _ _ _ t.rot.rot (w _ _ _ t.rot h), w _ _ _ t⟩

/-- as many ends as beginnings of runs -/
theorem gq_card : (gq T K u).card = (gp T K u).card := by
  have a : ((gp T K u).card : ℤ) = ∑ x ∈ T.nbr u, if ¬ K (T.turn x u) u ∧ K x u then 1 else 0 := by
    rw [gp, card_filter]; push_cast
    rw [← r.sum_turn u fun x => if Rm K x u then (1 : ℤ) else 0]
    refine sum_congr rfl fun x hx => ?_
    have t := r.corner (r.rev (mem_nbr.mp hx))
    unfold Rm; rw [w.iff r u t]; by_cases a : K x u <;> by_cases b : K (T.turn x u) u <;> simp [a, b]
  have b : ((gq T K u).card : ℤ) = ∑ x ∈ T.nbr u, if ¬ K x u ∧ K (T.turn x u) u then 1 else 0 := by
    rw [gq, card_filter]; push_cast
    refine sum_congr rfl fun x hx => ?_
    have t := r.corner (r.rev (mem_nbr.mp hx))
    unfold Rm; rw [w.iff r u t]; by_cases a : K x u <;> by_cases b : K (T.turn x u) u <;> simp [a, b]
  have s := r.sum_turn u fun x => if K x u then (1 : ℤ) else 0
  have : (∑ x ∈ T.nbr u, if ¬ K x u ∧ K (T.turn x u) u then (1 : ℤ) else 0) - ∑ x ∈ T.nbr u, (if ¬ K (T.turn x u) u ∧ K x u then (1 : ℤ) else 0) =
      ∑ x ∈ T.nbr u, (if K (T.turn x u) u then (1 : ℤ) else 0) - ∑ x ∈ T.nbr u, if K x u then (1 : ℤ) else 0 := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> first | rfl | (exfalso; tauto)
  rw [s, sub_self, ← a, ← b] at this
  omega

/-- if every missing corner at the end of a run is also at the beginning of one, there are no other missing corners -/
theorem all_of (h : gp T K u ⊆ gq T K u) (ne : (gp T K u).Nonempty) : T.nbr u ⊆ kn T K u ∪ gp T K u := by
  have eq : gp T K u = gq T K u := eq_of_subset_of_card_le h (gq_card r w u).le
  obtain ⟨a, ha⟩ := ne
  have ea := r.rev (mem_nbr.mp (mem_filter.mp ha).1)
  intro y hy
  have := r.cycle u (fun x => K x u ∨ x ∈ gp T K u) (fun x ex hx => by
    have t := r.corner ex
    by_cases k : K (T.turn x u) u
    · exact .inl k
    · right
      have e' : T.turn x u ∈ T.nbr u := mem_nbr.mpr t.uy
      rcases hx with hx | hx
      · exact mem_filter.mpr ⟨e', k, w _ _ _ t hx⟩
      · rw [eq] at hx; exact absurd (mem_filter.mp hx).2.2 k) a ea (.inr ha) y (r.rev (mem_nbr.mp hy))
  rw [mem_union, kn, mem_filter]
  exact this.imp (fun k => ⟨hy, k⟩) id

theorem kn_gp : Disjoint (kn T K u) (gp T K u) := disjoint_left.mpr fun _ a b => (mem_filter.mp b).2.1 (mem_filter.mp a).2

/-- **The number of marked corners** -/
theorem ma_card : (kn T K u).card + (ma T K u).card ≤ (T.nbr u).card ∧ (ma T K u).card ≤ 2 * (gp T K u).card ∧
    min ((T.nbr u).card - (kn T K u).card) (if (gp T K u).card = 0 then 0 else (gp T K u).card + 1) ≤ (ma T K u).card := by
  have eq : ma T K u = gp T K u ∪ gq T K u := by ext x; rw [mem_union, ma, gp, gq, mem_filter, mem_filter, mem_filter]; unfold Mk; tauto
  have q := gq_card r w u
  refine ⟨?_, ?_, ?_⟩
  · rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    · refine disjoint_left.mpr fun x a b => ?_
      have a := (mem_filter.mp a).2
      have b := mem_filter.mp b
      rcases b.2 with b' | b'
      · exact b'.1 a
      · exact b'.1 ((w.iff r u (r.corner (r.rev (mem_nbr.mp b.1)))).mpr a)
  · rw [eq]; exact (card_union_le _ _).trans (by omega)
  · by_cases z : (gp T K u).card = 0
    · rw [if_pos z]; omega
    rw [if_neg z]
    by_cases k : (gp T K u).card + 1 ≤ (ma T K u).card
    · omega
    have e1 : gp T K u = ma T K u := eq_of_subset_of_card_le (eq ▸ subset_union_left) (by omega)
    have e2 : gq T K u = ma T K u := eq_of_subset_of_card_le (eq ▸ subset_union_right) (by omega)
    have := card_le_card (all_of r w u (e1.trans e2.symm).le (card_pos.mp (by omega)))
    have := card_union_le (kn T K u) (gp T K u)
    rw [e1] at *
    omega

/-- one missing corner only: it lies between two known ones -/
theorem both {x : Fin N} (e : T.edge x u) (k : ¬ K x u) (h : (T.nbr u).card = (kn T K u).card + 1) : K u x ∧ K (T.turn x u) u := by
  have mx : x ∈ T.nbr u \ kn T K u := mem_sdiff.mpr ⟨mem_nbr.mpr (r.rev e), fun q => k (mem_filter.mp q).2⟩
  have c1 : (T.nbr u \ kn T K u).card = 1 := by rw [card_sdiff_of_subset (show kn T K u ⊆ T.nbr u from filter_subset _ _)]; omega
  have other {y : Fin N} (ey : T.edge y u) (ne : y ≠ x) : K y u := by
    by_contra q
    have my : y ∈ T.nbr u \ kn T K u := mem_sdiff.mpr ⟨mem_nbr.mpr (r.rev ey), fun k => q (mem_filter.mp k).2⟩
    exact ne (card_le_one.mp c1.le _ my _ mx)
  have t := r.corner e
  refine ⟨?_, other (r.rev t.uy) (r.back e)⟩
  obtain ⟨z, hz⟩ := r.pre (r.rev e)
  have zx : z ≠ x := fun q => by subst q; exact r.back hz.edge hz.next
  have tz := r.corner hz.edge
  rw [hz.next] at tz
  exact w _ _ _ tz (other hz.edge zx)

/-- one gap: a missing corner between two known ones is the only missing one -/
theorem alone {x : Fin N} (e : T.edge x u) (k : ¬ K x u) (h1 : K u x) (h2 : K (T.turn x u) u) (g : (gp T K u).card = 1) : (T.nbr u).card = (kn T K u).card + 1 := by
  have t := r.corner e
  have m := mem_nbr.mpr (r.rev e)
  have a : x ∈ gp T K u := mem_filter.mpr ⟨m, k, h1⟩
  have b : x ∈ gq T K u := mem_filter.mpr ⟨m, fun q => k ((w.iff r u t).mp q), h2⟩
  obtain ⟨z, hz⟩ := card_eq_one.mp g
  have zx : x = z := by rw [hz] at a; exact mem_singleton.mp a
  have s := card_le_card (all_of r w u (by rw [hz, ← zx]; exact singleton_subset_iff.mpr b) ⟨x, a⟩)
  have c := card_union_le (kn T K u) (gp T K u)
  have d := card_le_card (union_subset (filter_subset (fun x => K x u) (T.nbr u)) (filter_subset (fun x => Rm K x u) (T.nbr u)))
  have q := card_union_of_disjoint (kn_gp r w u)
  change (kn T K u ∪ gp T K u).card ≤ _ at d
  omega

end Lines.Forbid.Rim
end
#print axioms Lines.Forbid.Rim.ma_card
