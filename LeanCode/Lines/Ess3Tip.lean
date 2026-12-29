import Lines.GeoEss

/-! # The outer corners of the tiles at a ring

`C`: a set of vertices such that no vertex outside has more than three neighbours in `C`. `fan T C v`: the neighbours `u` of `v` with `u` and the next neighbour `T.turn v u` in `C`: the tiles with the corner `v` that
have two corners in `C`. If no three vertices of `C` are pairwise adjacent, there are at most two, and two of them have a common side. -/

noncomputable section
namespace Lines.Ess3
open Finset Tammes Hull27 Hull27.Atlas
open scoped Classical
variable {N : ℕ} {T : Atlas N}

theorem sg_edge (r : T.Regular) {v u : Fin N} (e : T.edge v u) : T.edge v (T.turn v u) := r.rev (r.corner e).yx
theorem sg_inj (r : T.Regular) {v u w : Fin N} (e : T.edge v u) (f : T.edge v w) (h : T.turn v u = T.turn v w) : u = w := by
  have a := (r.corner e).c.next
  have b := (r.corner f).c.next
  rw [← h] at b; exact a.symm.trans b
theorem sg_ne (r : T.Regular) {v u : Fin N} (e : T.edge v u) : T.turn v u ≠ u := fun h => r.ne (r.corner e).uy h.symm
theorem sg_two (r : T.Regular) {v u : Fin N} (e : T.edge v u) : T.turn v (T.turn v u) ≠ u := fun h => by
  have a := (r.corner e).rot.rot.a
  have b := (r.corner (sg_edge r e)).rot.rot.a
  rw [h] at b
  exact a.not_rev r b
/-- the neighbour before `u` -/
theorem sg_pre (r : T.Regular) {v u : Fin N} (e : T.edge v u) : T.edge v (T.turn u v) ∧ T.turn v (T.turn u v) = u :=
  ⟨(r.corner (r.rev e)).uy, (r.corner (r.rev e)).b.next⟩

def fan (T : Atlas N) (C : Finset (Fin N)) (v : Fin N) : Finset (Fin N) := (T.nbr v).filter fun u => u ∈ C ∧ T.turn v u ∈ C
theorem mem_fan {C : Finset (Fin N)} {v u : Fin N} : u ∈ fan T C v ↔ T.edge v u ∧ u ∈ C ∧ T.turn v u ∈ C := by unfold fan; rw [mem_filter, mem_nbr]

variable (r : T.Regular) {C : Finset (Fin N)} (three : ∀ v, v ∉ C → ((T.nbr v).filter (· ∈ C)).card ≤ 3) (tri : ∀ x ∈ C, ∀ u ∈ C, ∀ y ∈ C, T.edge x u → T.edge u y → T.edge y x → False)
include r three tri

theorem fan_shape {v : Fin N} (hv : v ∉ C) {a b : Fin N} (ha : a ∈ fan T C v) (hb : b ∈ fan T C v) (ne : a ≠ b) : (b = T.turn v a ∧ a ≠ T.turn v b) ∨ (a = T.turn v b ∧ b ≠ T.turn v a) := by
  obtain ⟨ea, ca, da⟩ := mem_fan.mp ha
  obtain ⟨eb, cb, db⟩ := mem_fan.mp hb
  by_cases h1 : b = T.turn v a
  · exact Or.inl ⟨h1, fun h => sg_two r ea (by rw [← h1]; exact h.symm)⟩
  by_cases h2 : a = T.turn v b
  · exact Or.inr ⟨h2, h1⟩
  exfalso
  have sub : ({a, b, T.turn v a, T.turn v b} : Finset (Fin N)) ⊆ (T.nbr v).filter (· ∈ C) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rw [mem_filter, mem_nbr]
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨ea, ca⟩
    · exact ⟨eb, cb⟩
    · exact ⟨sg_edge r ea, da⟩
    · exact ⟨sg_edge r eb, db⟩
  have card : ({a, b, T.turn v a, T.turn v b} : Finset (Fin N)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair fun h => ne (sg_inj r ea eb h)]
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h1, (sg_ne r eb).symm⟩
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨ne, (sg_ne r ea).symm, h2⟩
  have := (card_le_card sub).trans (three v hv)
  omega

theorem fan_two {v : Fin N} (hv : v ∉ C) : (fan T C v).card ≤ 2 := by
  by_contra h
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := two_lt_card_iff.mp (not_le.mp h)
  have key : ∀ a b c : Fin N, a ∈ fan T C v → b ∈ fan T C v → c ∈ fan T C v → a ≠ b → a ≠ c → b ≠ c → b = T.turn v a → False := by
    intro a b c ha hb hc ab ac bc q
    obtain ⟨ea, ca, da⟩ := mem_fan.mp ha
    obtain ⟨eb, cb, db⟩ := mem_fan.mp hb
    obtain ⟨ec, cc, dc⟩ := mem_fan.mp hc
    have q2 : c = T.turn v b := by
      rcases fan_shape r three tri hv hb hc bc with h | h
      · exact h.1
      · exact absurd (sg_inj r ea ec (q.symm.trans h.1)) ac
    have q3 : a = T.turn v c := by
      rcases fan_shape r three tri hv hc ha ac.symm with h | h
      · exact h.1
      · exact absurd (q.trans h.1.symm) bc
    have f1 := (r.corner ea).uy
    have f2 := (r.corner eb).uy
    have f3 := (r.corner ec).uy
    rw [← q] at f1; rw [← q2] at f2; rw [← q3] at f3
    exact tri a ca b cb c cc f1 f2 f3
  rcases fan_shape r three tri hv ha hb ab with h | h
  · exact key a b c ha hb hc ab ac bc h.1
  · exact key b a c hb ha hc ab.symm bc ac h.1

end Lines.Ess3
end
