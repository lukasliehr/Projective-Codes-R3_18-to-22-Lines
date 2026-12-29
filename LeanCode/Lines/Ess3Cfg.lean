import Lines.Ess3K
import Lines.Ess3Tip
import Lines.Low3Cfg

/-! # Classes and codes at a ring of six vertices

`C`: a ring (`Ring T C`) such that no vertex outside has more than three neighbours in `C` and no three vertices of `C` are pairwise adjacent. `cls`, `code`: the classes and codes of `Lines/Ess3K`.
`cfg`: they fit (`Low3.Cfg`). `cls_sum`: the sum of the bounds `m` of the classes depends only on the number of the vertices of class 2, at most 6. -/

noncomputable section
namespace Lines.Ess3
open Finset Tammes Hull27 Hull27.Atlas
open Lines.Low3 (Sys Dat knd odd sumOK Cfg labOK lab_lt)
open scoped Classical RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {C : Finset (Fin N)}

/-- the code of an edge between the ring and an outer vertex that is the corner of `k` tiles at the ring; `L`, `R`: the tile on the left, on the right has two vertices on the ring -/
def sp (k : ℕ) (L R : Prop) : ℕ := if L then (if R then 6 else if k = 2 then 4 else 2) else if R then (if k = 2 then 5 else 3) else 8
def cls (T : Atlas N) (C : Finset (Fin N)) (v : Fin N) : ℕ := if v ∈ C then 0 else if (fan T C v).card = 1 then 1 else if (fan T C v).card = 2 then 2 else 3
def code (T : Atlas N) (C : Finset (Fin N)) (x u : Fin N) : ℕ :=
  if x ∈ C then (if u ∈ C then (if (fan T C (T.turn x u)).card = 2 then 1 else 0) else sp (fan T C u).card (T.turn x u ∈ C) (T.turn u x ∈ C))
  else if u ∈ C then sp (fan T C x).card (T.turn x u ∈ C) (T.turn u x ∈ C) else 10

/-- the vertices of class 2 -/
def dbl (T : Atlas N) (C : Finset (Fin N)) : Finset (Fin N) := univ.filter fun v => (fan T C v).card = 2

theorem code_cc {x u : Fin N} (hx : x ∈ C) (hu : u ∈ C) : code T C x u = if (fan T C (T.turn x u)).card = 2 then 1 else 0 := by unfold code; rw [if_pos hx, if_pos hu]
theorem code_co {x u : Fin N} (hx : x ∈ C) (hu : u ∉ C) : code T C x u = sp (fan T C u).card (T.turn x u ∈ C) (T.turn u x ∈ C) := by unfold code; rw [if_pos hx, if_neg hu]
theorem code_oc {x u : Fin N} (hx : x ∉ C) (hu : u ∈ C) : code T C x u = sp (fan T C x).card (T.turn x u ∈ C) (T.turn u x ∈ C) := by unfold code; rw [if_neg hx, if_pos hu]
theorem code_oo {x u : Fin N} (hx : x ∉ C) (hu : u ∉ C) : code T C x u = 10 := by unfold code; rw [if_neg hx, if_neg hu]

section sp
variable {k : ℕ} {L R : Prop}
theorem sp_TT (h : L) (q : R) : sp k L R = 6 := by unfold sp; rw [if_pos h, if_pos q]
theorem sp_FF (h : ¬ L) (q : ¬ R) : sp k L R = 8 := by unfold sp; rw [if_neg h, if_neg q]
theorem sp1_TF (h : L) (q : ¬ R) : sp 1 L R = 2 := by unfold sp; rw [if_pos h, if_neg q, if_neg (by decide : ¬ (1 : ℕ) = 2)]
theorem sp1_FT (h : ¬ L) (q : R) : sp 1 L R = 3 := by unfold sp; rw [if_neg h, if_pos q, if_neg (by decide : ¬ (1 : ℕ) = 2)]
theorem sp2_TF (h : L) (q : ¬ R) : sp 2 L R = 4 := by unfold sp; rw [if_pos h, if_neg q, if_pos (rfl : (2 : ℕ) = 2)]
theorem sp2_FT (h : ¬ L) (q : R) : sp 2 L R = 5 := by unfold sp; rw [if_neg h, if_pos q, if_pos (rfl : (2 : ℕ) = 2)]
theorem sp_F (k : ℕ) (R : Prop) (h : ¬ L) : sp k L R = 3 ∨ sp k L R = 5 ∨ sp k L R = 8 := by unfold sp; rw [if_neg h]; split_ifs <;> simp
theorem sp_mem (k : ℕ) (L R : Prop) : sp k L R = 2 ∨ sp k L R = 3 ∨ sp k L R = 4 ∨ sp k L R = 5 ∨ sp k L R = 6 ∨ sp k L R = 8 := by unfold sp; split_ifs <;> simp
theorem sp_swap (k : ℕ) (L R : Prop) : knd (sp k R L) = knd (sp k L R) ∧ (six.un (knd (sp k L R)) = false → odd (sp k R L) = !odd (sp k L R)) := by
  by_cases h : L <;> by_cases q : R
  · rw [sp_TT h q, sp_TT q h]; exact ⟨rfl, by decide⟩
  · by_cases e : k = 2
    · subst e; rw [sp2_TF h q, sp2_FT q h]; exact ⟨rfl, by decide⟩
    · have a : sp k L R = 2 := by unfold sp; rw [if_pos h, if_neg q, if_neg e]
      have b : sp k R L = 3 := by unfold sp; rw [if_neg q, if_pos h, if_neg e]
      rw [a, b]; exact ⟨rfl, by decide⟩
  · by_cases e : k = 2
    · subst e; rw [sp2_FT h q, sp2_TF q h]; exact ⟨rfl, by decide⟩
    · have a : sp k L R = 3 := by unfold sp; rw [if_neg h, if_pos q, if_neg e]
      have b : sp k R L = 2 := by unfold sp; rw [if_pos q, if_neg h, if_neg e]
      rw [a, b]; exact ⟨rfl, by decide⟩
  · rw [sp_FF h q, sp_FF q h]; exact ⟨rfl, by decide⟩
end sp

/-! ### The neighbours on the ring of a vertex outside -/
section
variable (r : T.Regular)
include r

theorem left_iff {v u : Fin N} (e : T.edge v u) (hu : u ∈ C) : T.turn v u ∈ C ↔ u ∈ fan T C v := by
  rw [mem_fan]; exact ⟨fun h => ⟨e, hu, h⟩, fun h => h.2.2⟩
theorem right_iff {v u : Fin N} (e : T.edge v u) (hu : u ∈ C) : T.turn u v ∈ C ↔ ∃ w ∈ fan T C v, T.turn v w = u := by
  constructor
  · intro h
    have p := sg_pre r e
    exact ⟨T.turn u v, mem_fan.mpr ⟨p.1, h, by rw [p.2]; exact hu⟩, p.2⟩
  · rintro ⟨w, hw, q⟩
    have f := mem_fan.mp hw
    rw [← q, (r.corner f.1).c.next]; exact f.2.1

theorem shape0 {v : Fin N} (h : (fan T C v).card = 0) {u : Fin N} (e : T.edge v u) (hu : u ∈ C) : T.turn v u ∉ C ∧ T.turn u v ∉ C := by
  have z := card_eq_zero.mp h
  constructor
  · intro q; have := (left_iff r e hu).mp q; rw [z] at this; exact notMem_empty _ this
  · intro q; obtain ⟨w, hw, -⟩ := (right_iff r e hu).mp q; rw [z] at hw; exact notMem_empty _ hw

theorem shape1 {v : Fin N} (h : (fan T C v).card = 1) : ∃ w, T.edge v w ∧ w ∈ C ∧ T.turn v w ∈ C ∧ w ≠ T.turn v w ∧
    ∀ u, T.edge v u → u ∈ C → (T.turn v u ∈ C ↔ u = w) ∧ (T.turn u v ∈ C ↔ u = T.turn v w) := by
  obtain ⟨w, hw⟩ := card_eq_one.mp h
  have hm : w ∈ fan T C v := by rw [hw]; exact mem_singleton_self w
  obtain ⟨e, c, d⟩ := mem_fan.mp hm
  refine ⟨w, e, c, d, (sg_ne r e).symm, fun u eu hu => ⟨by rw [left_iff r eu hu, hw, mem_singleton], ?_⟩⟩
  rw [right_iff r eu hu]
  constructor
  · rintro ⟨z, hz, q⟩
    rw [hw, mem_singleton] at hz
    rw [hz] at q; exact q.symm
  · intro q; exact ⟨w, hm, q.symm⟩

theorem fan_ring (K : Ring T C) {v : Fin N} (hv : v ∈ C) : fan T C v = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro u hu
  obtain ⟨e, c, d⟩ := mem_fan.mp hu
  exact K.no _ _ _ (r.corner e) hv c d

theorem code_rev (x u : Fin N) : knd (code T C u x) = knd (code T C x u) ∧ (six.un (knd (code T C x u)) = false → odd (code T C u x) = !odd (code T C x u)) := by
  by_cases hx : x ∈ C <;> by_cases hu : u ∈ C
  · rw [code_cc hx hu, code_cc hu hx]; split_ifs <;> exact ⟨rfl, by decide⟩
  · rw [code_co hx hu, code_oc hu hx]; exact sp_swap _ _ _
  · rw [code_oc hx hu, code_co hu hx]; exact sp_swap _ _ _
  · rw [code_oo hx hu, code_oo hu hx]; exact ⟨rfl, by decide⟩
theorem code_lt (x u : Fin N) : knd (code T C x u) < 6 := by
  by_cases hx : x ∈ C <;> by_cases hu : u ∈ C
  · rw [code_cc hx hu]; split_ifs <;> decide
  · rw [code_co hx hu]; rcases sp_mem (fan T C u).card (T.turn x u ∈ C) (T.turn u x ∈ C) with h | h | h | h | h | h <;> rw [h] <;> decide
  · rw [code_oc hx hu]; rcases sp_mem (fan T C x).card (T.turn x u ∈ C) (T.turn u x ∈ C) with h | h | h | h | h | h <;> rw [h] <;> decide
  · rw [code_oo hx hu]; decide

variable (three : ∀ v, v ∉ C → ((T.nbr v).filter (· ∈ C)).card ≤ 3) (tri : ∀ x ∈ C, ∀ u ∈ C, ∀ y ∈ C, T.edge x u → T.edge u y → T.edge y x → False)
include three tri

theorem shape2 {v : Fin N} (hv : v ∉ C) (h : (fan T C v).card = 2) : ∃ a m b, T.edge v a ∧ T.turn v a = m ∧ T.turn v m = b ∧ T.edge v m ∧ T.edge v b ∧ a ∈ C ∧ m ∈ C ∧ b ∈ C ∧ a ≠ m ∧ m ≠ b ∧ a ≠ b ∧
    ∀ u, T.edge v u → u ∈ C → (T.turn v u ∈ C ↔ u = a ∨ u = m) ∧ (T.turn u v ∈ C ↔ u = m ∨ u = b) ∧ (u = a ∨ u = m ∨ u = b) := by
  obtain ⟨p, q, pq, hf⟩ := card_eq_two.mp h
  have hp : p ∈ fan T C v := by rw [hf]; exact mem_insert_self _ _
  have hq : q ∈ fan T C v := by rw [hf]; exact mem_insert_of_mem (mem_singleton_self _)
  have key : ∀ a m, a ∈ fan T C v → m ∈ fan T C v → a ≠ m → m = T.turn v a → (∀ w, w ∈ fan T C v ↔ w = a ∨ w = m) →
      ∃ a m b, T.edge v a ∧ T.turn v a = m ∧ T.turn v m = b ∧ T.edge v m ∧ T.edge v b ∧ a ∈ C ∧ m ∈ C ∧ b ∈ C ∧ a ≠ m ∧ m ≠ b ∧ a ≠ b ∧
        ∀ u, T.edge v u → u ∈ C → (T.turn v u ∈ C ↔ u = a ∨ u = m) ∧ (T.turn u v ∈ C ↔ u = m ∨ u = b) ∧ (u = a ∨ u = m ∨ u = b) := by
    intro a m ma mm am hm hw
    obtain ⟨ea, ca, da⟩ := mem_fan.mp ma
    obtain ⟨em, cm, dm⟩ := mem_fan.mp mm
    have eb := sg_edge r em
    have mb : m ≠ T.turn v m := (sg_ne r em).symm
    have ab : a ≠ T.turn v m := fun e => sg_two r ea (by rw [← hm]; exact e.symm)
    refine ⟨a, m, T.turn v m, ea, hm.symm, rfl, em, eb, ca, cm, dm, am, mb, ab, fun u eu hu => ⟨by rw [left_iff r eu hu, hw], ?_, ?_⟩⟩
    · rw [right_iff r eu hu]
      constructor
      · rintro ⟨w, mw, e⟩
        rcases (hw w).mp mw with z | z
        · rw [z, ← hm] at e; exact Or.inl e.symm
        · rw [z] at e; exact Or.inr e.symm
      · rintro (e | e)
        · exact ⟨a, ma, by rw [← hm, e]⟩
        · exact ⟨m, mm, e.symm⟩
    · by_contra n
      simp only [not_or] at n
      have sub : ({u, a, m, T.turn v m} : Finset (Fin N)) ⊆ (T.nbr v).filter (· ∈ C) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rw [mem_filter, mem_nbr]
        rcases hz with e | e | e | e
        · rw [e]; exact ⟨eu, hu⟩
        · rw [e]; exact ⟨ea, ca⟩
        · rw [e]; exact ⟨em, cm⟩
        · rw [e]; exact ⟨eb, dm⟩
      have card : ({u, a, m, T.turn v m} : Finset (Fin N)).card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_pair mb]
        · simp only [mem_insert, mem_singleton, not_or]; exact ⟨am, ab⟩
        · simp only [mem_insert, mem_singleton, not_or]; exact n
      have := (card_le_card sub).trans (three v hv)
      omega
  rcases fan_shape r three tri hv hp hq pq with s | s
  · exact key p q hp hq pq s.1 fun w => by rw [hf, mem_insert, mem_singleton]
  · exact key q p hq hp pq.symm s.1 fun w => by rw [hf, mem_insert, mem_singleton]; exact or_comm

theorem cls_cases (v : Fin N) : (v ∈ C ∧ cls T C v = 0) ∨ (v ∉ C ∧ (fan T C v).card = 1 ∧ cls T C v = 1) ∨ (v ∉ C ∧ (fan T C v).card = 2 ∧ cls T C v = 2) ∨
    (v ∉ C ∧ (fan T C v).card = 0 ∧ cls T C v = 3) := by
  by_cases h : v ∈ C
  · exact Or.inl ⟨h, by unfold cls; rw [if_pos h]⟩
  have k := fan_two r three tri h
  have e : cls T C v = if (fan T C v).card = 1 then 1 else if (fan T C v).card = 2 then 2 else 3 := by unfold cls; rw [if_neg h]
  have q : (fan T C v).card = 1 ∨ (fan T C v).card = 2 ∨ (fan T C v).card = 0 := by omega
  rcases q with q | q | q
  · exact Or.inr (Or.inl ⟨h, q, by rw [e]; simp [q]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, q, by rw [e]; simp [q]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h, q, by rw [e]; simp [q]⟩))

/-! ### The fields of `Cfg` -/
theorem sp_cod {v u : Fin N} (hv : v ∉ C) (e : T.edge v u) (hu : u ∈ C) :
    sp (fan T C v).card (T.turn v u ∈ C) (T.turn u v ∈ C) ∈ rcod (cls T C v) 0 ∧ sp (fan T C v).card (T.turn u v ∈ C) (T.turn v u ∈ C) ∈ rcod (cls T C v) 0 := by
  rcases cls_cases r three tri v with ⟨h, -⟩ | ⟨-, k, q⟩ | ⟨-, k, q⟩ | ⟨-, k, q⟩
  · exact absurd h hv
  · obtain ⟨w, -, -, -, ne, all⟩ := shape1 r k
    obtain ⟨L, R⟩ := all u e hu
    rw [k, q]
    by_cases h1 : T.turn v u ∈ C <;> by_cases h2 : T.turn u v ∈ C
    · exact absurd ((L.mp h1).symm.trans (R.mp h2)) ne
    · rw [sp1_TF h1 h2, sp1_FT h2 h1]; decide
    · rw [sp1_FT h1 h2, sp1_TF h2 h1]; decide
    · rw [sp_FF h1 h2, sp_FF h2 h1]; decide
  · obtain ⟨a, m, b, -, -, -, -, -, -, -, -, -, -, -, all⟩ := shape2 r three tri hv k
    obtain ⟨L, R, t⟩ := all u e hu
    rw [k, q]
    by_cases h1 : T.turn v u ∈ C <;> by_cases h2 : T.turn u v ∈ C
    · rw [sp_TT h1 h2, sp_TT h2 h1]; decide
    · rw [sp2_TF h1 h2, sp2_FT h2 h1]; decide
    · rw [sp2_FT h1 h2, sp2_TF h2 h1]; decide
    · exfalso
      rcases t with t | t | t
      · exact h1 (L.mpr (Or.inl t))
      · exact h1 (L.mpr (Or.inr t))
      · exact h2 (R.mpr (Or.inr t))
  · obtain ⟨h1, h2⟩ := shape0 r k e hu
    rw [k, q, sp_FF h1 h2, sp_FF h2 h1]; decide

omit r three tri in
theorem cls_in {v : Fin N} (h : v ∈ C) : cls T C v = 0 := by unfold cls; rw [if_pos h]
omit r three tri in
theorem cls_out {v : Fin N} (h : v ∉ C) : cls T C v ≠ 0 := by unfold cls; rw [if_neg h]; split_ifs <;> decide
omit r three tri in
theorem rcod_comm (a b : ℕ) : rcod a b = rcod b a := by cases a <;> cases b <;> rfl
omit r three tri in
theorem rcod_oo {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : rcod a b = [10] := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
  rfl

theorem code_cod {x u : Fin N} (e : T.edge x u) : code T C x u ∈ rcod (cls T C x) (cls T C u) := by
  by_cases hx : x ∈ C <;> by_cases hu : u ∈ C
  · rw [code_cc hx hu, cls_in hx, cls_in hu]; split_ifs <;> decide
  · rw [code_co hx hu, cls_in hx, rcod_comm]; exact (sp_cod r three tri hu (r.rev e) hx).2
  · rw [code_oc hx hu, cls_in hu]; exact (sp_cod r three tri hx e hu).1
  · rw [code_oo hx hu, rcod_oo (cls_out hx) (cls_out hu)]; exact List.mem_singleton_self 10

variable (K : Ring T C)
include K

theorem code_sum {x u y : Fin N} (t : T.Tri x u y) : sumOK six (code T C x u) (code T C u y) (code T C y x) = true := by
  have A : ∀ x u y, T.Tri x u y → x ∈ C → u ∈ C → sumOK six (code T C x u) (code T C u y) (code T C y x) = true := by
    intro x u y t hx hu
    have hy := K.no x u y t hx hu
    have ey := r.rev t.uy
    have t1 : T.turn y x = u := t.c.next
    have t2 : T.turn u y = x := t.b.next
    have t3 : T.turn x u = y := t.a.next
    have mx : x ∈ fan T C y := mem_fan.mpr ⟨t.yx, hx, by rw [t1]; exact hu⟩
    rw [code_cc hx hu, code_co hu hy, code_oc hy hx, t1, t2, t3]
    rcases cls_cases r three tri y with ⟨h, -⟩ | ⟨-, k, -⟩ | ⟨-, k, -⟩ | ⟨-, k, -⟩
    · exact absurd h hy
    · obtain ⟨w, -, -, -, ne, all⟩ := shape1 r k
      have xw : x = w := (all x t.yx hx).1.mp (by rw [t1]; exact hu)
      have uw : u = T.turn y w := by rw [← xw]; exact t1.symm
      have n1 : T.turn y u ∉ C := fun h => ne (((all u ey hu).1.mp h).symm.trans uw)
      have n2 : T.turn x y ∉ C := fun h => ne (xw.symm.trans ((all x t.yx hx).2.mp h))
      rw [k, sp1_TF hx n1, sp1_TF hu n2]; decide
    · obtain ⟨a, m, b, -, tm, tb, -, -, -, -, -, am, mb, ab, all⟩ := shape2 r three tri hy k
      obtain ⟨L, R, -⟩ := all x t.yx hx
      obtain ⟨L', R', -⟩ := all u ey hu
      rcases L.mp (by rw [t1]; exact hu) with e | e
      · have um : u = m := by rw [← t1, e]; exact tm
        have p1 : T.turn y u ∈ C := L'.mpr (Or.inr um)
        have n2 : T.turn x y ∉ C := fun h => by
          rcases R.mp h with q | q
          · exact am (e.symm.trans q)
          · exact ab (e.symm.trans q)
        rw [k, sp_TT hx p1, sp2_TF hu n2]; decide
      · have ub : u = b := by rw [← t1, e]; exact tb
        have n1 : T.turn y u ∉ C := fun h => by
          rcases L'.mp h with q | q
          · exact ab (q.symm.trans ub)
          · exact mb (q.symm.trans ub)
        have p2 : T.turn x y ∈ C := R.mpr (Or.inl e)
        rw [k, sp2_TF hx n1, sp_TT hu p2]; decide
    · rw [card_eq_zero.mp k] at mx; exact absurd mx (notMem_empty _)
  have B : ∀ x u y, T.Tri x u y → x ∈ C → u ∉ C → y ∉ C → sumOK six (code T C x u) (code T C u y) (code T C y x) = true := by
    intro x u y t hx hu hy
    have t1 : T.turn y x = u := t.c.next
    have t3 : T.turn x u = y := t.a.next
    rw [code_co hx hu, code_oo hu hy, code_oc hy hx, t1, t3]
    rcases sp_F (fan T C u).card (T.turn u x ∈ C) hy with p | p | p <;> rcases sp_F (fan T C y).card (T.turn x y ∈ C) hu with q | q | q <;> rw [p, q] <;> decide
  have rot : ∀ e f g, sumOK six f g e = true → sumOK six e f g = true := fun e f g h => by
    unfold sumOK at h ⊢
    rwa [show six.val.getD e 0 + six.val.getD f 0 + six.val.getD g 0 = six.val.getD f 0 + six.val.getD g 0 + six.val.getD e 0 by ring]
  by_cases hx : x ∈ C <;> by_cases hu : u ∈ C <;> by_cases hy : y ∈ C
  · exact absurd hy (K.no x u y t hx hu)
  · exact A x u y t hx hu
  · exact rot _ _ _ (rot _ _ _ (A y x u t.rot.rot hy hx))
  · exact B x u y t hx hu hy
  · exact rot _ _ _ (A u y x t.rot hu hy)
  · exact rot _ _ _ (B u y x t.rot hu hy hx)
  · exact rot _ _ _ (rot _ _ _ (B y x u t.rot.rot hy hx hu))
  · rw [code_oo hx hu, code_oo hu hy, code_oo hy hx]; decide

theorem code_cnt (v : Fin N) (k : ℕ) (h : (rcnt (cls T C v)).getD k 0 ≠ 0) : ((T.nbr v).filter fun u => knd (code T C v u) = k).card = (rcnt (cls T C v)).getD k 0 := by
  rcases cls_cases r three tri v with ⟨hv, q⟩ | ⟨hv, c, q⟩ | ⟨hv, c, q⟩ | ⟨hv, c, q⟩ <;> rw [q] at h ⊢
  · match k, h with
    | 0, _ =>
      show _ = 2
      rw [← K.two v hv, card_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ C
      · have : knd (code T C v u) = 0 := by rw [code_cc hv hu]; split_ifs <;> rfl
        rw [if_pos this, if_pos hu]
      · have : knd (code T C v u) ≠ 0 := by
          rw [code_co hv hu]
          rcases sp_mem (fan T C u).card (T.turn v u ∈ C) (T.turn u v ∈ C) with h | h | h | h | h | h <;> rw [h] <;> decide
        rw [if_neg this, if_neg hu]
    | k + 1, h => exact absurd (show ([2] : List ℕ).getD (k + 1) 0 = 0 by simp) h
  · match k, h with
    | 0, h => exact absurd rfl h
    | 1, _ =>
      show _ = 2
      obtain ⟨w, ew, cw, dw, ne, all⟩ := shape1 r c
      have s : ((T.nbr v).filter fun u => knd (code T C v u) = 1) = {w, T.turn v w} := by
        ext u
        rw [mem_filter, mem_nbr, mem_insert, mem_singleton]
        constructor
        · rintro ⟨e, h⟩
          by_cases hu : u ∈ C
          · obtain ⟨L, R⟩ := all u e hu
            by_contra n
            rw [not_or] at n
            rw [code_oc hv hu, sp_FF (fun h => n.1 (L.mp h)) fun h => n.2 (R.mp h)] at h
            exact absurd h (by decide)
          · rw [code_oo hv hu] at h; exact absurd h (by decide)
        · intro h
          have ed : T.edge v u ∧ u ∈ C := by
            rcases h with h | h
            · rw [h]; exact ⟨ew, cw⟩
            · rw [h]; exact ⟨sg_edge r ew, dw⟩
          refine ⟨ed.1, ?_⟩
          obtain ⟨L, R⟩ := all u ed.1 ed.2
          rw [code_oc hv ed.2, c]
          rcases h with h | h
          · rw [sp1_TF (L.mpr h) fun q => ne (h.symm.trans (R.mp q))] <;> rfl
          · rw [sp1_FT (fun q => ne ((L.mp q).symm.trans h)) (R.mpr h)] <;> rfl
      rw [s, card_pair ne]
    | k + 2, h => exact absurd (show ([0, 2] : List ℕ).getD (k + 2) 0 = 0 by simp) h
  · obtain ⟨a, m, b, ea, -, -, em, eb, ca, cm, cb, am, mb, ab, all⟩ := shape2 r three tri hv c
    -- the code of an edge to `a`, `m`, `b`, and of all others
    have ka : knd (code T C v a) = 2 := by
      obtain ⟨L, R, -⟩ := all a ea ca
      rw [code_oc hv ca, c, sp2_TF (L.mpr (Or.inl rfl)) fun q => (R.mp q).elim am ab] <;> rfl
    have km : knd (code T C v m) = 3 := by
      obtain ⟨L, R, -⟩ := all m em cm
      rw [code_oc hv cm, c, sp_TT (L.mpr (Or.inr rfl)) (R.mpr (Or.inl rfl))] <;> rfl
    have kb : knd (code T C v b) = 2 := by
      obtain ⟨L, R, -⟩ := all b eb cb
      rw [code_oc hv cb, c, sp2_FT (fun q => (L.mp q).elim ab.symm mb.symm) (R.mpr (Or.inr rfl))] <;> rfl
    have ko : ∀ u, T.edge v u → (u = a ∨ u = m ∨ u = b) ∨ knd (code T C v u) = 5 := fun u e => by
      by_cases hu : u ∈ C
      · exact Or.inl (all u e hu).2.2
      · exact Or.inr (by rw [code_oo hv hu] <;> rfl)
    match k, h with
    | 0, h => exact absurd rfl h
    | 1, h => exact absurd rfl h
    | 2, _ =>
      show _ = 2
      have s : ((T.nbr v).filter fun u => knd (code T C v u) = 2) = {a, b} := by
        ext u
        rw [mem_filter, mem_nbr, mem_insert, mem_singleton]
        constructor
        · rintro ⟨e, h⟩
          rcases ko u e with (z | z | z) | z
          · exact Or.inl z
          · rw [z, km] at h; exact absurd h (by decide)
          · exact Or.inr z
          · rw [z] at h; exact absurd h (by decide)
        · rintro (z | z)
          · rw [z]; exact ⟨ea, ka⟩
          · rw [z]; exact ⟨eb, kb⟩
      rw [s, card_pair ab]
    | 3, _ =>
      show _ = 1
      have s : ((T.nbr v).filter fun u => knd (code T C v u) = 3) = {m} := by
        ext u
        rw [mem_filter, mem_nbr, mem_singleton]
        constructor
        · rintro ⟨e, h⟩
          rcases ko u e with (z | z | z) | z
          · rw [z, ka] at h; exact absurd h (by decide)
          · exact z
          · rw [z, kb] at h; exact absurd h (by decide)
          · rw [z] at h; exact absurd h (by decide)
        · intro z; rw [z]; exact ⟨em, km⟩
      rw [s, card_singleton]
    | k + 4, h => exact absurd (show ([0, 0, 2, 1] : List ℕ).getD (k + 4) 0 = 0 by simp) h
  · exact absurd (show ([] : List ℕ).getD k 0 = 0 by simp) h

/-- **The classes and codes fit** -/
theorem cfg {D : Dat} {c0 : ℝ} {Y : Fin N → V} (cut : D.cut.length = 6) (lbs : labOK D degs = true) (deg : ∀ v, (T.nbr v).card ≤ 11) : Cfg six D T c0 Y (cls T C) (code T C) where
  rev x u _ := (code_rev r x u).1
  sgn x u _ := (code_rev r x u).2
  len x u _ := by rw [cut]; exact code_lt r x u
  cod x u e := code_cod r three tri e
  sum x u y t := code_sum r three tri K t
  cnt v k h := code_cnt r three tri K v k h
  lab v := by
    rcases cls_cases r three tri v with ⟨-, q⟩ | ⟨-, -, q⟩ | ⟨-, -, q⟩ | ⟨-, -, q⟩
    · exact lab_lt lbs (by simp [degs]) q (r.degree v) (deg v)
    · exact lab_lt lbs (by simp [degs]) q (r.degree v) (deg v)
    · exact lab_lt lbs (by simp [degs]) q (r.degree v) (deg v)
    · exact lab_lt lbs (by simp [degs]) q (r.degree v) (deg v)

/-! ### The numbers of vertices -/
variable (hC : C.card = 6)
include hC

omit three tri in
/-- the twelve tiles at the ring, counted at their outer corners -/
theorem fan_sum : ∑ v, (fan T C v).card = 12 := by
  have a := r.sum_dart_turn fun x u => if x ∈ C ∧ u ∈ C then (1 : ℝ) else 0
  have b : ∀ v, ∑ u ∈ T.nbr v, (if u ∈ C ∧ T.turn v u ∈ C then (1 : ℝ) else 0) = ((fan T C v).card : ℝ) := fun v => by
    unfold fan; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have c : ∀ x, ∑ u ∈ T.nbr x, (if x ∈ C ∧ u ∈ C then (1 : ℝ) else 0) = if x ∈ C then (2 : ℝ) else 0 := fun x => by
    by_cases hx : x ∈ C
    · have h := congrArg (Nat.cast : ℕ → ℝ) (K.two x hx)
      push_cast at h
      simp only [hx, true_and, if_true]; exact h
    · simp [hx]
  simp only [b, c] at a
  rw [sum_ite_mem, univ_inter, sum_const, hC, nsmul_eq_mul] at a
  have a' : ((∑ v, (fan T C v).card : ℕ) : ℝ) = ((12 : ℕ) : ℝ) := by push_cast; rw [a]; norm_num
  exact_mod_cast a'

omit three tri in
theorem dbl_le : (dbl T C).card ≤ 6 := by
  have a : ∑ v ∈ dbl T C, (fan T C v).card ≤ ∑ v, (fan T C v).card := sum_le_sum_of_subset (filter_subset _ _)
  have b : ∑ v ∈ dbl T C, (fan T C v).card = (dbl T C).card * 2 := sum_const_nat fun v hv => (mem_filter.mp hv).2
  rw [b, fan_sum r K hC] at a
  omega

/-- **The sum over the classes** -/
theorem cls_sum (m : ℕ → ℤ) : ∑ v, m (cls T C v) = 6 * m 0 + (N - 6) * m 3 + 12 * (m 1 - m 3) + (dbl T C).card * (m 2 - 2 * m 1 + m 3) := by
  have e : ∀ v, m (cls T C v) = m 3 + (if v ∈ C then m 0 - m 3 else 0) + ((fan T C v).card : ℤ) * (m 1 - m 3) + if (fan T C v).card = 2 then m 2 - 2 * m 1 + m 3 else 0 := by
    intro v
    rcases cls_cases r three tri v with ⟨h, q⟩ | ⟨h, k, q⟩ | ⟨h, k, q⟩ | ⟨h, k, q⟩
    · rw [q, fan_ring r K h, card_empty, if_pos h, if_neg (by decide : ¬ (0 : ℕ) = 2)]; push_cast; ring
    · rw [q, k, if_neg h, if_neg (by decide : ¬ (1 : ℕ) = 2)]; push_cast; ring
    · rw [q, k, if_neg h, if_pos (rfl : (2 : ℕ) = 2)]; push_cast; ring
    · rw [q, k, if_neg h, if_neg (by decide : ¬ (0 : ℕ) = 2)]; push_cast; ring
  have s1 : ∑ _v : Fin N, m 3 = N * m 3 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have s2 : ∑ v, (if v ∈ C then m 0 - m 3 else 0) = 6 * (m 0 - m 3) := by
    rw [sum_ite_mem, univ_inter, sum_const, hC, nsmul_eq_mul] <;> norm_num
  have s3 : ∑ v, ((fan T C v).card : ℤ) * (m 1 - m 3) = 12 * (m 1 - m 3) := by
    have : ∑ v, ((fan T C v).card : ℤ) = 12 := by exact_mod_cast fan_sum r K hC
    rw [← sum_mul, this]
  have s4 : ∑ v, (if (fan T C v).card = 2 then m 2 - 2 * m 1 + m 3 else 0) = (dbl T C).card * (m 2 - 2 * m 1 + m 3) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul] <;> rfl
  rw [sum_congr rfl fun v _ => e v, sum_add_distrib, sum_add_distrib, sum_add_distrib, s1, s2, s3, s4]; ring
end
end Lines.Ess3
end
