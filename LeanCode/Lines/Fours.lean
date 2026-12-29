import Tammes.WideStar
import Lines.FourFace
import Lines.FourChain
import Lines.FourFive
import Lines.FourSix

/-! Neighbour caps for the lifted atlas. No global degree range or facial
three-cycle assumption enters these theorems. `word` is the actual turn order
used by the search, with the supplied neighbour as its first entry. -/

namespace Lines.Fours
open Tammes Hull27 Finset
noncomputable section
variable {N : Nat} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c0 : ℝ} {Y : Fin N → V}
  {R g : Fin N → Fin N → ℝ}

theorem count_word {v u : Fin N} (r : T.Regular) (e : T.edge v u) (d : Nat) :
    (T.word v u).count d = ((T.nbr v).filter (fun x => (T.nbr x).card = d)).card := by
  have im : ((T.nbr v).filter fun x => (T.nbr x).card = d) =
      ((range (T.nbr v).card).filter fun i => (T.nbr (T.ringAt v u i)).card = d).image (T.ringAt v u) := by
    conv_lhs => rw [← Atlas.ringAt_image r e]
    rw [filter_image]
  rw [im,card_image_of_injOn ((Atlas.ringAt_injOn r e).mono (by
    intro x hx; exact mem_coe.mpr (mem_filter.mp hx).1)),card_filter,← Tammes.Wide.count_sum]
  have len : (T.word v u).length = (T.nbr v).card := by simp [Atlas.word]
  refine sum_congr (by rw [len]) fun i hi => ?_
  have hi := mem_range.mp hi
  rw [List.getD_eq_getElem _ _ (len.symm ▸ hi)]
  simp only [Atlas.word,List.getElem_map,List.getElem_range]

private theorem two_four {v a b : Fin N}
    (cap : ((T.nbr v).filter (fun x => (T.nbr x).card = 4)).card ≤ 1)
    (ea : T.edge v a) (eb : T.edge v b) (da : (T.nbr a).card = 4)
    (db : (T.nbr b).card = 4) (ne : a ≠ b) : False :=
  ne (Finset.card_le_one.mp cap a (Finset.mem_filter.mpr ⟨Atlas.mem_nbr.mpr ea,da⟩)
    b (Finset.mem_filter.mpr ⟨Atlas.mem_nbr.mpr eb,db⟩))

private theorem masks4 : ∀ b1 b2 b3 b4 : Bool,
    ([b4, b3, b2, b1] : List Bool).count true ≤ 1 ∨
      (b1 = true ∧ b2 = true) ∨
      (b2 = true ∧ b3 = true) ∨
      (b3 = true ∧ b4 = true) ∨
      (b4 = true ∧ b1 = true) ∨
      (b1 = true ∧ b3 = true) ∨
      (b2 = true ∧ b4 = true) := by
  intro b1 b2 b3 b4
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide +kernel

theorem word4 (Kf : Certificate c0 faceShape) (Kc : Certificate c0 chainShape)
    (hc : c0 < 1) (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {v u : Fin N}
    (e : T.edge v u) (hd : (T.nbr v).card = 4) : (T.word v u).count 4 ≤ 1 := by
  have r := H.reg
  have t (i : Nat) : T.Tri v (T.ringAt v u (i+1)) (T.ringAt v u i) := by
    rw [Atlas.ringAt_succ]; exact (r.corner (r.rev (Atlas.ringAt_edge r e i))).rot
  have endRing := Atlas.ringAt_add_card r e 0
  rw [Nat.zero_add, hd] at endRing
  let a1 := T.ringAt v u 3
  let a2 := T.ringAt v u 2
  let a3 := T.ringAt v u 1
  let a4 := T.ringAt v u 0
  have t1 : T.Tri v a1 a2 := t 2
  have t2 : T.Tri v a2 a3 := t 1
  have t3 : T.Tri v a3 a4 := t 0
  have last := t 3
  rw [show 3 + 1 = 4 by decide,endRing] at last
  have t4 : T.Tri v a4 a1 := last
  have W : T.word v u = [(T.nbr a4).card, (T.nbr a3).card, (T.nbr a2).card, (T.nbr a1).card] := by
    unfold Atlas.word; rw [hd]; rfl
  have m := masks4 ((T.nbr a1).card == 4) ((T.nbr a2).card == 4) ((T.nbr a3).card == 4) ((T.nbr a4).card == 4)
  simp only [beq_iff_eq] at m
  rcases m with ok | ⟨h1,h2⟩ | ⟨h2,h3⟩ | ⟨h3,h4⟩ | ⟨h4,h1⟩ | ⟨h1,h3⟩ | ⟨h2,h4⟩
  · rw [W]; simpa [List.count_cons] using ok
  · exact (forbidFace Kf hc H.toIsHull s t1 t2 t3 t4 hd h1 h2).elim
  · exact (forbidFace Kf hc H.toIsHull s t2 t3 t4 t1 hd h2 h3).elim
  · exact (forbidFace Kf hc H.toIsHull s t3 t4 t1 t2 hd h3 h4).elim
  · exact (forbidFace Kf hc H.toIsHull s t4 t1 t2 t3 hd h4 h1).elim
  · exact (forbidChain Kc hc H.toIsHull s t1 t2 t3 t4 hd h1 h3).elim
  · exact (forbidChain Kc hc H.toIsHull s t2 t3 t4 t1 hd h2 h4).elim

private theorem masks5 : ∀ b1 b2 b3 b4 b5 : Bool,
    ([b5, b4, b3, b2, b1] : List Bool).count true ≤ 2 ∨
      (b1 = true ∧ b2 = true ∧ b3 = true) ∨
      (b2 = true ∧ b3 = true ∧ b4 = true) ∨
      (b3 = true ∧ b4 = true ∧ b5 = true) ∨
      (b4 = true ∧ b5 = true ∧ b1 = true) ∨
      (b5 = true ∧ b1 = true ∧ b2 = true) ∨
      (b1 = true ∧ b2 = true ∧ b4 = true) ∨
      (b2 = true ∧ b3 = true ∧ b5 = true) ∨
      (b3 = true ∧ b4 = true ∧ b1 = true) ∨
      (b4 = true ∧ b5 = true ∧ b2 = true) ∨
      (b5 = true ∧ b1 = true ∧ b3 = true) := by
  intro b1 b2 b3 b4 b5
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide +kernel

theorem word5 (K : Certificate c0 fiveShape)
    (match4 : ∀ b, (T.nbr b).card = 4 → ((T.nbr b).filter (fun a => (T.nbr a).card = 4)).card ≤ 1)
    (hc : c0 < 1) (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {v u : Fin N}
    (e : T.edge v u) (hd : (T.nbr v).card = 5) : (T.word v u).count 4 ≤ 2 := by
  have r := H.reg
  have t (i : Nat) : T.Tri v (T.ringAt v u (i+1)) (T.ringAt v u i) := by
    rw [Atlas.ringAt_succ]; exact (r.corner (r.rev (Atlas.ringAt_edge r e i))).rot
  have endRing := Atlas.ringAt_add_card r e 0
  rw [Nat.zero_add, hd] at endRing
  let a1 := T.ringAt v u 4
  let a2 := T.ringAt v u 3
  let a3 := T.ringAt v u 2
  let a4 := T.ringAt v u 1
  let a5 := T.ringAt v u 0
  have t1 : T.Tri v a1 a2 := t 3
  have t2 : T.Tri v a2 a3 := t 2
  have t3 : T.Tri v a3 a4 := t 1
  have t4 : T.Tri v a4 a5 := t 0
  have last := t 4
  rw [show 4 + 1 = 5 by decide,endRing] at last
  have t5 : T.Tri v a5 a1 := last
  have W : T.word v u = [(T.nbr a5).card, (T.nbr a4).card, (T.nbr a3).card, (T.nbr a2).card, (T.nbr a1).card] := by
    unfold Atlas.word; rw [hd]; rfl
  have m := masks5 ((T.nbr a1).card == 4) ((T.nbr a2).card == 4) ((T.nbr a3).card == 4) ((T.nbr a4).card == 4) ((T.nbr a5).card == 4)
  simp only [beq_iff_eq] at m
  rcases m with ok | ⟨h1,h2,h3⟩ | ⟨h2,h3,h4⟩ | ⟨h3,h4,h5⟩ | ⟨h4,h5,h1⟩ | ⟨h5,h1,h2⟩ | ⟨h1,h2,h4⟩ | ⟨h2,h3,h5⟩ | ⟨h3,h4,h1⟩ | ⟨h4,h5,h2⟩ | ⟨h5,h1,h3⟩
  · rw [W]; simpa [List.count_cons] using ok
  · have ne : a1 ≠ a3 := fun h => (by decide : 4 ≠ 2) (Atlas.ringAt_injOn r e
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h)
    exact (two_four (match4 a2 h2) (r.rev t1.uy) t2.uy h1 h3 ne).elim
  · have ne : a2 ≠ a4 := fun h => (by decide : 3 ≠ 1) (Atlas.ringAt_injOn r e
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h)
    exact (two_four (match4 a3 h3) (r.rev t2.uy) t3.uy h2 h4 ne).elim
  · have ne : a3 ≠ a5 := fun h => (by decide : 2 ≠ 0) (Atlas.ringAt_injOn r e
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h)
    exact (two_four (match4 a4 h4) (r.rev t3.uy) t4.uy h3 h5 ne).elim
  · have ne : a4 ≠ a1 := fun h => (by decide : 1 ≠ 4) (Atlas.ringAt_injOn r e
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h)
    exact (two_four (match4 a5 h5) (r.rev t4.uy) t5.uy h4 h1 ne).elim
  · have ne : a5 ≠ a2 := fun h => (by decide : 0 ≠ 3) (Atlas.ringAt_injOn r e
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h)
    exact (two_four (match4 a1 h1) (r.rev t5.uy) t1.uy h5 h2 ne).elim
  · exact (forbidFive K hc H.toIsHull s t1 t2 t3 t4 t5 hd h1 h2 h4).elim
  · exact (forbidFive K hc H.toIsHull s t2 t3 t4 t5 t1 hd h2 h3 h5).elim
  · exact (forbidFive K hc H.toIsHull s t3 t4 t5 t1 t2 hd h3 h4 h1).elim
  · exact (forbidFive K hc H.toIsHull s t4 t5 t1 t2 t3 hd h4 h5 h2).elim
  · exact (forbidFive K hc H.toIsHull s t5 t1 t2 t3 t4 hd h5 h1 h3).elim

private theorem masks6 : ∀ b1 b2 b3 b4 b5 b6 : Bool,
    ([b6, b5, b4, b3, b2, b1] : List Bool).count true ≤ 3 ∨
      (b1 = true ∧ b2 = true ∧ b3 = true) ∨
      (b2 = true ∧ b3 = true ∧ b4 = true) ∨
      (b3 = true ∧ b4 = true ∧ b5 = true) ∨
      (b4 = true ∧ b5 = true ∧ b6 = true) ∨
      (b5 = true ∧ b6 = true ∧ b1 = true) ∨
      (b6 = true ∧ b1 = true ∧ b2 = true) ∨
      (b1 = true ∧ b2 = true ∧ b4 = true ∧ b5 = true) ∨
      (b2 = true ∧ b3 = true ∧ b5 = true ∧ b6 = true) ∨
      (b3 = true ∧ b4 = true ∧ b6 = true ∧ b1 = true) := by
  intro b1 b2 b3 b4 b5 b6
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide +kernel

theorem word6 (K : Certificate c0 sixShape)
    (match4 : ∀ b, (T.nbr b).card = 4 → ((T.nbr b).filter (fun a => (T.nbr a).card = 4)).card ≤ 1)
    (hc : c0 < 1) (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {v u : Fin N}
    (e : T.edge v u) (hd : (T.nbr v).card = 6) : (T.word v u).count 4 ≤ 3 := by
  have r := H.reg
  have t (i : Nat) : T.Tri v (T.ringAt v u (i+1)) (T.ringAt v u i) := by
    rw [Atlas.ringAt_succ]; exact (r.corner (r.rev (Atlas.ringAt_edge r e i))).rot
  have endRing := Atlas.ringAt_add_card r e 0
  rw [Nat.zero_add, hd] at endRing
  let a1 := T.ringAt v u 5
  let a2 := T.ringAt v u 4
  let a3 := T.ringAt v u 3
  let a4 := T.ringAt v u 2
  let a5 := T.ringAt v u 1
  let a6 := T.ringAt v u 0
  have t1 : T.Tri v a1 a2 := t 4
  have t2 : T.Tri v a2 a3 := t 3
  have t3 : T.Tri v a3 a4 := t 2
  have t4 : T.Tri v a4 a5 := t 1
  have t5 : T.Tri v a5 a6 := t 0
  have last := t 5
  rw [show 5 + 1 = 6 by decide,endRing] at last
  have t6 : T.Tri v a6 a1 := last
  have W : T.word v u = [(T.nbr a6).card, (T.nbr a5).card, (T.nbr a4).card, (T.nbr a3).card, (T.nbr a2).card, (T.nbr a1).card] := by
    unfold Atlas.word; rw [hd]; rfl
  have m := masks6 ((T.nbr a1).card == 4) ((T.nbr a2).card == 4) ((T.nbr a3).card == 4) ((T.nbr a4).card == 4) ((T.nbr a5).card == 4) ((T.nbr a6).card == 4)
  simp only [beq_iff_eq] at m
  rcases m with ok | ⟨h1,h2,h3⟩ | ⟨h2,h3,h4⟩ | ⟨h3,h4,h5⟩ | ⟨h4,h5,h6⟩ | ⟨h5,h6,h1⟩ | ⟨h6,h1,h2⟩ | ⟨h1,h2,h4,h5⟩ | ⟨h2,h3,h5,h6⟩ | ⟨h3,h4,h6,h1⟩
  · rw [W]; simpa [List.count_cons] using ok
  · have ne : a1 ≠ a3 := fun h => (by decide : 5 ≠ 3) (Atlas.ringAt_injOn r e
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h)
    exact (two_four (match4 a2 h2) (r.rev t1.uy) t2.uy h1 h3 ne).elim
  · have ne : a2 ≠ a4 := fun h => (by decide : 4 ≠ 2) (Atlas.ringAt_injOn r e
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h)
    exact (two_four (match4 a3 h3) (r.rev t2.uy) t3.uy h2 h4 ne).elim
  · have ne : a3 ≠ a5 := fun h => (by decide : 3 ≠ 1) (Atlas.ringAt_injOn r e
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h)
    exact (two_four (match4 a4 h4) (r.rev t3.uy) t4.uy h3 h5 ne).elim
  · have ne : a4 ≠ a6 := fun h => (by decide : 2 ≠ 0) (Atlas.ringAt_injOn r e
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h)
    exact (two_four (match4 a5 h5) (r.rev t4.uy) t5.uy h4 h6 ne).elim
  · have ne : a5 ≠ a1 := fun h => (by decide : 1 ≠ 5) (Atlas.ringAt_injOn r e
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h)
    exact (two_four (match4 a6 h6) (r.rev t5.uy) t6.uy h5 h1 ne).elim
  · have ne : a6 ≠ a2 := fun h => (by decide : 0 ≠ 4) (Atlas.ringAt_injOn r e
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h)
    exact (two_four (match4 a1 h1) (r.rev t6.uy) t1.uy h6 h2 ne).elim
  · exact (forbidSix K hc H.toIsHull s t1 t2 t3 t4 t5 t6 hd h1 h2 h4 h5).elim
  · exact (forbidSix K hc H.toIsHull s t2 t3 t4 t5 t6 t1 hd h2 h3 h5 h6).elim
  · exact (forbidSix K hc H.toIsHull s t3 t4 t5 t6 t1 t2 hd h3 h4 h6 h1).elim

structure Certificates (c0 : ℝ) where
  face : Certificate c0 faceShape
  chain : Certificate c0 chainShape
  five : Certificate c0 fiveShape
  six : Certificate c0 sixShape

/-- All three conclusions for any starting neighbour, and the equivalent
unordered form used by a search which binds only part of the link. -/
theorem Certificates.caps (C : Certificates c0) (hc : c0 < 1) (H : IsHullA τ T c0 Y R g)
    (s : Sep c0 Y) :
    (∀ v u, T.edge v u → ∀ d ∈ [4,5,6], (T.nbr v).card = d → (T.word v u).count 4 ≤ d-3) ∧
    (∀ v, ∀ d ∈ [4,5,6], (T.nbr v).card = d →
      ((T.nbr v).filter (fun x => (T.nbr x).card = 4)).card ≤ d-3) := by
  have start (v : Fin N) : ∃ u, T.edge v u := by
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by have := H.reg.degree v; omega)
    exact ⟨u,Atlas.mem_nbr.mp hu⟩
  have match4 v (h : (T.nbr v).card = 4) : ((T.nbr v).filter (fun x => (T.nbr x).card = 4)).card ≤ 1 := by
    obtain ⟨u,e⟩ := start v
    rw [← count_word H.reg e]; exact word4 C.face C.chain hc H s e h
  have W v u (e : T.edge v u) (d : Nat) (m : d ∈ [4,5,6]) (h : (T.nbr v).card = d) :
      (T.word v u).count 4 ≤ d-3 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl
    · exact word4 C.face C.chain hc H s e h
    · exact word5 C.five match4 hc H s e h
    · exact word6 C.six match4 hc H s e h
  refine ⟨W,?_⟩
  intro v d m h
  obtain ⟨u,e⟩ := start v
  rw [← count_word H.reg e]; exact W v u e d m h

/-- Table consumed by the forbidden-word dictionary. -/
def cap (d : Nat) : Nat := if d ∈ [4,5,6] then d-3 else d

theorem Certificates.neighbours (C : Certificates c0) (hc : c0 < 1)
    (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (v : Fin N) :
    ((T.nbr v).filter (fun u => (T.nbr u).card = 4)).card ≤ cap (T.nbr v).card := by
  unfold cap
  split_ifs with m
  · exact (C.caps hc H s).2 v _ m rfl
  · exact Finset.card_filter_le _ _

end
end Lines.Fours
#print axioms Lines.Fours.Certificates.caps
