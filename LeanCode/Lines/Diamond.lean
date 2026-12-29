import Lines.Fours
import Lines.FourSector

/-! A diamond consists of the two faces on opposite sides of one edge.
The four developed patches cover the placements of two fours and two fives.
Three fours already violate the matching rule. -/

namespace Lines.Fours
open Tammes Hull27 Star
noncomputable section
variable {N : Nat} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c0 : ℝ} {Y : Fin N → V}
  {R g : Fin N → Fin N → ℝ}

def shape4550 : Shape :=
  ⟨[(0, 1, 2), (8, 2, 1), (0, 2, 3), (6, 3, 2), (2, 8, 6), (0, 3, 4), (7, 4, 3), (3, 6, 7), (0, 4, 1), (8, 1, 4)],
   [(0, [1, 2, 3, 4]), (1, [0, 4, 8, 2]), (2, [0, 1, 8, 6, 3]), (3, [0, 2, 6, 7, 4])]⟩

theorem forbid4550 (K : Certificate c0 shape4550) (hc : c0 < 1)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) {v a1 a2 a3 : Fin N}
    (t1 : T.Tri v a1 a2) (t2 : T.Tri v a2 a3)
    (d0 : (T.nbr v).card = 4)
    (d1 : (T.nbr a1).card = 4)
    (d2 : (T.nbr a2).card = 5)
    (d3 : (T.nbr a3).card = 5)
    : False := by
  let a4 := lk T v a1 3
  have t3 : T.Tri v a3 a4 := by
    have h := lk_tri H.reg t1.xu 2
    change T.Tri v (lk T v a1 (1+1)) a4 at h
    simpa only [lk_succ,lk_zero,t1.a.next,t2.a.next] using h
  have t4 : T.Tri v a4 a1 := by
    have h := lk_tri H.reg t1.xu 3
    have close := lk_card0 H.reg t1.xu
    rw [d0] at close; rw [show 3+1 = 4 by decide, close] at h
    exact h
  have p1 := exterior H.reg t4 t1 d1
  have u1 := H.reg.corner (H.reg.rev t1.uy)
  have u2 := H.reg.corner (H.reg.rev t2.uy)
  have u3 := H.reg.corner (H.reg.rev t3.uy)
  have u4 := H.reg.corner (H.reg.rev t4.uy)
  rw [p1] at u4
  have f2 := exteriorFive H.reg t1 t2 d2
  have f3 := exteriorFive H.reg t2 t3 d3
  let label : Nat → Fin N
    | 0 => v
    | 1 => a1
    | 2 => a2
    | 3 => a3
    | 4 => a4
    | 8 => (T.turn a2 a1)
    | 6 => (T.turn a3 a2)
    | 7 => (T.turn a4 a3)
    | _ => v
  have h0 := sum_angles H t1.xu
  simp only [d0,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t1.a.next,t2.a.next,t3.a.next] at h0
  have h1 := sum_angles H t4.yx
  simp only [d1,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t4.c.next,u4.a.next,u1.b.next] at h1
  have h2 := sum_angles H t1.yx
  simp only [d2,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t1.c.next,f2.a.next,u2.b.next] at h2
  have h3 := sum_angles H t2.yx
  simp only [d3,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t2.c.next,f3.a.next,u3.b.next] at h3
  apply K.false_of shape4550 hc H s label
  · intro f hf
    simp only [shape4550, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact t1
    · exact u1.rot.rot
    · exact t2
    · exact u2.rot.rot
    · exact f2
    · exact t3
    · exact u3.rot.rot
    · exact f3
    · exact t4
    · exact u4.rot.rot
  · intro p hp
    simp only [shape4550, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simpa [angle,label,add_assoc] using h0
    · simpa [angle,label,add_assoc] using h1
    · simpa [angle,label,add_assoc] using h2
    · simpa [angle,label,add_assoc] using h3

def shape5540 : Shape :=
  ⟨[(0, 1, 2), (5, 2, 1), (1, 8, 5), (0, 2, 3), (6, 3, 2), (2, 5, 6), (0, 3, 4), (6, 4, 3), (0, 4, 1), (8, 1, 4)],
   [(0, [1, 2, 3, 4]), (1, [0, 4, 8, 5, 2]), (2, [0, 1, 5, 6, 3]), (3, [0, 2, 6, 4])]⟩

theorem forbid5540 (K : Certificate c0 shape5540) (hc : c0 < 1)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) {v a1 a2 a3 : Fin N}
    (t1 : T.Tri v a1 a2) (t2 : T.Tri v a2 a3)
    (d0 : (T.nbr v).card = 4)
    (d1 : (T.nbr a1).card = 5)
    (d2 : (T.nbr a2).card = 5)
    (d3 : (T.nbr a3).card = 4)
    : False := by
  let a4 := lk T v a1 3
  have t3 : T.Tri v a3 a4 := by
    have h := lk_tri H.reg t1.xu 2
    change T.Tri v (lk T v a1 (1+1)) a4 at h
    simpa only [lk_succ,lk_zero,t1.a.next,t2.a.next] using h
  have t4 : T.Tri v a4 a1 := by
    have h := lk_tri H.reg t1.xu 3
    have close := lk_card0 H.reg t1.xu
    rw [d0] at close; rw [show 3+1 = 4 by decide, close] at h
    exact h
  have p3 := exterior H.reg t2 t3 d3
  have u1 := H.reg.corner (H.reg.rev t1.uy)
  have u2 := H.reg.corner (H.reg.rev t2.uy)
  have u3 := H.reg.corner (H.reg.rev t3.uy)
  rw [← p3] at u3
  have u4 := H.reg.corner (H.reg.rev t4.uy)
  have f1 := exteriorFive H.reg t4 t1 d1
  have f2 := exteriorFive H.reg t1 t2 d2
  let label : Nat → Fin N
    | 0 => v
    | 1 => a1
    | 2 => a2
    | 3 => a3
    | 4 => a4
    | 5 => (T.turn a2 a1)
    | 6 => (T.turn a3 a2)
    | 8 => (T.turn a1 a4)
    | _ => v
  have h0 := sum_angles H t1.xu
  simp only [d0,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t1.a.next,t2.a.next,t3.a.next] at h0
  have h1 := sum_angles H t4.yx
  simp only [d1,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t4.c.next,f1.a.next,u1.b.next] at h1
  have h2 := sum_angles H t1.yx
  simp only [d2,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t1.c.next,f2.a.next,u2.b.next] at h2
  have h3 := sum_angles H t2.yx
  simp only [d3,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t2.c.next,u3.b.next] at h3
  apply K.false_of shape5540 hc H s label
  · intro f hf
    simp only [shape5540, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact t1
    · exact u1.rot.rot
    · exact f1
    · exact t2
    · exact u2.rot.rot
    · exact f2
    · exact t3
    · exact u3.rot.rot
    · exact t4
    · exact u4.rot.rot
  · intro p hp
    simp only [shape5540, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simpa [angle,label,add_assoc] using h0
    · simpa [angle,label,add_assoc] using h1
    · simpa [angle,label,add_assoc] using h2
    · simpa [angle,label,add_assoc] using h3

def shape5450 : Shape :=
  ⟨[(0, 1, 2), (5, 2, 1), (1, 8, 5), (0, 2, 3), (5, 3, 2), (0, 3, 4), (7, 4, 3), (3, 5, 7), (0, 4, 1), (8, 1, 4)],
   [(0, [1, 2, 3, 4]), (1, [0, 4, 8, 5, 2]), (2, [0, 1, 5, 3]), (3, [0, 2, 5, 7, 4])]⟩

theorem forbid5450 (K : Certificate c0 shape5450) (hc : c0 < 1)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) {v a1 a2 a3 : Fin N}
    (t1 : T.Tri v a1 a2) (t2 : T.Tri v a2 a3)
    (d0 : (T.nbr v).card = 4)
    (d1 : (T.nbr a1).card = 5)
    (d2 : (T.nbr a2).card = 4)
    (d3 : (T.nbr a3).card = 5)
    : False := by
  let a4 := lk T v a1 3
  have t3 : T.Tri v a3 a4 := by
    have h := lk_tri H.reg t1.xu 2
    change T.Tri v (lk T v a1 (1+1)) a4 at h
    simpa only [lk_succ,lk_zero,t1.a.next,t2.a.next] using h
  have t4 : T.Tri v a4 a1 := by
    have h := lk_tri H.reg t1.xu 3
    have close := lk_card0 H.reg t1.xu
    rw [d0] at close; rw [show 3+1 = 4 by decide, close] at h
    exact h
  have p2 := exterior H.reg t1 t2 d2
  have u1 := H.reg.corner (H.reg.rev t1.uy)
  have u2 := H.reg.corner (H.reg.rev t2.uy)
  rw [← p2] at u2
  have u3 := H.reg.corner (H.reg.rev t3.uy)
  have u4 := H.reg.corner (H.reg.rev t4.uy)
  have f1 := exteriorFive H.reg t4 t1 d1
  have f3 := exteriorFive H.reg t2 t3 d3
  rw [← p2] at f3
  let label : Nat → Fin N
    | 0 => v
    | 1 => a1
    | 2 => a2
    | 3 => a3
    | 4 => a4
    | 5 => (T.turn a2 a1)
    | 7 => (T.turn a4 a3)
    | 8 => (T.turn a1 a4)
    | _ => v
  have h0 := sum_angles H t1.xu
  simp only [d0,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t1.a.next,t2.a.next,t3.a.next] at h0
  have h1 := sum_angles H t4.yx
  simp only [d1,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t4.c.next,f1.a.next,u1.b.next] at h1
  have h2 := sum_angles H t1.yx
  simp only [d2,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t1.c.next,u2.b.next] at h2
  have h3 := sum_angles H t2.yx
  simp only [d3,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t2.c.next,u2.a.next,f3.a.next,u3.b.next] at h3
  apply K.false_of shape5450 hc H s label
  · intro f hf
    simp only [shape5450, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact t1
    · exact u1.rot.rot
    · exact f1
    · exact t2
    · exact u2.rot.rot
    · exact t3
    · exact u3.rot.rot
    · exact f3
    · exact t4
    · exact u4.rot.rot
  · intro p hp
    simp only [shape5450, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simpa [angle,label,add_assoc] using h0
    · simpa [angle,label,add_assoc] using h1
    · simpa [angle,label,add_assoc] using h2
    · simpa [angle,label,add_assoc] using h3

def shape45400 : Shape :=
  ⟨[(0, 1, 2), (10, 2, 1), (0, 2, 3), (7, 3, 2), (2, 10, 7), (0, 3, 4), (7, 4, 3), (0, 4, 5), (0, 5, 1), (10, 1, 5)],
   [(0, [1, 2, 3, 4, 5]), (1, [0, 5, 10, 2]), (2, [0, 1, 10, 7, 3]), (3, [0, 2, 7, 4])]⟩

theorem forbid45400 (K : Certificate c0 shape45400) (hc : c0 < 1)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) {v a1 a2 a3 : Fin N}
    (t1 : T.Tri v a1 a2) (t2 : T.Tri v a2 a3)
    (d0 : (T.nbr v).card = 5)
    (d1 : (T.nbr a1).card = 4)
    (d2 : (T.nbr a2).card = 5)
    (d3 : (T.nbr a3).card = 4)
    : False := by
  let a4 := lk T v a1 3
  let a5 := lk T v a1 4
  have t3 : T.Tri v a3 a4 := by
    have h := lk_tri H.reg t1.xu 2
    change T.Tri v (lk T v a1 (1+1)) a4 at h
    simpa only [lk_succ,lk_zero,t1.a.next,t2.a.next] using h
  have t4 : T.Tri v a4 a5 := by
    have h := lk_tri H.reg t1.xu 3
    exact h
  have t5 : T.Tri v a5 a1 := by
    have h := lk_tri H.reg t1.xu 4
    have close := lk_card0 H.reg t1.xu
    rw [d0] at close; rw [show 4+1 = 5 by decide, close] at h
    exact h
  have p1 := exterior H.reg t5 t1 d1
  have p3 := exterior H.reg t2 t3 d3
  have u1 := H.reg.corner (H.reg.rev t1.uy)
  have u2 := H.reg.corner (H.reg.rev t2.uy)
  have u3 := H.reg.corner (H.reg.rev t3.uy)
  rw [← p3] at u3
  have u5 := H.reg.corner (H.reg.rev t5.uy)
  rw [p1] at u5
  have f2 := exteriorFive H.reg t1 t2 d2
  let label : Nat → Fin N
    | 0 => v
    | 1 => a1
    | 2 => a2
    | 3 => a3
    | 4 => a4
    | 5 => a5
    | 10 => (T.turn a2 a1)
    | 7 => (T.turn a3 a2)
    | _ => v
  have h0 := sum_angles H t1.xu
  simp only [d0,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t1.a.next,t2.a.next,t3.a.next,t4.a.next] at h0
  have h1 := sum_angles H t5.yx
  simp only [d1,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t5.c.next,u5.a.next,u1.b.next] at h1
  have h2 := sum_angles H t1.yx
  simp only [d2,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t1.c.next,f2.a.next,u2.b.next] at h2
  have h3 := sum_angles H t2.yx
  simp only [d3,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t2.c.next,u3.b.next] at h3
  apply K.false_of shape45400 hc H s label
  · intro f hf
    simp only [shape45400, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact t1
    · exact u1.rot.rot
    · exact t2
    · exact u2.rot.rot
    · exact f2
    · exact t3
    · exact u3.rot.rot
    · exact t4
    · exact t5
    · exact u5.rot.rot
  · intro p hp
    simp only [shape45400, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simpa [angle,label,add_assoc] using h0
    · simpa [angle,label,add_assoc] using h1
    · simpa [angle,label,add_assoc] using h2
    · simpa [angle,label,add_assoc] using h3

structure Diamonds (c0 : ℝ) where
  mixedLeft : Certificate c0 shape4550
  mixedRight : Certificate c0 shape5540
  fours : Certificate c0 shape5450
  fives : Certificate c0 shape45400

private theorem threeFours {v a b : Fin N} (hm : ∀ x, (T.nbr x).card = 4 →
    ((T.nbr x).filter (fun u => (T.nbr u).card = 4)).card ≤ 1) (dv : (T.nbr v).card = 4)
    (a4 : (T.nbr a).card = 4) (b4 : (T.nbr b).card = 4) (ea : T.edge v a) (eb : T.edge v b)
    (ab : a ≠ b) : False := ab (Finset.card_le_one.mp (hm v dv)
      a (Finset.mem_filter.mpr ⟨Atlas.mem_nbr.mpr ea,a4⟩)
      b (Finset.mem_filter.mpr ⟨Atlas.mem_nbr.mpr eb,b4⟩))

theorem Diamonds.sum19 (K : Diamonds c0) (C : Certificates c0) (hc : c0 < 1)
    (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {v a b c : Fin N}
    (t : T.Tri v a b) (u : T.Tri v b c)
    (hv : 4 ≤ (T.nbr v).card) (ha : 4 ≤ (T.nbr a).card)
    (hb : 4 ≤ (T.nbr b).card) (hc' : 4 ≤ (T.nbr c).card) :
    19 ≤ (T.nbr v).card + (T.nbr a).card + (T.nbr b).card + (T.nbr c).card := by
  have hm x (hx : (T.nbr x).card = 4) : ((T.nbr x).filter fun z => (T.nbr z).card = 4).card ≤ 1 := by
    simpa [cap,hx] using C.neighbours hc H s x
  have ac : a ≠ c := by
    have q := H.reg.sides u.xu
    rw [u.a.next,t.c.next] at q
    exact Ne.symm q
  by_contra! h
  by_cases kv : (T.nbr v).card = 4 <;> by_cases ka : (T.nbr a).card = 4 <;> by_cases kb : (T.nbr b).card = 4 <;> by_cases kc : (T.nbr c).card = 4
  · exact threeFours hm kv ka kb t.xu u.xu (H.reg.ne t.uy)
  · exact threeFours hm kv ka kb t.xu u.xu (H.reg.ne t.uy)
  · exact threeFours hm kv ka kc t.xu (H.reg.rev u.yx) ac
  · exact forbid4550 K.mixedLeft hc H.toIsHull s t u kv ka (by omega) (by omega)
  · exact threeFours hm kv kb kc u.xu (H.reg.rev u.yx) (H.reg.ne u.uy)
  · exact forbid5450 K.fours hc H.toIsHull s t u kv (by omega) kb (by omega)
  · exact forbid5540 K.mixedRight hc H.toIsHull s t u kv (by omega) (by omega) kc
  · omega
  · exact threeFours hm kb ka kc (H.reg.rev t.uy) u.uy ac
  · exact forbid5540 K.mixedRight hc H.toIsHull s u.rot t.rot.rot kb (by omega) (by omega) ka
  · exact forbid45400 K.fives hc H.toIsHull s t u (by omega) ka (by omega) kc
  · omega
  · exact forbid4550 K.mixedLeft hc H.toIsHull s u.rot t.rot.rot kb kc (by omega) (by omega)
  · omega
  · omega
  · omega

end
end Lines.Fours
#print axioms Lines.Fours.Diamonds.sum19
