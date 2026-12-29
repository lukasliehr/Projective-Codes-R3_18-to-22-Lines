import Lines.FourFan

/-! # A vertex with six neighbours, among them two pairs of adjacent ones with four neighbours, on opposite sides

`forbidSix`: this does not occur, if there is a certificate. -/

namespace Lines.Fours
open Tammes Hull27 Star
open scoped Classical
noncomputable section

def sixShape : Shape :=
  ⟨[(0, 1, 2), (7, 2, 1), (0, 2, 3), (7, 3, 2), (0, 3, 4), (10, 4, 3), (0, 4, 5), (10, 5, 4), (0, 5, 6), (10, 6, 5), (0, 6, 1), (7, 1, 6)],
   [(0, [1, 2, 3, 4, 5, 6]), (1, [0, 6, 7, 2]), (2, [0, 1, 7, 3]), (4, [0, 3, 10, 5]), (5, [0, 4, 10, 6])]⟩

theorem forbidSix {N : Nat} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}
    (K : Certificate c0 sixShape) (hc : c0 < 1) (H : IsHull T c0 Y R g) (s : Sep c0 Y)
    {v a1 a2 a3 a4 a5 a6 : Fin N}
    (t1 : T.Tri v a1 a2)
    (t2 : T.Tri v a2 a3)
    (t3 : T.Tri v a3 a4)
    (t4 : T.Tri v a4 a5)
    (t5 : T.Tri v a5 a6)
    (t6 : T.Tri v a6 a1)
    (d0 : (T.nbr v).card = 6)
    (d1 : (T.nbr a1).card = 4)
    (d2 : (T.nbr a2).card = 4)
    (d4 : (T.nbr a4).card = 4)
    (d5 : (T.nbr a5).card = 4)
    : False := by
  have p1 := exterior H.reg t6 t1 d1
  have p2 := exterior H.reg t1 t2 d2
  have p4 := exterior H.reg t3 t4 d4
  have p5 := exterior H.reg t4 t5 d5
  have u1 := H.reg.corner (H.reg.rev t1.uy)
  have u2 := H.reg.corner (H.reg.rev t2.uy)
  rw [← p2] at u2
  have u3 := H.reg.corner (H.reg.rev t3.uy)
  have u4 := H.reg.corner (H.reg.rev t4.uy)
  rw [← p4] at u4
  have u5 := H.reg.corner (H.reg.rev t5.uy)
  rw [← p5, ← p4] at u5
  have u6 := H.reg.corner (H.reg.rev t6.uy)
  rw [p1] at u6
  let label : Nat → Fin N
    | 0 => v
    | 1 => a1
    | 2 => a2
    | 3 => a3
    | 4 => a4
    | 5 => a5
    | 6 => a6
    | 7 => (T.turn a2 a1)
    | 10 => (T.turn a4 a3)
    | _ => v
  have h0 := sum_angles H t1.xu
  simp only [d0,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t1.a.next,t2.a.next,t3.a.next,t4.a.next,t5.a.next] at h0
  have h1 := sum_angles H t6.yx
  simp only [d1,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t6.c.next,u6.a.next,u1.b.next] at h1
  have h2 := sum_angles H t1.yx
  simp only [d2,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t1.c.next,u1.a.next,u2.b.next] at h2
  have h4 := sum_angles H t3.yx
  simp only [d4,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t3.c.next,u3.a.next,u4.b.next] at h4
  have h5 := sum_angles H t4.yx
  simp only [d5,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t4.c.next,u4.a.next,u5.b.next] at h5
  apply K.false_of sixShape hc H s label
  · intro f hf
    simp only [sixShape, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact t1
    · exact u1.rot.rot
    · exact t2
    · exact u2.rot.rot
    · exact t3
    · exact u3.rot.rot
    · exact t4
    · exact u4.rot.rot
    · exact t5
    · exact u5.rot.rot
    · exact t6
    · exact u6.rot.rot
  · intro p hp
    simp only [sixShape, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · simpa [angle,label,add_assoc] using h0
    · simpa [angle,label,add_assoc] using h1
    · simpa [angle,label,add_assoc] using h2
    · simpa [angle,label,add_assoc] using h4
    · simpa [angle,label,add_assoc] using h5

end
end Lines.Fours
