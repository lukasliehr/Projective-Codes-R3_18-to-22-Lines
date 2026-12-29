import Lines.FourFan

/-! # A vertex with four neighbours, two opposite ones of which also have four neighbours

`forbidChain`: this does not occur, if there is a certificate. -/

namespace Lines.Fours
open Tammes Hull27 Star
open scoped Classical
noncomputable section

def chainShape : Shape :=
  ⟨[(0, 1, 2), (5, 2, 1), (0, 2, 3), (7, 3, 2), (0, 3, 4), (7, 4, 3), (0, 4, 1), (5, 1, 4)],
   [(0, [1, 2, 3, 4]), (1, [0, 4, 5, 2]), (3, [0, 2, 7, 4])]⟩

theorem forbidChain {N : Nat} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}
    (K : Certificate c0 chainShape) (hc : c0 < 1) (H : IsHull T c0 Y R g) (s : Sep c0 Y)
    {v a1 a2 a3 a4 : Fin N}
    (t1 : T.Tri v a1 a2)
    (t2 : T.Tri v a2 a3)
    (t3 : T.Tri v a3 a4)
    (t4 : T.Tri v a4 a1)
    (d0 : (T.nbr v).card = 4)
    (d1 : (T.nbr a1).card = 4)
    (d3 : (T.nbr a3).card = 4)
    : False := by
  have p1 := exterior H.reg t4 t1 d1
  have p3 := exterior H.reg t2 t3 d3
  have u1 := H.reg.corner (H.reg.rev t1.uy)
  have u2 := H.reg.corner (H.reg.rev t2.uy)
  have u3 := H.reg.corner (H.reg.rev t3.uy)
  rw [← p3] at u3
  have u4 := H.reg.corner (H.reg.rev t4.uy)
  rw [p1] at u4
  let label : Nat → Fin N
    | 0 => v
    | 1 => a1
    | 2 => a2
    | 3 => a3
    | 4 => a4
    | 5 => (T.turn a2 a1)
    | 7 => (T.turn a3 a2)
    | _ => v
  have h0 := sum_angles H t1.xu
  simp only [d0,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t1.a.next,t2.a.next,t3.a.next] at h0
  have h1 := sum_angles H t4.yx
  simp only [d1,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t4.c.next,u4.a.next,u1.b.next] at h1
  have h3 := sum_angles H t2.yx
  simp only [d3,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t2.c.next,u2.a.next,u3.b.next] at h3
  apply K.false_of chainShape hc H s label
  · intro f hf
    simp only [chainShape, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact t1
    · exact u1.rot.rot
    · exact t2
    · exact u2.rot.rot
    · exact t3
    · exact u3.rot.rot
    · exact t4
    · exact u4.rot.rot
  · intro p hp
    simp only [chainShape, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simpa [angle,label,add_assoc] using h0
    · simpa [angle,label,add_assoc] using h1
    · simpa [angle,label,add_assoc] using h3

end
end Lines.Fours
