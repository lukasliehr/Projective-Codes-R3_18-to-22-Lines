import Lines.FourFan

/-! # Three vertices with four neighbours, joined to each other

`forbidFace`: a triangle whose three corners have four neighbours does not occur, if there is a certificate. -/

namespace Lines.Fours
open Tammes Hull27 Star
open scoped Classical
noncomputable section

def faceShape : Shape :=
  ⟨[(0, 1, 2), (5, 2, 1), (0, 2, 3), (5, 3, 2), (0, 3, 4), (0, 4, 1), (5, 1, 4)],
   [(0, [1, 2, 3, 4]), (1, [0, 4, 5, 2]), (2, [0, 1, 5, 3])]⟩

theorem forbidFace {N : Nat} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}
    (K : Certificate c0 faceShape) (hc : c0 < 1) (H : IsHull T c0 Y R g) (s : Sep c0 Y)
    {v a1 a2 a3 a4 : Fin N}
    (t1 : T.Tri v a1 a2)
    (t2 : T.Tri v a2 a3)
    (t3 : T.Tri v a3 a4)
    (t4 : T.Tri v a4 a1)
    (d0 : (T.nbr v).card = 4)
    (d1 : (T.nbr a1).card = 4)
    (d2 : (T.nbr a2).card = 4)
    : False := by
  have p1 := exterior H.reg t4 t1 d1
  have p2 := exterior H.reg t1 t2 d2
  have u1 := H.reg.corner (H.reg.rev t1.uy)
  have u2 := H.reg.corner (H.reg.rev t2.uy)
  rw [← p2] at u2
  have u4 := H.reg.corner (H.reg.rev t4.uy)
  rw [p1] at u4
  let label : Nat → Fin N
    | 0 => v
    | 1 => a1
    | 2 => a2
    | 3 => a3
    | 4 => a4
    | 5 => (T.turn a2 a1)
    | _ => v
  have h0 := sum_angles H t1.xu
  simp only [d0,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t1.a.next,t2.a.next,t3.a.next] at h0
  have h1 := sum_angles H t4.yx
  simp only [d1,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t4.c.next,u4.a.next,u1.b.next] at h1
  have h2 := sum_angles H t1.yx
  simp only [d2,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    lk_succ,lk_zero,t1.c.next,u1.a.next,u2.b.next] at h2
  apply K.false_of faceShape hc H s label
  · intro f hf
    simp only [faceShape, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact t1
    · exact u1.rot.rot
    · exact t2
    · exact u2.rot.rot
    · exact t3
    · exact t4
    · exact u4.rot.rot
  · intro p hp
    simp only [faceShape, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simpa [angle,label,add_assoc] using h0
    · simpa [angle,label,add_assoc] using h1
    · simpa [angle,label,add_assoc] using h2

end
end Lines.Fours
