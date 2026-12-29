import Lines.FourFan

/-! # The triangles outside a sector of a vertex with five neighbours -/

namespace Lines.Fours
open Tammes Hull27 Star
variable {N : Nat} {T : Atlas N}

/-- The two outside neighbours of a five bound its remaining face. -/
theorem exteriorFive (r : T.Regular) {v a b c : Fin N} (t : T.Tri v a b)
    (u : T.Tri v b c) (h : (T.nbr b).card = 5) : T.Tri b (T.turn b a) (T.turn c b) := by
  have k := lk_last r (r.rev t.yx)
  rw [h] at k
  change lk T b v (3 + 1) = lk T v b (0 + 1) at k
  simp only [lk_succ,lk_zero,t.c.next,u.a.next] at k
  have left := r.corner (r.rev (r.corner (r.rev t.uy)).yx)
  have right := r.corner (r.rev u.uy)
  have e := turn_inj r (r.rev left.yx) right.uy (k.trans right.b.next.symm)
  rwa [e] at left

end Lines.Fours
