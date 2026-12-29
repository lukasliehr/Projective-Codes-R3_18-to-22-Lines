import Lines.FourPatch

/-! # Certificates for a patch of triangles around one vertex or one edge

`Shape`: the triangles of a patch and the numbers of neighbours of its inner vertices. `Certificate`: weights for which the inequality of `Lines/FourPatch.lean` cannot hold.
`Certificate.false_of`: so the patch does not occur in the hull. -/

namespace Lines.Fours
open Tammes Hull27 Star
open scoped Classical
noncomputable section
variable {N : Nat} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

structure Shape where
  faces : List Face
  stars : List Link

def darts (f : Face) : List Dart := [(f.1,f.2.1),(f.2.1,f.2.2),(f.2.2,f.1)]
def Data.fits (D : Data) (P : Shape) : Bool :=
  D.faces.all (fun p => P.faces.contains p.1) &&
  D.stars.all (fun p => P.stars.contains p.1) &&
  D.convex.all (fun p => P.faces.any fun f => (darts f).contains p.1)

structure Certificate (c0 : ℝ) (P : Shape) where
  data : Data
  balance : data.balanced = true
  fits : data.fits P = true
  rows : ∀ p ∈ data.faces, Holds c0 p.2
  gap : (data.faces.map fun p => (p.2.2.2.2 : ℝ) / 65536).sum <
           (data.stars.map fun p => (p.2 : ℝ) * (2 * Real.pi)).sum

theorem Certificate.false_of (P : Shape) (C : Certificate c0 P) (hc : c0 < 1)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Nat → Fin N)
    (faces : ∀ f ∈ P.faces, T.Tri (v f.1) (v f.2.1) (v f.2.2))
    (stars : ∀ p ∈ P.stars, angle (R := R) (g := g) v p = 2 * Real.pi) : False := by
  have fit := C.fits
  simp only [Data.fits,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    List.any_eq_true] at fit
  apply C.data.exclude H s v hc C.balance C.gap C.rows
  · exact fun p hp => faces _ (fit.1.1 p hp)
  · exact fun p hp => stars _ (fit.1.2 p hp)
  · intro p hp
    obtain ⟨f,hf,he⟩ := fit.2 p hp
    have t := faces f hf
    rcases (show p.1 = (f.1,f.2.1) ∨ p.1 = (f.2.1,f.2.2) ∨ p.1 = (f.2.2,f.1) by
      simpa [darts] using he) with e | e | e <;> rw [e]
    exacts [t.xu,t.uy,t.yx]

/-- At a four the left and right exterior faces share the fourth neighbour. -/
theorem exterior (r : T.Regular) {v a b c : Fin N} (t : T.Tri v a b)
    (u : T.Tri v b c) (h : (T.nbr b).card = 4) : T.turn b a = T.turn c b := by
  have e := r.rev t.yx
  have k := lk_last r e
  rw [h] at k
  change lk T b v (2 + 1) = lk T v b (0 + 1) at k
  simp only [lk_succ,lk_zero,t.c.next,u.a.next] at k
  have q := r.corner (r.rev u.uy)
  exact turn_inj r (r.rev (r.corner (r.rev t.uy)).yx) q.uy (k.trans q.b.next.symm)

/-- Unrolling an angle sum starts from the actual cyclic turn. -/
theorem sum_angles (H : IsHull T c0 Y R g) {v a : Fin N} (e : T.edge v a) :
    ∑ i ∈ Finset.range (T.nbr v).card,
      (om (R v (lk T v a i)) (g v (lk T v a i)) +
       om (R (lk T v a i) v) (g (lk T v a i) v)) = 2 * Real.pi :=
  (sum_lk H.reg e _).symm.trans (H.sum v)

end
end Lines.Fours
