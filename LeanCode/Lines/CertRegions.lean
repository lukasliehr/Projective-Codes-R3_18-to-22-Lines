import Lines.CertRegion

/-! # A tree with exits in regions around several references

`ends_region` of `Lines/CertRegion.lean` for a configuration whose hull has several triangulations, all of the same type as the triangulation of the tree: each exit lies in a region of one of them. -/

noncomputable section
namespace Lines.Pair
open Tammes Tammes.CertK Lines Lines.LocK
open scoped RealInnerProductSpace

/-- a reference triangulation `G` of the best configuration, the renumberings that lead from the labels of the tree to those of `G`, and back, and the regions in the labels of `G` -/
structure RefR (N : ℕ) where
  G : ℕ
  D : List (ℕ × ℕ)
  B : List (List (Rg N))

variable {n N F : ℕ} [NeZero N] {EL : List (ℕ × ℕ)} {c0 : ℝ} (h : N = n + n)

/-- the test of the exits -/
def exitsQ (n : ℕ) (EL : List (ℕ × ℕ)) (As : List (RefR N)) (q : ℕ) (cn cd : ℤ) (tp : Fin N → Fin N → ℤ) (Ls : List ℕ) : Bool :=
  Ls.all fun Z => As.any fun A => A.D.any fun d => A.B.any fun B => regQ n EL B q cn cd tp d.2 Z

/-- **A tree with exits in regions of several references** of the same configuration `X`. -/
theorem ends_regions (h0 : 0 ≤ c0) (h1 : c0 < 1) (m : MapQ n F EL) {Ls : List ℕ} (t : Into h c0 F EL (rootQ EL.length) Ls) {G v w : ℕ} (i0 : isoQ n F G v w = true) {As : List (RefR N)}
    (iso : (As.all fun A => A.D.all fun d => isoQ n F A.G d.1 d.2) = true) {q : ℕ} {cn cd : ℤ} {tp : Fin N → Fin N → ℤ} (e : exitsQ n EL As q cn cd tp Ls = true) (hc : c0 = (cn : ℝ) / cd)
    {c : ℝ} (c1 : -1 ≤ c) (cc : c ≤ c0) {X : Fin n → V}
    (u : ∀ A ∈ As, ∀ B ∈ A.B, ∀ Z : Fin n → V, SepL c Z → NearR B q (full h (triQ N n A.G)) (fun i j => (tp i j : ℝ) / 10 ^ 24) (lift h Z) → CongruentL Z X) :
    SEndL h c0 c (full h (triQ N n G)) fun Y => CongruentL Y X := fun Y T R g s sep S Sh => by
  obtain ⟨Z, hZ, s', C⟩ := Into.exits h h0 h1 m t i0 (sep.mono cc) S Sh
  obtain ⟨A, hA, e'⟩ := List.any_eq_true.mp (List.all_eq_true.mp e Z hZ)
  obtain ⟨d, hd, e'⟩ := List.any_eq_true.mp e'
  obtain ⟨B, hB, e'⟩ := List.any_eq_true.mp e'
  obtain ⟨ρ, r, near⟩ := C.near_region h (List.all_eq_true.mp (List.all_eq_true.mp iso A hA) d hd) hc e'
  rw [r.lift] at near
  exact (r.congruent Y).symm.trans (u A hA B hB _ (sep.pull c1 r) near)
end Lines.Pair
#print axioms Lines.Pair.ends_regions
