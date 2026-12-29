import Lines.CertRegionAbs

/-! # A tree with exits in empty cells excludes a triangulation

Every exit of the tree lies in one of the cells `Cs`, in which there is no configuration with coherence at most `c0` (`NoneIn`, for
instance from `none_cell`). `H`: the triangulation in the labels of the cells, `G`: in the labels of the register. -/

noncomputable section
namespace Lines.Pair
open Tammes Tammes.CertK Lines Lines.LocK
variable {n N F : ℕ} [NeZero N] {EL : List (ℕ × ℕ)} {c0 : ℝ} (h : N = n + n)

/-- the test of the exits -/
def cellsQ (n : ℕ) (EL : List (ℕ × ℕ)) (D : List (ℕ × ℕ)) (Cs : List (List (Rg N))) (q : ℕ) (cn cd : ℤ) (Ls : List ℕ) : Bool :=
  Ls.all fun Z => D.any fun d => Cs.any fun B => regQ n EL B q cn cd (fun _ _ => 0) d.2 Z

theorem outs_cells (h0 : 0 ≤ c0) (h1 : c0 < 1) (m : MapQ n F EL) {Ls : List ℕ} (t : Into h c0 F EL (rootQ EL.length) Ls) {G v w : ℕ} (i0 : isoQ n F G v w = true) {H : ℕ} {D : List (ℕ × ℕ)}
    (iso : (D.all fun d => isoQ n F H d.1 d.2) = true) {Cs : List (List (Rg N))} {q : ℕ} {cn cd : ℤ} (e : cellsQ n EL D Cs q cn cd Ls = true) (hc : c0 = (cn : ℝ) / cd)
    (u0 : ∀ B ∈ Cs, NoneIn h c0 q (full h (triQ N n H)) B) : SOutL h c0 (full h (triQ N n G)) := fun Y T R g s sep S Sh => by
  obtain ⟨Z, hZ, s', C⟩ := Into.exits h h0 h1 m t i0 sep S Sh
  obtain ⟨d, hd, e'⟩ := List.any_eq_true.mp (List.all_eq_true.mp e Z hZ)
  obtain ⟨B, hB, e'⟩ := List.any_eq_true.mp e'
  obtain ⟨ρ, r, near⟩ := C.near_region h (List.all_eq_true.mp iso d hd) hc e'
  rw [r.lift] at near
  exact u0 B hB _ (sep.pull (by linarith) r) near
end Lines.Pair
#print axioms Lines.Pair.outs_cells
