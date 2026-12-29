import Lines.TriNone
import Lines.RegionMk
import Lines.LocRef

/-! # The map of the best configuration with trees of states

`goes_unique`: the neighbourhood of the local theorem as a region. `ends_cellsC`: a tree of rows whose exits lie in cells in which every configuration that satisfies the convexity cuts is congruent to `X`. -/

noncomputable section
namespace Lines.LocK
open Tammes Tammes.Loc Tammes.Loc.K
open scoped RealInnerProductSpace
variable {N n : ℕ}

/-- every edge of `E` has an entry of the region `B` inside `table ± p / q'` -/
def uniR (T : List (List Int)) (p q' q : ℕ) (E : List (Fin N × Fin N)) (B : List (Rg N)) : Bool :=
  E.all fun e => B.any fun r => r.a == e.1 && r.b == e.2 && r.up && decide ((gr T e.1 e.2 * q' - p * 1000000000000000000000000) * q ≤ -r.lo * (q' * 1000000000000000000000000))
    && decide ((r.hi : ℤ) * (q' * 1000000000000000000000000) ≤ (gr T e.1 e.2 * q' + p * 1000000000000000000000000) * q)

/-- **the neighbourhood of the local theorem as a region** -/
theorem goes_unique {h : N = n + n} {c : ℝ} {X : Fin n → V} {E : List (Fin N × Fin N)} {M : List (Triple N)} {T : List (List Int)} {del : ℝ} (g : SUniqueL h c X E M (prodT T) del)
    {p q' q : ℕ} (q0' : 0 < q') (q0 : 0 < q) (hdel : del = (p : ℝ) / q') {B : List (Rg N)} (ok : uniR T p q' q E B = true) : Goes h c X q M B := fun Z hZ k => by
  refine g Z hZ ⟨fun e he => ?_, k.2⟩
  obtain ⟨r, hr, t⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok e he)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨a, b⟩, u⟩, k1⟩, k2⟩ := t
  obtain ⟨w1, w2⟩ := k.1 r hr
  have w2 := w2 u
  rw [a, b] at w1 w2
  simp only [prodI, Int.cast_zero, zero_div, sub_zero] at w1 w2
  have a0 : (0:ℝ) < q := by exact_mod_cast q0
  have a0' : (0:ℝ) < q' := by exact_mod_cast q0'
  have k1 : ((gr T e.1 e.2 : ℝ) * q' - p * 1000000000000000000000000) * q ≤ -(r.lo : ℝ) * (q' * 1000000000000000000000000) := by exact_mod_cast k1
  have k2 : (r.hi : ℝ) * (q' * 1000000000000000000000000) ≤ ((gr T e.1 e.2 : ℝ) * q' + p * 1000000000000000000000000) * q := by exact_mod_cast k2
  have w : (0:ℝ) < q' * 1000000000000000000000000 := by positivity
  rw [← neg_div, div_le_iff₀ a0] at w1
  rw [le_div_iff₀ a0] at w2
  rw [hdel]
  unfold prodT
  generalize (gr T e.1 e.2 : ℝ) = G at *
  generalize ⟪lift h Z e.1, lift h Z e.2⟫ = z at *
  have b1 := k1.trans (mul_le_mul_of_nonneg_right w1 w.le)
  have b2 := (mul_le_mul_of_nonneg_right w2 w.le).trans k2
  have c1 : G * q' - p * 1000000000000000000000000 ≤ z * (q' * 1000000000000000000000000) := le_of_mul_le_mul_right (b1.trans (le_of_eq (by ring))) a0
  have c2 : z * (q' * 1000000000000000000000000) ≤ G * q' + p * 1000000000000000000000000 := le_of_mul_le_mul_right ((le_of_eq (by ring)).trans b2) a0
  have e1 : (z - G / 10 ^ 24) * (q' * 1000000000000000000000000) = z * (q' * 1000000000000000000000000) - G * q' := by ring
  have e2 : (p : ℝ) / q' * (q' * 1000000000000000000000000) = p * 1000000000000000000000000 := by field_simp
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_right ?_ w
    rw [neg_mul, e1, e2]; linarith
  · refine le_of_mul_le_mul_right ?_ w
    rw [e1, e2]; linarith

end Lines.LocK

namespace Lines.Pair
open Tammes Tammes.CertK Lines Lines.LocK Lines.TriS
open scoped RealInnerProductSpace
variable {n N F : ℕ} [NeZero N] {EL : List (ℕ × ℕ)} {c0 : ℝ} (h : N = n + n)

/-- **A tree whose exits lie in cells in which the convexity cuts leave only the best configuration.** `H`: the triangulation in the labels of the cells, `D`: the renumberings, `Cs`: the cells -/
theorem ends_cellsC (h0 : 0 ≤ c0) (h1 : c0 < 1) (m : MapQ n F EL) {Ls : List ℕ} (t : Into h c0 F EL (rootQ EL.length) Ls) {G v w : ℕ} (i0 : isoQ n F G v w = true) {H : ℕ} {D : List (ℕ × ℕ)}
    (iso : (D.all fun d => isoQ n F H d.1 d.2) = true) {Cs : List (List (Rg N))} {q : ℕ} {cn cd : ℤ} (e : cellsC n EL D Cs q cn cd Ls = true) (hc : c0 = (cn : ℝ) / cd)
    {c : ℝ} (c1 : -1 ≤ c) (cc : c ≤ c0) {X : Fin n → V} (u : ∀ B ∈ Cs, GoesC h c X q (full h (triQ N n H)) B) :
    SEndL h c0 c (full h (triQ N n G)) fun Y => CongruentL Y X := fun Y T R g s sep S Sh => by
  obtain ⟨Z, hZ, s', C⟩ := Into.exits h h0 h1 m t i0 (sep.mono cc) S Sh
  obtain ⟨d, hd, e'⟩ := List.any_eq_true.mp (List.all_eq_true.mp e Z hZ)
  obtain ⟨B, hB, e'⟩ := List.any_eq_true.mp e'
  obtain ⟨ρ, r, near, cv⟩ := C.near_regionC h (lift_sphere h sep.1) (List.all_eq_true.mp iso d hd) hc e'
  rw [r.lift] at near cv
  exact (r.congruent Y).symm.trans (u B hB _ (sep.pull c1 r) near cv)
end Lines.Pair
#print axioms Lines.LocK.goes_unique
#print axioms Lines.Pair.ends_cellsC
