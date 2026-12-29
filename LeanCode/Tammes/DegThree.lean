import Tammes.DegMix

/-! # A vertex of degree 3 and its surroundings

For the cases in which one inequality with weights by degree does not exclude the degree 3 (19 points). `three_three`: two vertices of degree 3 are not adjacent. `no_three_four`: a vertex of
degree 3 has no neighbour of degree 4. `no_three_eight`: the degrees 3 and `k` (= 8) do not occur together. `one_three`: at most one vertex of degree 3.
Every hypothesis is a list of tile bounds and inequalities between integers. -/

namespace Tammes
open Finset Hull27 CertK
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-! ## The star of a vertex of degree 3 -/

theorem Hull27.Atlas.Regular.nbr_three (r : T.Regular) {C : Fin N} (h3 : (T.nbr C).card = 3) {x : Fin N} (e : T.edge C x) :
    T.nbr C = {x, T.turn C x, T.turn x C} ∧ T.turn C x ≠ T.turn x C := by
  classical
  have a := r.corner e
  have b := r.corner (r.rev e)
  have ne := r.sides e
  refine ⟨?_, ne⟩
  symm
  refine eq_of_subset_of_card_le (fun i hi => ?_) ?_
  · simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Hull27.Atlas.mem_nbr.mpr e
    · exact Hull27.Atlas.mem_nbr.mpr (r.rev a.yx)
    · exact Hull27.Atlas.mem_nbr.mpr b.uy
  · rw [h3, card_eq_three.mpr ⟨x, T.turn C x, T.turn x C, r.ne a.uy, (r.ne b.yx).symm, ne, rfl⟩]

/-- the neighbours of a vertex of degree 3 are adjacent -/
theorem Hull27.Atlas.Regular.link_adj (r : T.Regular) {C : Fin N} (h3 : (T.nbr C).card = 3) {x u : Fin N} (e : T.edge C x) (f : T.edge C u) (ne : x ≠ u) : T.edge x u := by
  have m := Hull27.Atlas.mem_nbr.mpr f
  rw [(r.nbr_three h3 e).1] at m
  simp only [mem_insert, mem_singleton] at m
  rcases m with m | m | m
  · exact absurd m.symm ne
  · rw [m]; exact (r.corner e).uy
  · rw [m]; exact r.rev (r.corner (r.rev e)).yx

/-- no tile consists of three neighbours of a vertex of degree 3 -/
theorem IsHull.three_link (H : IsHull T c0 Y R g) (hN : 5 ≤ N) {C : Fin N} (h3 : (T.nbr C).card = 3) {x u y : Fin N} (t : T.Tri x u y) :
    ¬ (T.edge C x ∧ T.edge C u ∧ T.edge C y) := fun e => by
  have r := H.sphere.toRegular
  exact H.one_rim hN h3 t ⟨(r.rim_three h3 e.1 e.2.1 t.xu).resolve_left (by rw [t.a.next]; exact (r.ne e.2.2).symm),
    (r.rim_three h3 e.2.1 e.2.2 t.uy).resolve_left (by rw [t.b.next]; exact (r.ne e.1).symm)⟩

/-- two vertices of degree 3 are not adjacent -/
theorem IsHull.three_three (H : IsHull T c0 Y R g) (hN : 5 ≤ N) {C D : Fin N} (h : (T.nbr C).card = 3) (k : (T.nbr D).card = 3) : ¬ T.edge C D := fun e => by
  have r := H.sphere.toRegular
  have a := r.corner e
  have b := r.corner (r.rev e)
  obtain ⟨nb, ne⟩ := r.nbr_three h e
  have c := r.corner (r.rev b.uy)
  have m : T.turn (T.turn D C) C ∈ T.nbr C := Hull27.Atlas.mem_nbr.mpr c.uy
  rw [nb] at m
  simp only [mem_insert, mem_singleton] at m
  have c' : T.Tri (T.turn D C) C (T.turn C D) := by
    rcases m with m | m | m
    · exact absurd (r.inj a.yx (r.rev b.uy) (a.c.next.trans m.symm)) ne
    · rwa [m] at c
    · exact absurd m (r.turn_ne (r.rev b.uy)).1
  exact H.one_rim hN k c' ⟨b.b.next, a.c.next⟩

/-! ## Tile bounds from a list -/
namespace Hub
variable (D : Hub) (p : ℕ → ℤ) (B e : ℕ → ℕ → ℤ)
/-- the tiles of the marked vertex with the labels `i, j` for which `okh i j`, and the other tiles with labels for which `oko i j k` -/
def list (L : List ℕ) (okh : ℕ → ℕ → Bool) (oko : ℕ → ℕ → ℕ → Bool) : List Row :=
  (L.flatMap fun i => L.filterMap fun j => if okh i j = true then some (D.sd 1 0 i, D.sd 1 i j, D.sd 1 j 0, p 0 + e i j + p i + p j - B i j) else none) ++
  L.flatMap fun i => L.flatMap fun j => L.filterMap fun k => if oko i j k = true then
    some (D.sd (-1) i j, D.sd (-1) j k, D.sd (-1) k i, p i + p j + p k - (D.cs B (-1) i j + D.cs B (-1) j k + D.cs B (-1) k i)) else none

variable {D p B e}
theorem mem_hub {L : List ℕ} {okh : ℕ → ℕ → Bool} {oko : ℕ → ℕ → ℕ → Bool} {i j : ℕ} (hi : i ∈ L) (hj : j ∈ L) (h : okh i j = true) :
    ((D.sd 1 0 i, D.sd 1 i j, D.sd 1 j 0, p 0 + e i j + p i + p j - B i j) : Row) ∈ D.list p B e L okh oko := by
  unfold list
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hi, List.mem_filterMap.mpr ⟨j, hj, if_pos h⟩⟩)
theorem mem_ord {L : List ℕ} {okh : ℕ → ℕ → Bool} {oko : ℕ → ℕ → ℕ → Bool} {i j k : ℕ} (hi : i ∈ L) (hj : j ∈ L) (hk : k ∈ L) (h : oko i j k = true) :
    ((D.sd (-1) i j, D.sd (-1) j k, D.sd (-1) k i, p i + p j + p k - (D.cs B (-1) i j + D.cs B (-1) j k + D.cs B (-1) k i)) : Row) ∈ D.list p B e L okh oko := by
  unfold list
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, List.mem_flatMap.mpr ⟨j, hj, List.mem_filterMap.mpr ⟨k, hk, if_pos h⟩⟩⟩)

theorem corners_list (r : T.Regular) (M : Metric T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) (S : D.Sym) {C : Fin N} {l : Fin N → ℕ} (F : D.Fit T C l)
    (Bs : ∀ i j, B i j = B j i) (E : Fin N → ℤ) {L : List ℕ} {okh : ℕ → ℕ → Bool} {oko : ℕ → ℕ → ℕ → Bool} (l0 : l C = 0) (lab : ∀ v, v ≠ C → l v ∈ L)
    (hub : ∀ u y, T.Tri C u y → okh (l u) (l y) = true ∧ E u = e (l u) (l y)) (ord : ∀ x u y, T.Tri x u y → x ≠ C → u ≠ C → y ≠ C → oko (l x) (l u) (l y) = true)
    (rows : ∀ w ∈ D.list p B e L okh oko, Holds c0 w) :
    2 * Real.pi * 2 ^ 16 * ((∑ v, D.w (l v) : ℤ) : ℝ) ≤ ((∑ v, (T.nbr v).card * p (l v) + ∑ u ∈ T.nbr C, E u : ℤ) : ℝ) := by
  refine Hub.sum_corners r M s h1 S F p B Bs E (fun u y t => ?_) fun x u y t hx hu hy => ?_
  · obtain ⟨a, b⟩ := hub u y t
    rw [l0, b]
    have q := rows _ (mem_hub (lab u (r.ne t.xu).symm) (lab y (r.ne t.yx)) a)
    simpa only [Holds] using q
  · have q := rows _ (mem_ord (lab x hx) (lab u hu) (lab y hy) (ord x u y t hx hu hy))
    simpa only [Holds] using q

/-- the star of a vertex with label `i` and degree `d`, in units of `2⁻¹⁶ 10⁻⁶` -/
def st (D : Hub) (p : ℕ → ℤ) (lam : ℤ) (i d : ℕ) : ℤ := D.w i * piHi + (-(d * p i) + lam * (6 - d)) * 10 ^ 6
end Hub

/-- the end of the calculation: Euler's formula and a bound `m v` for every vertex -/
theorem IsHull.fin_sum (H : IsHull T c0 Y R g) {w p m : Fin N → ℤ} {Z : ℤ} (w0 : ∀ v, w v ≤ 0)
    (a : 2 * Real.pi * 2 ^ 16 * ((∑ v, w v : ℤ) : ℝ) ≤ ((∑ v, (T.nbr v).card * p v + Z : ℤ) : ℝ)) (lam : ℤ)
    (low : ∀ v, m v ≤ w v * piHi + (-((T.nbr v).card * p v) + lam * (6 - (T.nbr v).card)) * 10 ^ 6) : ∑ v, m v ≤ (Z + 12 * lam) * 10 ^ 6 := by
  have b : ((∑ v, w v * piHi : ℤ) : ℝ) ≤ 2 * Real.pi * 2 ^ 16 * ((∑ v, w v : ℤ) : ℝ) * 10 ^ 6 := by
    push_cast; rw [mul_sum, sum_mul]
    refine sum_le_sum fun v _ => ?_
    have e := two_pi_ge (w0 v)
    rw [div_div, div_le_iff₀ (by norm_num)] at e
    push_cast at e ⊢
    linarith
  have c : ∑ v, w v * piHi ≤ (∑ v, (T.nbr v).card * p v + Z) * 10 ^ 6 := by
    have : ((∑ v, w v * piHi : ℤ) : ℝ) ≤ ((∑ v, (T.nbr v).card * p v + Z : ℤ) : ℝ) * 10 ^ 6 := b.trans (mul_le_mul_of_nonneg_right a (by norm_num))
    exact_mod_cast this
  have d : ∑ v, lam * (6 - ((T.nbr v).card : ℤ)) = 12 * lam := by
    have := H.degsum
    have e : (∑ v, ((T.nbr v).card : ℤ)) + 12 = 6 * N := by exact_mod_cast this
    rw [← mul_sum, sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination -lam * e
  have q := sum_le_sum fun v (_ : v ∈ univ) => low v
  simp only [add_mul, sum_add_distrib, ← sum_mul, sum_neg_distrib, d] at q c ⊢
  linarith

theorem Hub.fit_three (r : T.Regular) {D : Hub} {C : Fin N} (h3 : (T.nbr C).card = 3) {l : Fin N → ℕ} (h : ∀ v, D.nc (l v) = true ↔ T.edge C v) : D.Fit T C l :=
  ⟨h, fun _ _ a b e => r.rim_three h3 a b e⟩

end Tammes
