import Lines.Low3Hub
import Lines.Low3Tot
import Lines.DegLocal

/-! # No vertex of degree 3

`no_three`: the vertex sum `Cfg.total` for the classes at two antipodal vertices of degree 3 (`hub_cfg`, `hub_sum`) against the data `D` of a case (`L<n>/LowK`, `LowT`). -/

noncomputable section
namespace Lines.Low3
open Finset Tammes Hull27 Hull27.Atlas
open Tammes.CertK.Blk (Bk Good)
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- **All degrees are at least 4.** `m`: the bounds of the four classes (the two vertices, their neighbours, the tips, all others); `no34`: a vertex of degree 3 has no neighbour of degree 4. -/
theorem no_three {n : ℕ} {rs ds : List ℕ} {B : List Bk} (good : Good c0 n rs ds B) {D : Dat} (fm : form hub D = true) (cut : D.cut.length = 4) (lbs : labOK D hdegs = true)
    (ok : ∀ i < D.lb.length, tiles B D hub i = true) {lam : ℤ} {m : List ℤ} (st : D.lb.all (starOK hub lam m) = true) (hU : D.U = [])
    (num : 12 * lam < 2 * m.getD 0 0 + 6 * m.getD 1 0 + 6 * m.getD 2 0 + (N - 14) * m.getD 3 0) (h0 : 0 ≤ c0) (hc : c0 < 1) (h1 : 1 ≤ 2 * c0 ^ 2) (hN : 5 ≤ N)
    (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, (T.nbr v).card ≤ 11) (no34 : ∀ {C P : Fin N}, (T.nbr C).card = 3 → (T.nbr P).card = 4 → ¬ T.edge C P) (v : Fin N) :
    4 ≤ (T.nbr v).card := by
  have d3 := H.reg.degree v
  by_contra h
  have h3 : (T.nbr v).card = 3 := by omega
  have five : ∀ u, T.edge v u → 5 ≤ (T.nbr u).card := fun u e => ge_five hN H.toIsHull no34 h3 e
  have tt := (hub_cfg (D := D) H h0 h1 hN h3 five deg cut lbs).total H.toIsHull s hc good fm hcod_comm ok st
  have su := hub_sum H h0 h1 hN h3 five fun i => m.getD i 0
  have z : ∑ x, ∑ u ∈ T.nbr x, ((D.U.getD (hcode T τ v x u) 0 : ℤ) : ℝ) * Rows.ex c0 Y x u = 0 := by
    rw [hU]; simp
  rw [z, add_zero, su] at tt
  have k : ((2 * m.getD 0 0 + 6 * m.getD 1 0 + 6 * m.getD 2 0 + (N - 14) * m.getD 3 0 : ℤ) : ℝ) ≤ ((12 * lam : ℤ) : ℝ) := by
    rw [Int.cast_mul 12 lam]
    have p : (0 : ℝ) < 2 ^ 16 := by norm_num
    exact (div_le_div_iff_of_pos_right p).mp (by exact_mod_cast tt)
  have k' := Int.cast_le.mp k
  linarith
end Lines.Low3
end
#print axioms Lines.Low3.no_three
