import Tammes.GeoClique

/-! # Every 3-cycle of edges is a tile, for a cutoff `c0` with `1 / 2 ≤ c0 ^ 2`

`IsHull.clique` (Tammes/GeoClique.lean) needs tile angles of at least .57, `cliqueW` .568; for 27 points the smallest tile angle is 36840 / 65536 = .5621. For `1 / 2 ≤ c0 ^ 2` the
end of the proof is simpler and needs only `3 a1 > π / 2`: the product of the ends of an edge is more than `2 c0 ^ 2 - 1`, so the products `P, Q, W` of the three sides are positive. In a
smallest bad triangle there are at least three tiles at each corner, so all three angles are more than `π / 2`, and the cosine law gives `W ≤ P Q < P` and `P ≤ Q W < W`. The part up to the
three corners (`shrink`: with only two tiles at a corner there is a smaller bad triangle) is that of Tammes/GeoClique.lean. This covers 25 to 32 points. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Tammes
open Hull27
variable {N : ℕ}

/-- the numerical conditions -/
structure CliqueNumP (c0 a1 : ℝ) : Prop where
  c00 : 0 ≤ c0
  c01 : c0 < 1
  lo : 1 / 2 ≤ c0 ^ 2
  a : 524 / 1000 ≤ a1

namespace IsHull
open Turn Hull27.Atlas
variable {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- **Every 3-cycle of edges is a tile**, if all degrees are at least 4. -/
theorem cliqueP (H : IsHull T c0 Y R g) (S : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card) {a1 l b : ℝ} (B : CliqueTiles c0 a1 l b)
    (n : CliqueNumP c0 a1) (x u y : Fin N) (h1 : T.edge x u) (h2 : T.edge u y) (h3 : T.edge y x) : T.Tri x u y ∨ T.Tri y u x := by
  obtain ⟨e, he, ori⟩ := H.ori
  have r := H.reg
  have s := S.1
  -- no bad triangle
  have key : ∀ x u z, ¬ Bad T Y e x u z := by
    by_contra q
    push_neg at q
    obtain ⟨x0, u0, z0, h0⟩ := q
    obtain ⟨⟨x, u, z⟩, hp, least⟩ := (univ.filter fun p : Fin N × Fin N × Fin N => Bad T Y e p.1 p.2.1 p.2.2).exists_min_image
      (fun p => size Y p.1 p.2.1 p.2.2) ⟨(x0, u0, z0), by simpa using h0⟩
    simp only [mem_filter, mem_univ, true_and, Prod.forall] at hp least
    -- the three corners
    have at_corner {x u z : Fin N} (h : Bad T Y e x u z) (sz : ∀ a b c, Bad T Y e a b c → size Y x u z ≤ size Y a b c) :
        a1 + (l * ((c0 - ⟪Y u, Y x⟫) / (1 - c0)) - b) + (l * ((c0 - ⟪Y u, Y z⟫) / (1 - c0)) - b) ≤ ang (Y u) (Y x) (Y z) ∧
        3 * a1 ≤ ang (Y u) (Y x) (Y z) ∧ ang (Y u) (Y x) (Y z) ≤ Real.pi ∧
        ⟪Y x, Y z⟫ - ⟪Y u, Y x⟫ * ⟪Y u, Y z⟫ = √((1 - ⟪Y u, Y x⟫ ^ 2) * (1 - ⟪Y u, Y z⟫ ^ 2)) * Real.cos (ang (Y u) (Y x) (Y z)) := by
      obtain ⟨w, hw⟩ := r.pre h.uz
      have xz : x ≠ z := (r.ne h.zx).symm
      have yz : T.turn x u ≠ z := fun q => h.no (q ▸ r.corner h.xu)
      have sp := (H.split s he ori ⟨h.xu, rfl⟩ hw xz yz h.d).2.2
      have ch := H.chain s he ori h.xu (r.rev h.uz) xz h.d
      rcases sp with ⟨two, _⟩ | ⟨v, hv, le⟩
      · obtain ⟨y, hy, lt⟩ := shrink H S B deg he ori h two
        exact absurd (sz _ _ _ hy) (not_le.mpr lt)
      · have f1 := H.crn_first S B h.xu
        have f2 := H.crn_last S B hw
        have g1 := H.crn_lo S B h.xu
        have g2 := H.crn_lo S B hv
        have g3 := H.crn_lo S B hw.edge
        obtain ⟨m, hm, _, A, le'⟩ := ch
        have D := H.orb_dir s he ori h.xu (m + 1)
        rw [hm, ← A] at D
        refine ⟨by linarith, by linarith, le', ?_⟩
        have := D.c
        rw [rr, rr, ← Real.sqrt_mul (cs_nonneg (s u) (s x)), cs_self (s x), cs_self (s z)] at this
        exact this
    have c1 := at_corner hp least
    have c2 := at_corner hp.rot fun a b c h => by rw [size_rot]; exact least a b c h
    have lo {a b : Fin N} (h : T.edge a b) : 0 < ⟪Y a, Y b⟫ := by linarith [H.prod_lo n.c00 h, n.lo]
    have hi {a b : Fin N} (h : T.edge a b) : ⟪Y a, Y b⟫ < 1 := (S.2 _ _ (r.ne h)).trans_lt n.c01
    -- an angle above `π / 2`: the opposite product is at most the product of the other two
    have big {A q p : ℝ} (h3 : 3 * a1 ≤ A) (hA : A ≤ Real.pi) (e : p = √q * Real.cos A) : p ≤ 0 := by
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [n.a, Real.pi_lt_d4]) (by linarith [Real.pi_pos]))
    have e1 := big c1.2.1 c1.2.2.1 c1.2.2.2
    have e2 := big c2.2.1 c2.2.2.1 c2.2.2.2
    rw [real_inner_comm (Y u) (Y z), real_inner_comm (Y x) (Y z)] at e2
    have p0 := lo (r.rev hp.xu)
    have q1 := hi hp.uz
    have w0 := lo (r.rev hp.zx)
    have w1 := hi (r.rev hp.zx)
    have q0 := lo hp.uz
    -- `W ≤ P Q < P` and `P ≤ Q W < W`
    nlinarith [mul_lt_mul_of_pos_left q1 p0, mul_lt_mul_of_pos_left q1 w0]
  by_cases t : T.Tri x u y
  · exact Or.inl t
  by_cases t' : T.Tri y u x
  · exact Or.inr t'
  exfalso
  rcases le_total 0 (e * det3 (Y x) (Y u) (Y y)) with d | d
  · exact key x u y ⟨h1, h2, h3, t, d⟩
  · exact key y u x ⟨r.rev h2, r.rev h1, r.rev h3, t', by
      have : det3 (Y y) (Y u) (Y x) = -det3 (Y x) (Y u) (Y y) := by unfold det3; ring
      rw [this]; linarith⟩

end IsHull
end Tammes
#print axioms Tammes.IsHull.cliqueP
