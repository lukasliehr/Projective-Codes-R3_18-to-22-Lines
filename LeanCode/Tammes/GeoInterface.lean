import Tammes.GeoAtlas

/-! # Interface of the geometry: the hull of a saturated configuration

Everything is a function of darts `x → u`; `T.turn x u = y` means that `x u y` is the face on the left of the dart `x → u` (positively
oriented, up to a common sign). `R x u` is the circumradius of that face, `g x u` half of the central angle of the side `x u` at the
circumcentre (`0 < g < π`, more than `π/2` if the centre is beyond the side), `om (R x u) (g x u)` the signed angle at the ends of the
side between the side and the arc to the centre. The three `g` of a face are the angles of the plane triangle, so their sum is `π`. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Tammes
open Hull27
variable {N : ℕ}

/-- The half angle at a side: `cos R * sin (om R g) * sin g = cos (om R g) * cos g`. -/
def om (R g : ℝ) : ℝ := Real.arctan (Real.cos g / (Real.cos R * Real.sin g))

/-- The determinant of three vectors. -/
def det3 (a b c : V) : ℝ := a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- The angle at `a` of the spherical triangle `a b c`, from the inner products `u = ⟪b,c⟫`, `v = ⟪a,b⟫`, `w = ⟪a,c⟫`. -/
def angle (u v w : ℝ) : ℝ := Real.arccos ((u - v * w) / Real.sqrt ((1 - v ^ 2) * (1 - w ^ 2)))

/-- The length of the edge `x u`. -/
def len (Y : Fin N → V) (x u : Fin N) : ℝ := Real.arccos ⟪Y x, Y u⟫

/-- `T` with the circumradii `R` and the half central angles `g` describes the hull of `Y`. -/
structure Metric (T : Atlas N) (c0 : ℝ) (Y : Fin N → V) (R g : Fin N → Fin N → ℝ) : Prop where
  R_turn : ∀ x u, T.edge x u → R u (T.turn x u) = R x u
  R_pos : ∀ x u, T.edge x u → 0 < R x u
  R_lt : ∀ x u, T.edge x u → R x u < Real.pi / 2
  R_cos : ∀ x u, T.edge x u → c0 < Real.cos (R x u)
  g_pos : ∀ x u, T.edge x u → 0 < g x u
  g_lt : ∀ x u, T.edge x u → g x u < Real.pi
  g_sum : ∀ x u, T.edge x u → g x u + g u (T.turn x u) + g (T.turn x u) x = Real.pi
  prod : ∀ x u, T.edge x u → ⟪Y x, Y u⟫ = 1 - 2 * (Real.sin (R x u) * Real.sin (g x u)) ^ 2
  conv : ∀ x u, T.edge x u → 0 ≤ om (R x u) (g x u) + om (R u x) (g u x)
  sum : ∀ x, ∑ u ∈ T.nbr x, (om (R x u) (g x u) + om (R u x) (g u x)) = 2 * Real.pi
  ori : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ x u, T.edge x u → 0 < e * det3 (Y x) (Y u) (Y (T.turn x u))
  /-- the angle of the face at `u` -/
  corner : ∀ x u, T.edge x u →
    angle ⟪Y x, Y (T.turn x u)⟫ ⟪Y u, Y x⟫ ⟪Y u, Y (T.turn x u)⟫ = om (R x u) (g x u) + om (R u (T.turn x u)) (g u (T.turn x u))
  /-- the plane of the face supports the hull -/
  plane : ∀ x u, T.edge x u → ∃ n : V, ‖n‖ = 1 ∧ ⟪n, Y x⟫ = Real.cos (R x u) ∧ ⟪n, Y u⟫ = Real.cos (R x u) ∧
    ⟪n, Y (T.turn x u)⟫ = Real.cos (R x u) ∧ ∀ k, ⟪n, Y k⟫ ≤ Real.cos (R x u)

/-- The triangulation of the hull: a sphere, connected, `3 N - 6` edges, with its metric data. -/
structure IsHull (T : Atlas N) (c0 : ℝ) (Y : Fin N → V) (R g : Fin N → Fin N → ℝ) : Prop extends Metric T c0 Y R g where
  sphere : T.Sphere
  linked : Linked (relation T) (support (relation T))
  /-- twice the number of edges, three times the number of faces -/
  degsum : (∑ v, (T.nbr v).card) + 12 = 6 * N

/-- **The theorem of this part** (proved as `Tammes.exists_hull` in `Tammes/GeoMain.lean`) -/
def HullExists (N : ℕ) : Prop := ∀ (c0 : ℝ) (Y : Fin N → V), 0 ≤ c0 → OnSphere Y → Function.Injective Y → Sat c0 Y →
  ∃ (T : Atlas N) (R g : Fin N → Fin N → ℝ), IsHull T c0 Y R g

theorem Sep.injective {c : ℝ} (hc : c < 1) {Y : Fin N → V} (h : Sep c Y) : Function.Injective Y := fun i j e => by
  by_contra ne
  have a := h.2 i j ne
  rw [← e, real_inner_self_eq_norm_sq, h.1 i] at a
  linarith

/-! ## Consequences for the edges -/
namespace Metric
variable {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- An edge is shorter than the diameter of the cap. -/
theorem prod_lo (h : Metric T c0 Y R g) (h0 : 0 ≤ c0) {x u : Fin N} (e : T.edge x u) : 2 * c0 ^ 2 - 1 < ⟪Y x, Y u⟫ := by
  rw [h.prod x u e, mul_pow, Real.sin_sq (R x u)]
  have a := h.R_cos x u e
  have b := Real.sin_sq_le_one (g x u)
  have c := Real.sin_sq_add_cos_sq (R x u)
  have d : c0 ^ 2 < Real.cos (R x u) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (Real.sin (g x u)), sq_nonneg (Real.sin (R x u))]

end Metric
end Tammes
