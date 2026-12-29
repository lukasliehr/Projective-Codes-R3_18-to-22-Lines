import Lines.GeoPair
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! # Paths from a point to its antipode

A path is a first label `a` and the list `l` of the following ones; it ends at `l.getLastD a`. `pathSum f a l` is the sum of `f` over its steps.
* `Anti.path_len`: a path from `a` to `τ a` has length at least `π` (any labels, edges or not).
* `IsHullA.path_row`: for every choice of angles `θ` in `(0, π/2]` with sum at most `π` along the path, `Σ (cos θ - p) / sin θ ≥ 0`, `p` the inner products of the steps. This is linear in the
  inner products, and these inequalities together are equivalent to "length at least `π`".
* `IsHullA.path_prod`: `Σ p ≤ k cos (π / k)` for `k` steps; `path3`, `path4` in the coordinate `(c0 - p) / (1 - c0)` with rational constants.
* `path_box`: bounds of the other steps bound one step, with a certificate in rational numbers. -/

set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Lines
open Tammes Hull27 Hull27.Atlas
variable {n N : ℕ}

/-- the sum of `f` over the steps of the path `a, l` -/
def pathSum (f : Fin N → Fin N → ℝ) : Fin N → List (Fin N) → ℝ
  | _, [] => 0
  | a, b :: l => f a b + pathSum f b l

/-- every step of the path `a, l` has the property `P` -/
def Path (P : Fin N → Fin N → Prop) : Fin N → List (Fin N) → Prop
  | _, [] => True
  | a, b :: l => P a b ∧ Path P b l

theorem Path.imp {P Q : Fin N → Fin N → Prop} (h : ∀ x u, P x u → Q x u) : ∀ (a : Fin N) (l : List (Fin N)), Path P a l → Path Q a l
  | _, [], _ => trivial
  | _, b :: l, p => ⟨h _ _ p.1, Path.imp h b l p.2⟩

theorem pathSum_le {P : Fin N → Fin N → Prop} {f k : Fin N → Fin N → ℝ} (h : ∀ x u, P x u → f x u ≤ k x u) :
    ∀ (a : Fin N) (l : List (Fin N)), Path P a l → pathSum f a l ≤ pathSum k a l
  | _, [], _ => le_rfl
  | _, b :: l, p => add_le_add (h _ _ p.1) (pathSum_le h b l p.2)

theorem pathSum_add (f k : Fin N → Fin N → ℝ) : ∀ (a : Fin N) (l : List (Fin N)), pathSum (fun x u => f x u + k x u) a l = pathSum f a l + pathSum k a l
  | _, [] => (add_zero 0).symm
  | _, b :: l => by unfold pathSum; rw [pathSum_add f k b l]; ring

theorem pathSum_mul (c : ℝ) (f : Fin N → Fin N → ℝ) : ∀ (a : Fin N) (l : List (Fin N)), pathSum (fun x u => c * f x u) a l = c * pathSum f a l
  | _, [] => (mul_zero c).symm
  | _, b :: l => by unfold pathSum; rw [pathSum_mul c f b l]; ring

theorem pathSum_const (c : ℝ) : ∀ (a : Fin N) (l : List (Fin N)), pathSum (fun _ _ => c) a l = l.length * c
  | _, [] => by simp [pathSum]
  | _, b :: l => by unfold pathSum; rw [pathSum_const c b l]; push_cast [List.length_cons]; ring

/-! ## The angle between two points is at most the length of a path -/

theorem angle_eq {Y : Fin N → V} (s : OnSphere Y) (x u : Fin N) : InnerProductGeometry.angle (Y x) (Y u) = len Y x u := by
  unfold InnerProductGeometry.angle len; rw [s x, s u, mul_one, div_one]

theorem len_le_path {Y : Fin N → V} (s : OnSphere Y) : ∀ (a : Fin N) (l : List (Fin N)), len Y a (l.getLastD a) ≤ pathSum (len Y) a l
  | a, [] => by
    show Real.arccos ⟪Y a, Y a⟫ ≤ 0
    rw [real_inner_self_eq_norm_sq, s a, one_pow, Real.arccos_one]
  | a, b :: l => by
    have k := len_le_path s b l
    rw [List.getLastD_cons]
    unfold pathSum
    rw [← angle_eq s] at k ⊢
    rw [← angle_eq s a b]
    exact (InnerProductGeometry.angle_le_angle_add_angle _ (Y b) _).trans (add_le_add_right k _)

/-- **a path from a point to its antipode has length at least `π`** -/
theorem Anti.path_len {τ : Equiv.Perm (Fin N)} {Y : Fin N → V} (an : Anti τ Y) (s : OnSphere Y) {a : Fin N} {l : List (Fin N)} (e : l.getLastD a = τ a) :
    Real.pi ≤ pathSum (len Y) a l := by
  have k := len_le_path s a l
  rwa [e, len, an.prod_right, real_inner_self_eq_norm_sq, s a, one_pow, Real.arccos_neg_one] at k

/-- the tangents of `arccos` on `[0, 1]` -/
theorem arccos_le_tangent {p t : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (t0 : 0 < t) (t1 : t ≤ Real.pi / 2) :
    Real.arccos p ≤ t + (Real.cos t - p) / Real.sin t := by
  have st : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith [Real.pi_pos])
  set s := Real.arccos p with hs
  have s0 : 0 ≤ s := Real.arccos_nonneg p
  have s1 : s ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr p0
  have cs : Real.cos s = p := Real.cos_arccos (by linarith) p1
  rw [← sub_le_iff_le_add', le_div_iff₀ st, ← cs]
  have C := strictConcaveOn_cos_Icc.concaveOn
  have ms : s ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], s1⟩
  have mt : t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], t1⟩
  rcases lt_trichotomy s t with l | l | l
  · have k := C.le_slope_of_hasDerivAt ms mt l (Real.hasDerivAt_cos t)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr l)] at k
    linarith
  · rw [l]; simp
  · have k := C.slope_le_of_hasDerivAt mt ms l (Real.hasDerivAt_cos t)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr l)] at k
    linarith

namespace IsHullA
variable {τ : Equiv.Perm (Fin N)} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} (H : IsHullA τ T c0 Y R g)
include H

/-- the products of the edges are positive -/
theorem prod_pos (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) {x u : Fin N} (e : T.edge x u) : 0 < ⟪Y x, Y u⟫ := by
  have := H.prod_lo h0 e; linarith

/-- **the row of an antipodal path**, for all angles `θ` with sum at most `π` along the path -/
theorem path_row (s : OnSphere Y) (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) {a : Fin N} {l : List (Fin N)} (p : Path T.edge a l) (e : l.getLastD a = τ a)
    (θ : Fin N → Fin N → ℝ) (θ0 : ∀ x u, T.edge x u → 0 < θ x u ∧ θ x u ≤ Real.pi / 2) (sum : pathSum θ a l ≤ Real.pi) :
    0 ≤ pathSum (fun x u => (Real.cos (θ x u) - ⟪Y x, Y u⟫) / Real.sin (θ x u)) a l := by
  have k := (H.anti.path_len s e).trans (pathSum_le (k := fun x u => θ x u + (Real.cos (θ x u) - ⟪Y x, Y u⟫) / Real.sin (θ x u))
    (fun x u q => arccos_le_tangent (H.prod_pos h0 h1 q).le (real_inner_le_one_of_norm_eq_one (s x) (s u)) (θ0 x u q).1 (θ0 x u q).2) a l p)
  rw [pathSum_add] at k
  linarith

/-- **`Σ p ≤ k cos (π / k)`** for an antipodal path of `k ≥ 2` edges -/
theorem path_prod (s : OnSphere Y) (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) {a : Fin N} {l : List (Fin N)} (p : Path T.edge a l) (e : l.getLastD a = τ a)
    (k2 : 2 ≤ l.length) : pathSum (fun x u => ⟪Y x, Y u⟫) a l ≤ l.length * Real.cos (Real.pi / l.length) := by
  have k0 : (2 : ℝ) ≤ l.length := by exact_mod_cast k2
  have t0 : 0 < Real.pi / l.length := div_pos Real.pi_pos (by linarith)
  have t1 : Real.pi / l.length ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) k0
  have st : 0 < Real.sin (Real.pi / l.length) := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith [Real.pi_pos])
  have r := H.path_row s h0 h1 p e (fun _ _ => Real.pi / l.length) (fun _ _ _ => ⟨t0, t1⟩) (by rw [pathSum_const]; field_simp; exact le_rfl)
  have q : pathSum (fun x u => (Real.cos (Real.pi / l.length) - ⟪Y x, Y u⟫) / Real.sin (Real.pi / l.length)) a l =
      (Real.sin (Real.pi / l.length))⁻¹ * (l.length * Real.cos (Real.pi / l.length) + -1 * pathSum (fun x u => ⟪Y x, Y u⟫) a l) := by
    rw [← pathSum_mul (-1), ← pathSum_const, ← pathSum_add, ← pathSum_mul]
    congr 1; funext x u; rw [div_eq_inv_mul]; ring
  rw [q] at r
  have := (mul_nonneg_iff_of_pos_left (inv_pos.mpr st)).mp r
  linarith

/-- the coordinate of the certificates -/
theorem path_x (hc : c0 < 1) {a : Fin N} {l : List (Fin N)} {q : ℝ} (h : pathSum (fun x u => ⟪Y x, Y u⟫) a l ≤ q) :
    (l.length * c0 - q) / (1 - c0) ≤ pathSum (fun x u => (c0 - ⟪Y x, Y u⟫) / (1 - c0)) a l := by
  have d : 0 < 1 - c0 := by linarith
  have e : pathSum (fun x u => (c0 - ⟪Y x, Y u⟫) / (1 - c0)) a l = (1 - c0)⁻¹ * (l.length * c0 + -1 * pathSum (fun x u => ⟪Y x, Y u⟫) a l) := by
    rw [← pathSum_mul (-1), ← pathSum_const, ← pathSum_add, ← pathSum_mul]
    congr 1; funext x u; rw [div_eq_inv_mul]; ring
  rw [e, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr d.le)

/-- three edges from `a` to `τ a`: the products have sum at most `3 / 2` -/
theorem path3 (s : OnSphere Y) (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) {a b c : Fin N} (ab : T.edge a b) (bc : T.edge b c) (ca : T.edge c (τ a)) :
    ⟪Y a, Y b⟫ + ⟪Y b, Y c⟫ + ⟪Y c, Y (τ a)⟫ ≤ 3 / 2 := by
  have k := H.path_prod s h0 h1 (a := a) (l := [b, c, τ a]) ⟨ab, bc, ca, trivial⟩ rfl (by simp)
  simp only [pathSum, List.length_cons, List.length_nil] at k
  norm_num [Real.cos_pi_div_three] at k
  linarith

/-- four edges from `a` to `τ a`: the products have sum at most `2 √2` -/
theorem path4 (s : OnSphere Y) (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) {a b c d : Fin N} (ab : T.edge a b) (bc : T.edge b c) (cd : T.edge c d) (da : T.edge d (τ a)) :
    ⟪Y a, Y b⟫ + ⟪Y b, Y c⟫ + ⟪Y c, Y d⟫ + ⟪Y d, Y (τ a)⟫ ≤ 2 * √2 := by
  have k := H.path_prod s h0 h1 (a := a) (l := [b, c, d, τ a]) ⟨ab, bc, cd, da, trivial⟩ rfl (by simp)
  simp only [pathSum, List.length_cons, List.length_nil] at k
  norm_num [Real.cos_pi_div_four] at k
  linarith

/-- five edges from `a` to `τ a` -/
theorem path5 (s : OnSphere Y) (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) {a b c d f : Fin N} (ab : T.edge a b) (bc : T.edge b c) (cd : T.edge c d) (df : T.edge d f)
    (fa : T.edge f (τ a)) : ⟪Y a, Y b⟫ + ⟪Y b, Y c⟫ + ⟪Y c, Y d⟫ + ⟪Y d, Y f⟫ + ⟪Y f, Y (τ a)⟫ ≤ 5 * (1 + √5) / 4 := by
  have k := H.path_prod s h0 h1 (a := a) (l := [b, c, d, f, τ a]) ⟨ab, bc, cd, df, fa, trivial⟩ rfl (by simp)
  simp only [pathSum, List.length_cons, List.length_nil] at k
  norm_num [Real.cos_pi_div_five] at k
  linarith

/-- no path of `k` edges if `k` times the largest length is at most `π` -/
theorem no_path (s : OnSphere Y) (h0 : 0 ≤ c0) {a : Fin N} {l : List (Fin N)} (ne : l ≠ []) (small : l.length * Real.arccos (2 * c0 ^ 2 - 1) ≤ Real.pi)
    (p : Path T.edge a l) : l.getLastD a ≠ τ a := fun e => by
  have lt : ∀ x u, T.edge x u → len Y x u < Real.arccos (2 * c0 ^ 2 - 1) := fun x u q =>
    Real.strictAntiOn_arccos ⟨by nlinarith [sq_nonneg c0], (H.prod_lo h0 q).le.trans (real_inner_le_one_of_norm_eq_one (s x) (s u))⟩
      ⟨neg_one_le_real_inner_of_norm_eq_one (s x) (s u), real_inner_le_one_of_norm_eq_one (s x) (s u)⟩ (H.prod_lo h0 q)
  have k := H.anti.path_len s e
  match l, ne, p, k, small with
  | b :: l, _, p, k, small =>
    have r := pathSum_le (k := fun _ _ => Real.arccos (2 * c0 ^ 2 - 1)) (fun x u q => (lt x u q).le) b l p.2
    rw [pathSum_const] at r
    have := lt _ _ p.1
    unfold pathSum at k
    rw [List.length_cons] at small; push_cast at small
    linarith

end IsHullA

/-! ## Bounds for one step from bounds for the others -/

/-- two steps: from lower bounds of the products `⟪u, v⟫`, `⟪v, w⟫` a lower bound of `⟪u, w⟫`; repeated use gives paths of any length -/
theorem two_steps {u v w : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) {a b s : ℝ} (ha : a ≤ ⟪u, v⟫) (hb : b ≤ ⟪v, w⟫) (a1 : -1 ≤ a) (b1 : -1 ≤ b)
    (ab : 0 ≤ a + b) (s0 : 0 ≤ s) (hs : (1 - a ^ 2) * (1 - b ^ 2) ≤ s ^ 2) : a * b - s ≤ ⟪u, w⟫ := by
  have uv := real_inner_le_one_of_norm_eq_one hu hv
  have vw := real_inner_le_one_of_norm_eq_one hv hw
  have ca : Real.cos (Real.arccos a) = a := Real.cos_arccos a1 (ha.trans uv)
  have cb : Real.cos (Real.arccos b) = b := Real.cos_arccos b1 (hb.trans vw)
  have le : Real.arccos ⟪u, w⟫ ≤ Real.arccos a + Real.arccos b := by
    have t := InnerProductGeometry.angle_le_angle_add_angle u v w
    simp only [InnerProductGeometry.angle, hu, hv, hw, mul_one, div_one] at t
    exact t.trans (add_le_add (Real.arccos_le_arccos ha) (Real.arccos_le_arccos hb))
  have le_pi : Real.arccos a + Real.arccos b ≤ Real.pi := by
    have := Real.arccos_le_arccos (show -a ≤ b by linarith)
    rw [Real.arccos_neg] at this
    linarith
  have k := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) le_pi le
  rw [Real.cos_arccos (neg_one_le_real_inner_of_norm_eq_one hu hw) (real_inner_le_one_of_norm_eq_one hu hw), Real.cos_add, ca, cb,
    Real.sin_arccos, Real.sin_arccos] at k
  have : √(1 - a ^ 2) * √(1 - b ^ 2) ≤ s := by
    rw [← Real.sqrt_mul (by nlinarith [ha.trans uv])]
    exact Real.sqrt_le_iff.mpr ⟨s0, hs⟩
  linarith

/-- the last step of an antipodal path of three steps -/
theorem Anti.path3_box {τ : Equiv.Perm (Fin N)} {Y : Fin N → V} (an : Anti τ Y) (hY : OnSphere Y) {x u w : Fin N} {a b s : ℝ} (ha : a ≤ ⟪Y x, Y u⟫) (hb : b ≤ ⟪Y u, Y w⟫)
    (a1 : -1 ≤ a) (b1 : -1 ≤ b) (ab : 0 ≤ a + b) (s0 : 0 ≤ s) (hs : (1 - a ^ 2) * (1 - b ^ 2) ≤ s ^ 2) : ⟪Y w, Y (τ x)⟫ ≤ s - a * b := by
  have := two_steps (hY x) (hY u) (hY w) ha hb a1 b1 ab s0 hs
  rw [an.prod_right, real_inner_comm]
  linarith

end Lines
#print axioms Lines.IsHullA.path_row
