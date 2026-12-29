import Lines.TriSecond
import Tammes.LocSum

/-! # The triangle row

A state is a box for the products `x e` of the edges. A row has weights `w` of the lines and three coefficients for each triangle (`+-l e` in the usual case).
`row_le`: for all products in the box with the angle sums `A` (`2 π` times the sum of the weights), the sum over the triangles of (least corner value minus the correction by the second
derivatives) is at most `A` plus the linear part. `row_dead`: a contradiction; `row_lo`, `row_hi`: a new end of one product.
`angles_faces`, `lin_edges`, `Rw_mate`: from the corners of the triangulation to this form. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Tammes.Loc.K Set

/-- a triangle: its lines `a b c` and the edges `e1 = b c`, `e2 = c a`, `e3 = a b` -/
structure Fc where
  a : ℕ
  b : ℕ
  c : ℕ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ

/-- coefficients of a triangle in a row, with its data: `k`: linear part, `M`: bounds of the second derivatives, `m`: bound at the corners -/
structure Cf where
  k1 : ℝ
  k2 : ℝ
  k3 : ℝ
  M1 : ℝ
  M2 : ℝ
  M3 : ℝ
  m : ℝ

/-- the function of a triangle in a row -/
def gF (w : ℕ → ℝ) (f : Fc) (t : Cf) (p q r : ℝ) : ℝ := gT (w f.a) (w f.b) (w f.c) p q r + (t.k1 * p + t.k2 * q + t.k3 * r)

/-- what the tables of a state show about a triangle and a row -/
structure FaceOk (w lo hi h : ℕ → ℝ) (f : Fc) (t : Cf) : Prop where
  good : ∀ p ∈ Icc (lo f.e1) (hi f.e1), ∀ q ∈ Icc (lo f.e2) (hi f.e2), ∀ r ∈ Icc (lo f.e3) (hi f.e3), Good p r q
  d1 : ∀ p ∈ Icc (lo f.e1) (hi f.e1), ∀ q ∈ Icc (lo f.e2) (hi f.e2), ∀ r ∈ Icc (lo f.e3) (hi f.e3), T2 (w f.a) (w f.b) (w f.c) p r q ≤ t.M1
  d2 : ∀ p ∈ Icc (lo f.e1) (hi f.e1), ∀ q ∈ Icc (lo f.e2) (hi f.e2), ∀ r ∈ Icc (lo f.e3) (hi f.e3), T2 (w f.b) (w f.c) (w f.a) q p r ≤ t.M2
  d3 : ∀ p ∈ Icc (lo f.e1) (hi f.e1), ∀ q ∈ Icc (lo f.e2) (hi f.e2), ∀ r ∈ Icc (lo f.e3) (hi f.e3), T2 (w f.c) (w f.a) (w f.b) r q p ≤ t.M3
  M1 : 0 ≤ t.M1
  M2 : 0 ≤ t.M2
  M3 : 0 ≤ t.M3
  h1 : hi f.e1 - lo f.e1 ≤ 2 * h f.e1
  h2 : hi f.e2 - lo f.e2 ≤ 2 * h f.e2
  h3 : hi f.e3 - lo f.e3 ≤ 2 * h f.e3
  corner : ∀ p, p = lo f.e1 ∨ p = hi f.e1 → ∀ q, q = lo f.e2 ∨ q = hi f.e2 → ∀ r, r = lo f.e3 ∨ r = hi f.e3 → t.m ≤ gF w f t p q r

/-- the correction for the inside of the box -/
def corrB (h : ℕ → ℝ) (f : Fc) (t : Cf) : ℝ := (h f.e1 ^ 2 * t.M1 + h f.e2 ^ 2 * t.M2 + h f.e3 ^ 2 * t.M3) / 2

theorem FaceOk.le {w lo hi h : ℕ → ℝ} {f : Fc} {t : Cf} (o : FaceOk w lo hi h f t) {x : ℕ → ℝ}
    (x1 : x f.e1 ∈ Icc (lo f.e1) (hi f.e1)) (x2 : x f.e2 ∈ Icc (lo f.e2) (hi f.e2)) (x3 : x f.e3 ∈ Icc (lo f.e3) (hi f.e3)) :
    t.m - corrB h f t ≤ gF w f t (x f.e1) (x f.e2) (x f.e3) :=
  tri_min o.good o.d1 o.d2 o.d3 o.M1 o.M2 o.M3 o.h1 o.h2 o.h3 o.corner x1 x2 x3

/-- **The triangle row** -/
theorem row_le {w lo hi h x : ℕ → ℝ} {R : List (Fc × Cf)} (ok : ∀ s ∈ R, FaceOk w lo hi h s.1 s.2)
    (box : ∀ s ∈ R, x s.1.e1 ∈ Icc (lo s.1.e1) (hi s.1.e1) ∧ x s.1.e2 ∈ Icc (lo s.1.e2) (hi s.1.e2) ∧ x s.1.e3 ∈ Icc (lo s.1.e3) (hi s.1.e3))
    {A K : ℝ} (ang : (R.map fun s => gT (w s.1.a) (w s.1.b) (w s.1.c) (x s.1.e1) (x s.1.e2) (x s.1.e3)).sum = A)
    (lin : (R.map fun s => s.2.k1 * x s.1.e1 + s.2.k2 * x s.1.e2 + s.2.k3 * x s.1.e3).sum = K) :
    (R.map fun s => s.2.m - corrB h s.1 s.2).sum ≤ A + K := by
  rw [← ang, ← lin, ← List.sum_map_add]
  exact List.sum_le_sum fun s hs => (ok s hs).le (box s hs).1 (box s hs).2.1 (box s hs).2.2

section ends
variable {w lo hi h x : ℕ → ℝ} {R : List (Fc × Cf)} (ok : ∀ s ∈ R, FaceOk w lo hi h s.1 s.2)
    (box : ∀ s ∈ R, x s.1.e1 ∈ Icc (lo s.1.e1) (hi s.1.e1) ∧ x s.1.e2 ∈ Icc (lo s.1.e2) (hi s.1.e2) ∧ x s.1.e3 ∈ Icc (lo s.1.e3) (hi s.1.e3))
    {A : ℝ} (ang : (R.map fun s => gT (w s.1.a) (w s.1.b) (w s.1.c) (x s.1.e1) (x s.1.e2) (x s.1.e3)).sum = A)
include ok box ang

/-- the row gives a contradiction -/
theorem row_dead {K : ℝ} (lin : (R.map fun s => s.2.k1 * x s.1.e1 + s.2.k2 * x s.1.e2 + s.2.k3 * x s.1.e3).sum ≤ K)
    (big : A + K < (R.map fun s => s.2.m - corrB h s.1 s.2).sum) : False := by
  have := row_le ok box ang rfl
  linarith

/-- the row gives a lower end of the product of the edge `e` -/
theorem row_lo {e : ℕ} {κ v : ℝ} (lin : (R.map fun s => s.2.k1 * x s.1.e1 + s.2.k2 * x s.1.e2 + s.2.k3 * x s.1.e3).sum = κ * x e) (pos : 0 < κ)
    (big : A + κ * v ≤ (R.map fun s => s.2.m - corrB h s.1 s.2).sum) : v ≤ x e := by
  have := row_le ok box ang lin
  exact le_of_mul_le_mul_left (by linarith) pos

/-- the row gives an upper end of the product of the edge `e` -/
theorem row_hi {e : ℕ} {κ v : ℝ} (lin : (R.map fun s => s.2.k1 * x s.1.e1 + s.2.k2 * x s.1.e2 + s.2.k3 * x s.1.e3).sum = -κ * x e) (pos : 0 < κ)
    (big : A - κ * v ≤ (R.map fun s => s.2.m - corrB h s.1 s.2).sum) : x e ≤ v := by
  have := row_le ok box ang lin
  exact le_of_mul_le_mul_left (by linarith) pos
end ends

/-! ## from a table of second derivatives to `M` -/

theorem mul_le_max {w L U d : ℝ} (h1 : L ≤ d) (h2 : d ≤ U) : w * d ≤ max (w * L) (w * U) := by
  rcases le_total 0 w with p | p
  · exact (mul_le_mul_of_nonneg_left h2 p).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left h1 p).trans (le_max_left _ _)

/-- with intervals for the second derivatives of the three angles -/
theorem T2_le {wa wb wc x y z La Ua Lb Ub Lc Uc : ℝ} (a : La ≤ opp2 x y z ∧ opp2 x y z ≤ Ua) (b : Lb ≤ Px x y z ∧ Px x y z ≤ Ub) (c : Lc ≤ Px x z y ∧ Px x z y ≤ Uc) :
    T2 wa wb wc x y z ≤ max (wa * La) (wa * Ua) + max (wb * Lb) (wb * Ub) + max (wc * Lc) (wc * Uc) :=
  add_le_add (add_le_add (mul_le_max a.1 a.2) (mul_le_max b.1 b.2)) (mul_le_max c.1 c.2)

/-! ## from the corners of a triangulation to the triangles -/

/-- the angle sums of `Tammes/LocSum.lean`, triangle by triangle -/
theorem angles_faces (w : ℕ → ℝ) {p : ℕ → ℕ → ℝ} (sym : ∀ i j, p i j = p j i) : ∀ M : List T3,
    Rw w p (M.flatMap rot3) = (M.map fun f => gT (w f.1) (w f.2.1) (w f.2.2) (p f.2.1 f.2.2) (p f.2.2 f.1) (p f.1 f.2.1)).sum
  | [] => by simp [Rw]
  | f :: M => by
    have ih := angles_faces w sym M
    unfold Rw at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    congr 1
    simp only [rot3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, gT]
    rw [sym f.1 f.2.2, sym f.2.1 f.1, sym f.2.2 f.2.1]
    ring

/-- the antipodal image of a triangle (`τ`: the antipodal label) -/
def mateT (τ : ℕ → ℕ) (f : T3) : T3 := (τ f.1, τ f.2.2, τ f.2.1)

/-- antipodal triangles have the same weighted angle sum, so one half of them has half of the sum -/
theorem Rw_mate {w : ℕ → ℝ} {p : ℕ → ℕ → ℝ} (sym : ∀ i j, p i j = p j i) {τ : ℕ → ℕ} : ∀ M : List T3,
    (∀ f ∈ M, w (τ f.1) = w f.1 ∧ w (τ f.2.1) = w f.2.1 ∧ w (τ f.2.2) = w f.2.2 ∧
      p (τ f.2.1) (τ f.2.2) = p f.2.1 f.2.2 ∧ p (τ f.2.2) (τ f.1) = p f.2.2 f.1 ∧ p (τ f.1) (τ f.2.1) = p f.1 f.2.1) →
    Rw w p ((M ++ M.map (mateT τ)).flatMap rot3) = 2 * Rw w p (M.flatMap rot3) := by
  intro M h
  rw [angles_faces w sym, angles_faces w sym, List.map_append, List.sum_append, List.map_map, two_mul]
  congr 2
  refine List.map_congr_left fun f hf => ?_
  obtain ⟨a, b, c, e1, e2, e3⟩ := h f hf
  have swap (wa wb wc p q r : ℝ) : gT wa wc wb p r q = gT wa wb wc p q r := by
    have s (x y z : ℝ) : angle x z y = angle x y z := by unfold angle; rw [mul_comm z y, mul_comm (1 - z ^ 2)]
    unfold gT; rw [s p q r, s r p q, s q r p]; ring
  simp only [Function.comp, mateT]
  rw [a, b, c, sym (τ f.2.2), e1, sym (τ f.2.1), e3, sym (τ f.1), e2, swap]

/-- the linear parts of the corners, edge by edge: each edge `e` has its two corners `e.1`, `e.2` -/
theorem lin_edges {p : ℕ → ℕ → ℝ} (L : T3 → ℝ) {es : List (T3 × T3)} {C : List T3} (perm : (es.flatMap fun e => [e.1, e.2]).Perm C)
    (same : ∀ e ∈ es, p e.2.2.1 e.2.2.2 = p e.1.2.1 e.1.2.2) :
    (C.map fun g => L g * p g.2.1 g.2.2).sum = (es.map fun e => (L e.1 + L e.2) * p e.1.2.1 e.1.2.2).sum := by
  rw [← (perm.map _).sum_eq]
  clear perm
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih fun e he => same e (List.mem_cons_of_mem _ he), List.map_cons, List.sum_cons]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [same e List.mem_cons_self]; ring

end Lines.TriS
#print axioms Lines.TriS.row_dead
#print axioms Lines.TriS.row_lo
#print axioms Lines.TriS.row_hi
#print axioms Lines.TriS.Rw_mate
