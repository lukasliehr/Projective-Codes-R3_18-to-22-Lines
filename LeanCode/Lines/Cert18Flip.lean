import Lines.Cert18Iso
import Lines.HullCut22

/-! # A known region, carried from a triangulation to a flipped one

The triangulation `M1` arises from `M0` when the diagonal `u v` of the quadrilateral `u a v b` (and of the antipodal one) is replaced by `a b`; its new triangles are `a b u` and `b a v`.
For unit vectors `(1 - p^2) (u v) = (a u) (a v) + (b u) (b v) - p ((a u) (b v) + (b u) (a v)) - sqrt (Du Dv)` with `p = a b`, `Du = 1 + 2 p (a u) (b u) - p^2 - (a u)^2 - (b u)^2`, `Dv` likewise.
So bounds of the five products of the new quadrilateral give bounds of `u v` (`flip_vec`, checked with affine forms), and a region of `M0` in which every configuration is congruent to `X` gives a region of `M1`: `goes_flip`. -/

noncomputable section
namespace Lines.FlipR
open Tammes Tammes.Loc Tammes.Loc.K Real Lines.LocK
open scoped RealInnerProductSpace

/-! ## affine forms in five variables -/
structure Q5 where
  (a b c d e : ℚ)
structure R5 where
  (a b c d e : ℝ)
/-- `c + g . h` with an error at most `e` -/
structure Af where
  c : ℚ
  g : Q5
  e : ℚ
namespace Af
def G (r : Q5) (A : Af) : ℚ := |A.g.a| * r.a + |A.g.b| * r.b + |A.g.c| * r.c + |A.g.d| * r.d + |A.g.e| * r.e
def add (A B : Af) : Af := ⟨A.c + B.c, ⟨A.g.a + B.g.a, A.g.b + B.g.b, A.g.c + B.g.c, A.g.d + B.g.d, A.g.e + B.g.e⟩, A.e + B.e⟩
def sc (k : ℚ) (A : Af) : Af := ⟨k * A.c, ⟨k * A.g.a, k * A.g.b, k * A.g.c, k * A.g.d, k * A.g.e⟩, |k| * A.e⟩
def mul (r : Q5) (A B : Af) : Af :=
  ⟨A.c * B.c, ⟨A.c * B.g.a + B.c * A.g.a, A.c * B.g.b + B.c * A.g.b, A.c * B.g.c + B.c * A.g.c, A.c * B.g.d + B.c * A.g.d, A.c * B.g.e + B.c * A.g.e⟩,
    A.G r * B.G r + A.e * (|B.c| + B.G r) + B.e * (|A.c| + A.G r) + A.e * B.e⟩
def con (k : ℚ) : Af := ⟨k, ⟨0, 0, 0, 0, 0⟩, 0⟩
def lo (r : Q5) (A : Af) : ℚ := A.c - A.G r - A.e

/-- the deviations `h` are at most `r` -/
structure Sm (r : Q5) (h : R5) : Prop where
  a : |h.a| ≤ r.a
  b : |h.b| ≤ r.b
  c : |h.c| ≤ r.c
  d : |h.d| ≤ r.d
  e : |h.e| ≤ r.e
def lin (g : Q5) (h : R5) : ℝ := g.a * h.a + g.b * h.b + g.c * h.c + g.d * h.d + g.e * h.e
/-- the real number `x` is described by the form -/
def Is (h : R5) (A : Af) (x : ℝ) : Prop := |x - (A.c + lin A.g h)| ≤ A.e

variable {r : Q5} {h : R5}
theorem lin_le (s : Sm r h) (A : Af) : |lin A.g h| ≤ (A.G r : ℚ) := by
  have k (g : ℚ) {t : ℝ} {ρ : ℚ} (ht : |t| ≤ ρ) : |(g : ℝ) * t| ≤ |(g : ℝ)| * ρ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  unfold lin G
  push_cast
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (k _ s.a) (k _ s.b))) (k _ s.c))) (k _ s.d))) (k _ s.e))
theorem Is.add {A B : Af} {x y : ℝ} (a : Is h A x) (b : Is h B y) : Is h (A.add B) (x + y) := by
  unfold Is at *
  have e : x + y - ((A.add B).c + lin (A.add B).g h) = (x - (A.c + lin A.g h)) + (y - (B.c + lin B.g h)) := by simp only [Af.add, lin]; push_cast; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  simp only [Af.add]; push_cast; exact add_le_add a b
theorem Is.sc {A : Af} {x : ℝ} (k : ℚ) (a : Is h A x) : Is h (A.sc k) (k * x) := by
  unfold Is at *
  have e : k * x - ((A.sc k).c + lin (A.sc k).g h) = k * (x - (A.c + lin A.g h)) := by simp only [Af.sc, lin]; push_cast; ring
  rw [e, abs_mul]
  simp only [Af.sc]; push_cast; exact mul_le_mul_of_nonneg_left a (abs_nonneg _)
theorem Is.con (k : ℚ) : Is h (con k) k := by simp [Is, Af.con, lin]
theorem Is.mul (s : Sm r h) {A B : Af} {x y : ℝ} (a : Is h A x) (b : Is h B y) : Is h (Af.mul r A B) (x * y) := by
  have la := lin_le s A
  have lb := lin_le s B
  unfold Is at *
  have e : x * y - ((Af.mul r A B).c + lin (Af.mul r A B).g h) =
      lin A.g h * lin B.g h + (x - (A.c + lin A.g h)) * (B.c + lin B.g h) + (y - (B.c + lin B.g h)) * (A.c + lin A.g h) + (x - (A.c + lin A.g h)) * (y - (B.c + lin B.g h)) := by
    simp only [Af.mul, lin]; push_cast; ring
  rw [e]
  generalize x - (A.c + lin A.g h) = s1 at *
  generalize y - (B.c + lin B.g h) = s2 at *
  generalize lin A.g h = l1 at *
  generalize lin B.g h = l2 at *
  have g1 : (0:ℝ) ≤ (A.G r : ℚ) := (abs_nonneg _).trans la
  have g2 : (0:ℝ) ≤ (B.G r : ℚ) := (abs_nonneg _).trans lb
  have e1 : (0:ℝ) ≤ (A.e : ℝ) := (abs_nonneg _).trans a
  have e2 : (0:ℝ) ≤ (B.e : ℝ) := (abs_nonneg _).trans b
  have t1 : |(B.c : ℝ) + l2| ≤ |(B.c : ℝ)| + (B.G r : ℚ) := (abs_add_le _ _).trans (add_le_add le_rfl lb)
  have t2 : |(A.c : ℝ) + l1| ≤ |(A.c : ℝ)| + (A.G r : ℚ) := (abs_add_le _ _).trans (add_le_add le_rfl la)
  refine (abs_add_le _ _).trans ?_
  simp only [Af.mul]; push_cast
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_ <;> rw [abs_mul]
  · exact mul_le_mul la lb (abs_nonneg _) g1
  · exact mul_le_mul a t1 (abs_nonneg _) e1
  · exact mul_le_mul b t2 (abs_nonneg _) e2
  · exact mul_le_mul a b (abs_nonneg _) e1
theorem Is.lo_le (s : Sm r h) {A : Af} {x : ℝ} (a : Is h A x) : ((A.lo r : ℚ) : ℝ) ≤ x := by
  have l := (abs_le.mp (lin_le s A)).1
  have k := (abs_le.mp a).1
  unfold lo; push_cast; linarith
end Af
open Af

/-! ## the five products -/
section forms
variable (r m : Q5)
def fp : Af := ⟨m.a, ⟨1, 0, 0, 0, 0⟩, 0⟩
def fx : Af := ⟨m.b, ⟨0, 1, 0, 0, 0⟩, 0⟩
def fy : Af := ⟨m.c, ⟨0, 0, 1, 0, 0⟩, 0⟩
def fz : Af := ⟨m.d, ⟨0, 0, 0, 1, 0⟩, 0⟩
def fw : Af := ⟨m.e, ⟨0, 0, 0, 0, 1⟩, 0⟩
/-- `1 + 2 p x y - p^2 - x^2 - y^2` -/
def fD (p x y : Af) : Af := (con 1).add (((Af.mul r (Af.mul r p x) y).sc 2).add (((Af.mul r p p).add ((Af.mul r x x).add (Af.mul r y y))).sc (-1)))
/-- `x z + y w - p (x w + y z)` -/
def fP (p x y z w : Af) : Af := ((Af.mul r x z).add (Af.mul r y w)).add ((Af.mul r p ((Af.mul r x w).add (Af.mul r y z))).sc (-1))
/-- `1 - p^2` -/
def fO (p : Af) : Af := (con 1).add ((Af.mul r p p).sc (-1))
/-- `y - p x` -/
def fC (p x y : Af) : Af := y.add ((Af.mul r p x).sc (-1))
def lowF (q0 lam mu : ℚ) : Af := (fP r (fp m) (fx m) (fy m) (fz m) (fw m)).add ((((fO r (fp m)).sc q0).add (((fD r (fp m) (fx m) (fy m)).sc (lam / 2)).add ((fD r (fp m) (fz m) (fw m)).sc (mu / 2)))).sc (-1))
def uppF (q1 t : ℚ) : Af := ((fO r (fp m)).sc q1).add (((fP r (fp m) (fx m) (fy m) (fz m) (fw m)).sc (-1)).add (con t))
/-- the test: `q0 ≤ u v ≤ q1`, and the triangles of the other diagonal have the same orientation -/
def numOk (q0 q1 lam mu t : ℚ) : Bool :=
  decide (0 < lam) && decide (0 < mu) && decide (1 ≤ lam * mu) && decide (0 ≤ (lowF r m q0 lam mu).lo r) && decide (0 ≤ t) && decide (0 ≤ (fD r (fp m) (fx m) (fy m)).lo r) && decide (0 ≤ (fD r (fp m) (fz m) (fw m)).lo r) &&
  decide (t * t ≤ (fD r (fp m) (fx m) (fy m)).lo r * (fD r (fp m) (fz m) (fw m)).lo r) && decide (0 ≤ (uppF r m q1 t).lo r) && decide (0 < (fO r (fp m)).lo r) &&
  decide (0 < (fC r (fp m) (fx m) (fy m)).lo r) && decide (0 < (fC r (fp m) (fz m) (fw m)).lo r) && decide (0 < (fC r (fp m) (fy m) (fx m)).lo r) && decide (0 < (fC r (fp m) (fw m) (fz m)).lo r)
end forms

section real
variable {r m : Q5} {h : R5}
theorem isD (s : Sm r h) {P X Y : Af} {p x y : ℝ} (a : Is h P p) (b : Is h X x) (c : Is h Y y) : Is h (fD r P X Y) (1 + 2 * p * x * y - p ^ 2 - x ^ 2 - y ^ 2) := by
  have := (Is.con (h := h) 1).add ((((a.mul s b).mul s c).sc 2).add (((a.mul s a).add ((b.mul s b).add (c.mul s c))).sc (-1)))
  refine Eq.mp (congrArg (Is h (fD r P X Y)) ?_) this
  push_cast; ring
theorem isP (s : Sm r h) {P X Y Z W : Af} {p x y z w : ℝ} (a : Is h P p) (b : Is h X x) (c : Is h Y y) (d : Is h Z z) (e : Is h W w) : Is h (fP r P X Y Z W) (x * z + y * w - p * (x * w + y * z)) := by
  have := ((b.mul s d).add (c.mul s e)).add ((a.mul s ((b.mul s e).add (c.mul s d))).sc (-1))
  refine Eq.mp (congrArg (Is h (fP r P X Y Z W)) ?_) this
  push_cast; ring
theorem isO (s : Sm r h) {P : Af} {p : ℝ} (a : Is h P p) : Is h (fO r P) (1 - p ^ 2) := by
  have := (Is.con (h := h) 1).add ((a.mul s a).sc (-1))
  refine Eq.mp (congrArg (Is h (fO r P)) ?_) this
  push_cast; ring
theorem isC (s : Sm r h) {P X Y : Af} {p x y : ℝ} (a : Is h P p) (b : Is h X x) (c : Is h Y y) : Is h (fC r P X Y) (y - p * x) := by
  have := c.add ((a.mul s b).sc (-1))
  refine Eq.mp (congrArg (Is h (fC r P X Y)) ?_) this
  push_cast; ring

/-- the bounds of the product `q` of the other diagonal; `s1`, `s2` are the determinants of the two triangles -/
theorem num_sound {q0 q1 lam mu t : ℚ} (ok : numOk r m q0 q1 lam mu t = true) {p x y z w q s1 s2 : ℝ} (hp : |p - m.a| ≤ r.a) (hx : |x - m.b| ≤ r.b) (hy : |y - m.c| ≤ r.c) (hz : |z - m.d| ≤ r.d) (hw : |w - m.e| ≤ r.e)
    (h1 : 0 < s1) (h2 : 0 < s2) (d1 : s1 ^ 2 = 1 + 2 * p * x * y - p ^ 2 - x ^ 2 - y ^ 2) (d2 : s2 ^ 2 = 1 + 2 * p * z * w - p ^ 2 - z ^ 2 - w ^ 2) (hq : (1 - p ^ 2) * q = x * z + y * w - p * (x * w + y * z) - s1 * s2) :
    (q0 : ℝ) ≤ q ∧ q ≤ q1 ∧ 0 < 1 - p ^ 2 ∧ 0 < y - p * x ∧ 0 < w - p * z ∧ 0 < x - p * y ∧ 0 < z - p * w := by
  simp only [numOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩, k14⟩ := ok
  let h : R5 := ⟨p - m.a, x - m.b, y - m.c, z - m.d, w - m.e⟩
  have s : Sm r h := ⟨hp, hx, hy, hz, hw⟩
  have ip : Is h (fp m) p := by simp [Is, fp, Af.lin, h]
  have ix : Is h (fx m) x := by simp [Is, fx, Af.lin, h]
  have iy : Is h (fy m) y := by simp [Is, fy, Af.lin, h]
  have iz : Is h (fz m) z := by simp [Is, fz, Af.lin, h]
  have iw : Is h (fw m) w := by simp [Is, fw, Af.lin, h]
  have pos {A : Af} {v : ℝ} (i : Is h A v) (k : 0 < A.lo r) : 0 < v := lt_of_lt_of_le (by exact_mod_cast k) (i.lo_le s)
  have nn {A : Af} {v : ℝ} (i : Is h A v) (k : 0 ≤ A.lo r) : 0 ≤ v := le_trans (by exact_mod_cast k) (i.lo_le s)
  have O := pos (isO s ip) k10
  have iu := isD s ip ix iy
  have iv := isD s ip iz iw
  have iP := isP s ip ix iy iz iw
  have L := nn (iP.add ((((isO s ip).sc q0).add ((iu.sc (lam / 2)).add (iv.sc (mu / 2)))).sc (-1))) k4
  have U := nn (((isO s ip).sc q1).add ((iP.sc (-1)).add (Is.con t))) k9
  rw [← d1, ← d2] at L
  push_cast at L U
  have k1' : (0:ℝ) < lam := by exact_mod_cast k1
  have k2' : (0:ℝ) < mu := by exact_mod_cast k2
  have k3' : (1:ℝ) ≤ lam * mu := by exact_mod_cast k3
  have am : 2 * (s1 * s2) ≤ lam * s1 ^ 2 + mu * s2 ^ 2 := by
    have e : lam * (lam * s1 ^ 2 + mu * s2 ^ 2 - 2 * (s1 * s2)) = (lam * s1 - s2) ^ 2 + (lam * mu - 1) * s2 ^ 2 := by ring
    have : 0 ≤ lam * (lam * s1 ^ 2 + mu * s2 ^ 2 - 2 * (s1 * s2)) := by rw [e]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
    have := nonneg_of_mul_nonneg_right this k1'
    linarith
  have tt : (t : ℝ) ≤ s1 * s2 := by
    have a1 := iu.lo_le s
    have a2 := iv.lo_le s
    rw [← d1] at a1
    rw [← d2] at a2
    have b1 : (0:ℝ) ≤ ((fD r (fp m) (fx m) (fy m)).lo r : ℚ) := by exact_mod_cast k6
    have b2 : (0:ℝ) ≤ ((fD r (fp m) (fz m) (fw m)).lo r : ℚ) := by exact_mod_cast k7
    have k8' : (t : ℝ) * t ≤ ((fD r (fp m) (fx m) (fy m)).lo r : ℚ) * ((fD r (fp m) (fz m) (fw m)).lo r : ℚ) := by exact_mod_cast k8
    refine abs_le_of_sq_le_sq' (a := (t : ℝ)) (b := s1 * s2) ?_ (mul_pos h1 h2).le |>.2
    calc (t : ℝ) ^ 2 = t * t := by ring
      _ ≤ _ := k8'
      _ ≤ s1 ^ 2 * s2 ^ 2 := mul_le_mul a1 a2 b2 (sq_nonneg _)
      _ = (s1 * s2) ^ 2 := by ring
  refine ⟨?_, ?_, O, pos (isC s ip ix iy) k11, pos (isC s ip iz iw) k12, pos (isC s ip iy ix) k13, pos (isC s ip iw iz) k14⟩
  · refine le_of_mul_le_mul_left ?_ O
    rw [hq]; linarith
  · refine le_of_mul_le_mul_left ?_ O
    rw [hq]; linarith
end real

/-! ## four vectors -/
theorem flip_vec {r m : Q5} {q0 q1 lam mu t : ℚ} (ok : numOk r m q0 q1 lam mu t = true) {a b u v : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (o1 : 0 < s * det3 a b u) (o2 : 0 < s * det3 b a v) (hp : |⟪a, b⟫ - m.a| ≤ r.a) (hx : |⟪a, u⟫ - m.b| ≤ r.b) (hy : |⟪b, u⟫ - m.c| ≤ r.c) (hz : |⟪a, v⟫ - m.d| ≤ r.d) (hw : |⟪b, v⟫ - m.e| ≤ r.e) :
    ((q0 : ℝ) ≤ ⟪u, v⟫ ∧ ⟪u, v⟫ ≤ q1) ∧ 0 < s * det3 a v u ∧ 0 < s * det3 v b u := by
  have n {x : V} (hx : ‖x‖ = 1) : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have e2 : det3 b a v = - det3 a b v := by unfold det3; ring
  have g1 := gram_det a b u u
  have g2 := gram_det a b v v
  have g3 := gram_det a b u v
  rw [n ha, n hb, n hu, real_inner_comm a u, real_inner_comm b u] at g1
  rw [n ha, n hb, n hv, real_inner_comm a v, real_inner_comm b v] at g2
  rw [n ha, n hb, real_inner_comm a u, real_inner_comm b u] at g3
  have c1 : ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ * ⟪a, b⟫ = 1 - ⟪a, b⟫ ^ 2 := by rw [n ha, n hb]; ring
  -- the triangles of the other diagonal
  have t1 : (1 - ⟪a, b⟫ ^ 2) * det3 a v u = (⟪b, v⟫ - ⟪a, b⟫ * ⟪a, v⟫) * det3 a b u + (⟪b, u⟫ - ⟪a, b⟫ * ⟪a, u⟫) * det3 b a v := by
    have : (⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ * ⟪a, b⟫) * det3 a v u = (⟪a, a⟫ * ⟪b, v⟫ - ⟪a, b⟫ * ⟪a, v⟫) * det3 a b u + (⟪a, a⟫ * ⟪b, u⟫ - ⟪a, b⟫ * ⟪a, u⟫) * det3 b a v := by simp only [Turn.inner_c, det3]; ring
    rw [c1, n ha, one_mul, one_mul] at this
    exact this
  have t2 : (1 - ⟪a, b⟫ ^ 2) * det3 v b u = (⟪a, v⟫ - ⟪a, b⟫ * ⟪b, v⟫) * det3 a b u + (⟪a, u⟫ - ⟪a, b⟫ * ⟪b, u⟫) * det3 b a v := by
    have : (⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ * ⟪a, b⟫) * det3 v b u = (⟪b, b⟫ * ⟪a, v⟫ - ⟪a, b⟫ * ⟪b, v⟫) * det3 a b u + (⟪b, b⟫ * ⟪a, u⟫ - ⟪a, b⟫ * ⟪b, u⟫) * det3 b a v := by simp only [Turn.inner_c, det3]; ring
    rw [c1, n hb, one_mul, one_mul] at this
    exact this
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := num_sound ok (q := ⟪u, v⟫) hp hx hy hz hw o1 o2 (by linear_combination ss * det3 a b u ^ 2 + g1) (by rw [e2]; linear_combination ss * det3 a b v ^ 2 + g2)
    (by rw [e2]; linear_combination (-(det3 a b u * det3 a b v)) * ss - g3)
  refine ⟨⟨l1, l2⟩, ?_, ?_⟩
  · refine (mul_pos_iff_of_pos_right l3).mp ?_
    have : s * det3 a v u * (1 - ⟪a, b⟫ ^ 2) = (⟪b, v⟫ - ⟪a, b⟫ * ⟪a, v⟫) * (s * det3 a b u) + (⟪b, u⟫ - ⟪a, b⟫ * ⟪a, u⟫) * (s * det3 b a v) := by linear_combination s * t1
    rw [this]; exact add_pos (mul_pos l5 o1) (mul_pos l4 o2)
  · refine (mul_pos_iff_of_pos_right l3).mp ?_
    have : s * det3 v b u * (1 - ⟪a, b⟫ ^ 2) = (⟪a, v⟫ - ⟪a, b⟫ * ⟪b, v⟫) * (s * det3 a b u) + (⟪a, u⟫ - ⟪a, b⟫ * ⟪b, u⟫) * (s * det3 b a v) := by linear_combination s * t2
    rw [this]; exact add_pos (mul_pos l7 o1) (mul_pos l6 o2)
end Lines.FlipR
#print axioms Lines.FlipR.flip_vec
