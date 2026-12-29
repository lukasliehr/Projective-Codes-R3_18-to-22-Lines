import Tammes.LocAngle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-! # Local uniqueness, part 2: the angles around a vertex add up to `2 π`

No hull is needed: the triangles `v a b` along a closed chain of neighbours have the same orientation, there are at most six of them, and all angles are below `2π/3`. -/

noncomputable section
namespace Tammes.Loc
open Real ComplexConjugate
open scoped RealInnerProductSpace

theorem inner3 (a b : V) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- a complex coordinate of the plane orthogonal to `v`, with a prescribed orientation -/
theorem frame {v : V} (hv : ‖v‖ = 1) {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ ζ : V → ℂ, ∀ a c, ζ c * conj (ζ a) = ⟨⟪a, c⟫ - ⟪v, a⟫ * ⟪v, c⟫, e * det3 v a c⟩ := by
  have ho : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => v) := ⟨fun _ => hv, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have b0 := hb 0 (Set.mem_singleton 0)
  -- the determinant of the basis is a sign
  have g (i j : Fin 3) : ⟪b i, b j⟫ = if i = j then (1:ℝ) else 0 := orthonormal_iff_ite.mp b.orthonormal i j
  have d2 : det3 (b 0) (b 1) (b 2) ^ 2 = 1 := by
    have gram : det3 (b 0) (b 1) (b 2) ^ 2 = ⟪b 0, b 0⟫ * (⟪b 1, b 1⟫ * ⟪b 2, b 2⟫ - ⟪b 1, b 2⟫ ^ 2)
        - ⟪b 0, b 1⟫ * (⟪b 0, b 1⟫ * ⟪b 2, b 2⟫ - ⟪b 1, b 2⟫ * ⟪b 0, b 2⟫) + ⟪b 0, b 2⟫ * (⟪b 0, b 1⟫ * ⟪b 1, b 2⟫ - ⟪b 1, b 1⟫ * ⟪b 0, b 2⟫) := by
      simp only [inner3]; unfold det3; ring
    rw [gram]; simp [g]
  have exp (x : V) : x = ⟪b 0, x⟫ • b 0 + ⟪b 1, x⟫ • b 1 + ⟪b 2, x⟫ • b 2 := by
    have := (b.sum_repr x).symm
    rwa [Fin.sum_univ_three, b.repr_apply_apply, b.repr_apply_apply, b.repr_apply_apply] at this
  have area (a c : V) : det3 v a c = det3 (b 0) (b 1) (b 2) * (⟪b 1, a⟫ * ⟪b 2, c⟫ - ⟪b 2, a⟫ * ⟪b 1, c⟫) := by
    have ea := exp a
    have ec := exp c
    generalize ⟪b 0, a⟫ = a0 at ea; generalize ⟪b 1, a⟫ = a1 at ea ⊢; generalize ⟪b 2, a⟫ = a2 at ea ⊢
    generalize ⟪b 0, c⟫ = c0 at ec; generalize ⟪b 1, c⟫ = c1 at ec ⊢; generalize ⟪b 2, c⟫ = c2 at ec ⊢
    rw [ea, ec, ← b0]
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have part (a c : V) : ⟪b 1, a⟫ * ⟪b 1, c⟫ + ⟪b 2, a⟫ * ⟪b 2, c⟫ = ⟪a, c⟫ - ⟪v, a⟫ * ⟪v, c⟫ := by
    have eq := b.sum_inner_mul_inner a c
    rw [Fin.sum_univ_three, b0, real_inner_comm v a, real_inner_comm (b 1) a, real_inner_comm (b 2) a] at eq
    linarith only [eq]
  obtain ⟨k, hk, hk2⟩ : ∃ k : ℝ, k ^ 2 = 1 ∧ k * det3 (b 0) (b 1) (b 2) = 1 := ⟨det3 (b 0) (b 1) (b 2), d2, by rw [← sq]; exact d2⟩
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  -- multiply the imaginary part by the sign
  refine ⟨fun x => ⟨⟪b 1, x⟫, (e * det3 (b 0) (b 1) (b 2)) * ⟪b 2, x⟫⟩, fun a c => ?_⟩
  have q : (e * det3 (b 0) (b 1) (b 2)) ^ 2 = 1 := by rw [mul_pow, he2, d2, one_mul]
  rw [← part, area]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linear_combination (⟪b 2, a⟫ * ⟪b 2, c⟫) * q
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

/-- one angle as a difference of arguments -/
theorem angle_coe {v a c : V} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) {e : ℝ} {ζ : V → ℂ}
    (hz : ∀ a c, ζ c * conj (ζ a) = ⟨⟪a, c⟫ - ⟪v, a⟫ * ⟪v, c⟫, e * det3 v a c⟩) (pos : 0 < e * det3 v a c) :
    ζ a ≠ 0 ∧ ζ c ≠ 0 ∧ 0 < angle ⟪a, c⟫ ⟪v, a⟫ ⟪v, c⟫ ∧ (angle ⟪a, c⟫ ⟪v, a⟫ ⟪v, c⟫ : Real.Angle) = ((ζ c).arg : Real.Angle) - ((ζ a).arg : Real.Angle) ∧
      angle ⟪a, c⟫ ⟪v, a⟫ ⟪v, c⟫ < π := by
  have w := hz a c
  have im : (ζ c * conj (ζ a)).im = e * det3 v a c := by rw [w]
  have re : (ζ c * conj (ζ a)).re = ⟪a, c⟫ - ⟪v, a⟫ * ⟪v, c⟫ := by rw [w]
  have ne : ζ c * conj (ζ a) ≠ 0 := fun h => by rw [h, Complex.zero_im] at im; exact pos.ne im
  have nc := left_ne_zero_of_mul ne
  have na : ζ a ≠ 0 := fun h => right_ne_zero_of_mul ne (by rw [h, map_zero])
  have nrm (x : V) (hx : ‖x‖ = 1) : ‖ζ x‖ ^ 2 = 1 - ⟪v, x⟫ ^ 2 := by
    have h := congrArg Complex.re (hz x x)
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
    have h' : ‖ζ x‖ ^ 2 = ⟪x, x⟫ - ⟪v, x⟫ * ⟪v, x⟫ := h
    rw [h', real_inner_self_eq_norm_sq, hx]; ring
  have n : ‖ζ c * conj (ζ a)‖ = √((1 - ⟪v, a⟫ ^ 2) * (1 - ⟪v, c⟫ ^ 2)) := by
    rw [norm_mul, Complex.norm_conj, ← nrm a ha, ← nrm c hc, ← mul_pow, sqrt_sq (by positivity), mul_comm]
  have ar : (ζ c * conj (ζ a)).arg = angle ⟪a, c⟫ ⟪v, a⟫ ⟪v, c⟫ := by
    rw [Complex.arg_of_im_nonneg_of_ne_zero (by rw [im]; exact pos.le) ne, n, re, angle]
  refine ⟨na, nc, ?_, ?_, ?_⟩
  · rw [← ar]
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (by rw [im]; exact pos.le)) fun h => ?_
    have := (Complex.arg_eq_zero_iff.mp h.symm).2
    rw [im] at this; exact pos.ne' this
  · rw [← ar, Complex.arg_mul_coe_angle nc (by rwa [ne_eq, map_eq_zero]), Complex.arg_conj_coe_angle, sub_eq_add_neg]
  · rw [← ar]
    refine lt_of_le_of_ne (Complex.arg_le_pi _) fun h => ?_
    have := (Complex.arg_eq_pi_iff.mp h).2
    rw [im] at this; exact pos.ne' this

/-- the consecutive pairs of the closed chain `x, l, x0` -/
def arcs {α : Type*} (x0 : α) : α → List α → List (α × α)
  | x, [] => [(x, x0)]
  | x, y :: l => (x, y) :: arcs x0 y l

theorem arcs_length {α : Type*} (x0 x : α) (l : List α) : (arcs x0 x l).length = l.length + 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp [arcs, ih]

/-- **The angle sum.** `s` marks the corners whose angle is only known to be below `π`; the others are below `2π/3`. -/
theorem angle_sum {ι : Type*} {Y : ι → V} (hY : ∀ i, ‖Y i‖ = 1) {e : ℝ} (he : e = 1 ∨ e = -1) (v u : ι) (l : List ι) (s : ι × ι → Bool)
    (hl : 2 * (l.length + 1) + ((arcs u u l).filter s).length ≤ 12)
    (h : ∀ p ∈ arcs u u l, 0 < e * det3 (Y v) (Y p.1) (Y p.2) ∧ (s p = false →
      -(1 / 2) < (⟪Y p.1, Y p.2⟫ - ⟪Y v, Y p.1⟫ * ⟪Y v, Y p.2⟫) / √((1 - ⟪Y v, Y p.1⟫ ^ 2) * (1 - ⟪Y v, Y p.2⟫ ^ 2)))) :
    ((arcs u u l).map fun p => angle ⟪Y p.1, Y p.2⟫ ⟪Y v, Y p.1⟫ ⟪Y v, Y p.2⟫).sum = 2 * π := by
  obtain ⟨ζ, hz⟩ := frame (hY v) he
  have tele : ∀ (l : List ι) (x : ι), (∀ p ∈ arcs u x l, 0 < e * det3 (Y v) (Y p.1) (Y p.2)) →
      ((((arcs u x l).map fun p => angle ⟪Y p.1, Y p.2⟫ ⟪Y v, Y p.1⟫ ⟪Y v, Y p.2⟫).sum : ℝ) : Real.Angle)
        = ((ζ (Y u)).arg : Real.Angle) - ((ζ (Y x)).arg : Real.Angle) := by
    intro l
    induction l with
    | nil =>
      intro x hx
      simp only [arcs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact (angle_coe (hY x) (hY u) hz (hx (x, u) (by simp [arcs]))).2.2.2.1
    | cons y l ih =>
      intro x hx
      simp only [arcs, List.map_cons, List.sum_cons, Real.Angle.coe_add]
      rw [ih y fun p hp => hx p (by simp [arcs, hp]), (angle_coe (hY x) (hY y) hz (hx (x, y) (by simp [arcs]))).2.2.2.1]
      abel
  have t := tele l u fun p hp => (h p hp).1
  rw [sub_self] at t
  obtain ⟨n, hn⟩ := Real.Angle.coe_eq_zero_iff.mp t
  have pos : 0 < ((arcs u u l).map fun p => angle ⟪Y p.1, Y p.2⟫ ⟪Y v, Y p.1⟫ ⟪Y v, Y p.2⟫).sum := by
    refine List.sum_pos _ (fun x hx => ?_) (by cases l <;> simp [arcs])
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (angle_coe (hY p.1) (hY p.2) hz (h p hp).1).2.2.1
  have small : ((arcs u u l).map fun p => angle ⟪Y p.1, Y p.2⟫ ⟪Y v, Y p.1⟫ ⟪Y v, Y p.2⟫).sum < 4 * π := by
    have third : arccos (-(1 / 2)) = 2 * π / 3 := by
      rw [arccos_neg, ← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]; ring
    have b : ∀ p ∈ arcs u u l, angle ⟪Y p.1, Y p.2⟫ ⟪Y v, Y p.1⟫ ⟪Y v, Y p.2⟫ < 2 * π / 3 + (if s p then π / 3 else 0) := by
      intro p hp
      have c := h p hp
      have a0 := angle_coe (hY p.1) (hY p.2) hz c.1
      have a1 := a0.2.2.1
      cases sp : s p with
      | true =>
        rw [if_pos rfl]
        linarith [a0.2.2.2.2]
      | false =>
        rw [if_neg (by simp), add_zero, ← third, angle]
        have le1 : (⟪Y p.1, Y p.2⟫ - ⟪Y v, Y p.1⟫ * ⟪Y v, Y p.2⟫) / √((1 - ⟪Y v, Y p.1⟫ ^ 2) * (1 - ⟪Y v, Y p.2⟫ ^ 2)) ≤ 1 := by
          by_contra! hc
          rw [angle, arccos_of_one_le hc.le] at a1
          exact lt_irrefl _ a1
        have c2 := c.2 sp
        exact strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith [c2], le1⟩ c2
    have t : ∀ L : List (ι × ι), L ≠ [] → (∀ p ∈ L, angle ⟪Y p.1, Y p.2⟫ ⟪Y v, Y p.1⟫ ⟪Y v, Y p.2⟫ < 2 * π / 3 + (if s p then π / 3 else 0)) →
        (L.map fun p => angle ⟪Y p.1, Y p.2⟫ ⟪Y v, Y p.1⟫ ⟪Y v, Y p.2⟫).sum < ((2 * L.length + (L.filter s).length : ℕ) : ℝ) * (π / 3) := by
      intro L
      induction L with
      | nil => intro h; exact absurd rfl h
      | cons x L ih =>
        intro _ hx
        rw [List.map_cons, List.sum_cons]
        have h1 := hx x (by simp)
        have e : ((2 * (x :: L).length + ((x :: L).filter s).length : ℕ) : ℝ) * (π / 3)
            = (2 * π / 3 + (if s x then π / 3 else 0)) + ((2 * L.length + (L.filter s).length : ℕ) : ℝ) * (π / 3) := by
          cases sx : s x <;> simp [sx] <;> ring
        rw [e]
        rcases eq_or_ne L [] with rfl | ne
        · simpa using h1
        · exact add_lt_add h1 (ih ne fun y hy => hx y (by simp [hy]))
    have s1 := t _ (by cases l <;> simp [arcs]) b
    rw [arcs_length] at s1
    have : ((2 * (l.length + 1) + ((arcs u u l).filter s).length : ℕ) : ℝ) ≤ 12 := by exact_mod_cast hl
    nlinarith [pi_pos]
  rw [← hn] at pos small ⊢
  rw [zsmul_eq_mul] at pos small ⊢
  have p1 : (0:ℝ) < n := by nlinarith [pi_pos]
  have p2 : (n:ℝ) < 2 := by nlinarith [pi_pos]
  have : n = 1 := by
    have a : 0 < n := by exact_mod_cast p1
    have b : n < 2 := by exact_mod_cast p2
    omega
  rw [this]; simp

end Tammes.Loc
