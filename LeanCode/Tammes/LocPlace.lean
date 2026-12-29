import Tammes.LocClose
import Tammes.Main

/-! # Local uniqueness, part 3: equal inner products on the edges give a congruent configuration

One face determines the orthogonal map; every further vertex is determined by an edge of placed vertices and the orientation. -/

noncomputable section
namespace Tammes.Loc
open Real
open scoped RealInnerProductSpace

/-- Cramer's rule -/
theorem cramer (a b c u : V) : det3 a b c • u = det3 u b c • a + det3 a u c • b + det3 a b u • c := by
  ext k
  fin_cases k <;> simp [det3] <;> ring

/-- Gram's formula -/
theorem det3_sq (a b c : V) : det3 a b c ^ 2 = ⟪a, a⟫ * (⟪b, b⟫ * ⟪c, c⟫ - ⟪b, c⟫ ^ 2)
        - ⟪a, b⟫ * (⟪a, b⟫ * ⟪c, c⟫ - ⟪b, c⟫ * ⟪a, c⟫) + ⟪a, c⟫ * (⟪a, b⟫ * ⟪b, c⟫ - ⟪b, b⟫ * ⟪a, c⟫) := by
  simp only [inner3]; unfold det3; ring

/-- the linear map with `x i ↦ y i`, for independent vectors `x0 x1 x2` -/
def transfer (x0 x1 x2 y0 y1 y2 : V) : V →ₗ[ℝ] V where
  toFun u := (det3 x0 x1 x2)⁻¹ • (det3 u x1 x2 • y0 + det3 x0 u x2 • y1 + det3 x0 x1 u • y2)
  map_add' u v := by
    ext k; simp [det3]; ring
  map_smul' t u := by
    ext k; simp [det3]; ring

/-- **The map of a face.** -/
theorem exists_map {x0 x1 x2 y0 y1 y2 : V} (hd : det3 x0 x1 x2 ≠ 0) (h00 : ⟪y0, y0⟫ = ⟪x0, x0⟫) (h11 : ⟪y1, y1⟫ = ⟪x1, x1⟫) (h22 : ⟪y2, y2⟫ = ⟪x2, x2⟫)
    (h01 : ⟪y0, y1⟫ = ⟪x0, x1⟫) (h12 : ⟪y1, y2⟫ = ⟪x1, x2⟫) (h20 : ⟪y2, y0⟫ = ⟪x2, x0⟫) :
    ∃ R : V ≃ₗᵢ[ℝ] V, R x0 = y0 ∧ R x1 = y1 ∧ R x2 = y2 ∧ ∀ u v w, det3 x0 x1 x2 * det3 (R u) (R v) (R w) = det3 y0 y1 y2 * det3 u v w := by
  set f := transfer x0 x1 x2 y0 y1 y2 with hf
  have val (u : V) : f u = (det3 x0 x1 x2)⁻¹ • (det3 u x1 x2 • y0 + det3 x0 u x2 • y1 + det3 x0 x1 u • y2) := rfl
  have exp (u : V) : u = (det3 x0 x1 x2)⁻¹ • (det3 u x1 x2 • x0 + det3 x0 u x2 • x1 + det3 x0 x1 u • x2) := by
    rw [← cramer, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have h10 : ⟪y1, y0⟫ = ⟪x1, x0⟫ := by rw [real_inner_comm, h01, real_inner_comm]
  have h21 : ⟪y2, y1⟫ = ⟪x2, x1⟫ := by rw [real_inner_comm, h12, real_inner_comm]
  have h02 : ⟪y0, y2⟫ = ⟪x0, x2⟫ := by rw [real_inner_comm, h20, real_inner_comm]
  have pres (u v : V) : ⟪f u, f v⟫ = ⟪u, v⟫ := by
    conv_rhs => rw [exp u, exp v]
    rw [val, val]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h00, h11, h22, h01, h12, h20, h10, h21, h02]
  let g : V →ₗᵢ[ℝ] V := f.isometryOfInner pres
  let R : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.ofSurjective g (LinearMap.surjective_of_injective (f := g.toLinearMap) g.injective)
  have hR (u : V) : R u = f u := rfl
  refine ⟨R, ?_, ?_, ?_, fun u v w => ?_⟩
  · rw [hR, val, show det3 x0 x0 x2 = 0 by unfold det3; ring, show det3 x0 x1 x0 = 0 by unfold det3; ring, zero_smul, zero_smul, add_zero, add_zero, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  · rw [hR, val, show det3 x1 x1 x2 = 0 by unfold det3; ring, show det3 x0 x1 x1 = 0 by unfold det3; ring, zero_smul, zero_smul, add_zero, zero_add, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  · rw [hR, val, show det3 x2 x1 x2 = 0 by unfold det3; ring, show det3 x0 x2 x2 = 0 by unfold det3; ring, zero_smul, zero_smul, zero_add, zero_add, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  · have lin : ∀ (z0 z1 z2 : V) (a b c a' b' c' a'' b'' c'' k : ℝ), det3 (k • (a • z0 + b • z1 + c • z2)) (k • (a' • z0 + b' • z1 + c' • z2)) (k • (a'' • z0 + b'' • z1 + c'' • z2))
        = k ^ 3 * (a * (b' * c'' - c' * b'') - b * (a' * c'' - c' * a'') + c * (a' * b'' - b' * a'')) * det3 z0 z1 z2 := by
      intro z0 z1 z2 a b c a' b' c' a'' b'' c'' k
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have e1 := lin y0 y1 y2 (det3 u x1 x2) (det3 x0 u x2) (det3 x0 x1 u) (det3 v x1 x2) (det3 x0 v x2) (det3 x0 x1 v) (det3 w x1 x2) (det3 x0 w x2) (det3 x0 x1 w) (det3 x0 x1 x2)⁻¹
    have e2 := lin x0 x1 x2 (det3 u x1 x2) (det3 x0 u x2) (det3 x0 x1 u) (det3 v x1 x2) (det3 x0 v x2) (det3 x0 x1 v) (det3 w x1 x2) (det3 x0 w x2) (det3 x0 x1 w) (det3 x0 x1 x2)⁻¹
    rw [← exp u, ← exp v, ← exp w] at e2
    rw [hR, hR, hR, val, val, val, e1, e2]
    ring

/-- a vector is determined by its products with two independent vectors, its length and the orientation -/
theorem third {a b u v : V} (hi : 0 < ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2) (h1 : ⟪a, u⟫ = ⟪a, v⟫) (h2 : ⟪b, u⟫ = ⟪b, v⟫) (h3 : ⟪u, u⟫ = ⟪v, v⟫)
    (h : 0 < det3 a b u * det3 a b v) : u = v := by
  have s : det3 a b u ^ 2 = det3 a b v ^ 2 := by rw [det3_sq, det3_sq, h1, h2, h3]
  have e : det3 a b u = det3 a b v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with h' | h'
    · exact h'
    · rw [h'] at h; nlinarith [sq_nonneg (det3 a b v)]
  have z : det3 a b (u - v) = 0 := by
    have : det3 a b (u - v) = det3 a b u - det3 a b v := by simp only [det3, PiLp.sub_apply]; ring
    rw [this, e, sub_self]
  have g := det3_sq a b (u - v)
  have k1 : ⟪a, u - v⟫ = 0 := by rw [inner_sub_right, h1, sub_self]
  have k2 : ⟪b, u - v⟫ = 0 := by rw [inner_sub_right, h2, sub_self]
  rw [z, k1, k2] at g
  have n : ⟪u - v, u - v⟫ = 0 := by
    have : (⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2) * ⟪u - v, u - v⟫ = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hi.ne'
  exact sub_eq_zero.mp (inner_self_eq_zero.mp n)

variable {N : ℕ}

/-- a face and its rotations -/
def rots (f : Triple N) : List (Triple N) := [f, (f.2.1, f.2.2, f.1), (f.2.2, f.1, f.2.1)]

theorem map_of_edges {X Y : Fin N → V} (hX : ∀ i, ‖X i‖ = 1) (hY : ∀ i, ‖Y i‖ = 1) {M : List (Triple N)} {e d : ℝ} (hd : d = 1 ∨ d = -1)
    (oX : ∀ f ∈ M, 0 < d * det3 (X f.1) (X f.2.1) (X f.2.2)) (oY : ∀ f ∈ M, 0 < e * det3 (Y f.1) (Y f.2.1) (Y f.2.2))
    (eq : ∀ f ∈ M, ⟪Y f.1, Y f.2.1⟫ = ⟪X f.1, X f.2.1⟫ ∧ ⟪Y f.2.1, Y f.2.2⟫ = ⟪X f.2.1, X f.2.2⟫ ∧ ⟪Y f.2.2, Y f.1⟫ = ⟪X f.2.2, X f.1⟫)
    {f0 : Triple N} (h0 : f0 ∈ M)
    (cover : ∀ P : Fin N → Prop, P f0.1 → P f0.2.1 → P f0.2.2 → (∀ f ∈ M, ∀ g ∈ rots f, P g.1 → P g.2.1 → P g.2.2) → ∀ i, P i) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, Y i = R (X i) := by
  have u (Z : Fin N → V) (hZ : ∀ i, ‖Z i‖ = 1) (i) : ⟪Z i, Z i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hZ, one_pow]
  have x0 := oX f0 h0
  have nz : det3 (X f0.1) (X f0.2.1) (X f0.2.2) ≠ 0 := fun h => by rw [h, mul_zero] at x0; exact lt_irrefl _ x0
  obtain ⟨a1, a2, a3⟩ := eq f0 h0
  obtain ⟨R, r0, r1, r2, rd⟩ := exists_map nz (by rw [u Y hY, u X hX]) (by rw [u Y hY, u X hX]) (by rw [u Y hY, u X hX]) a1 a2 a3
  have y0 := oY f0 h0
  have rotX {Z : Fin N → V} {k : ℝ} (oZ : ∀ f ∈ M, 0 < k * det3 (Z f.1) (Z f.2.1) (Z f.2.2)) : ∀ f ∈ M, ∀ g ∈ rots f, 0 < k * det3 (Z g.1) (Z g.2.1) (Z g.2.2) := by
    intro f hf g hg
    have h := oZ f hf
    simp only [rots, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact h
    · convert h using 2; unfold det3; ring
    · convert h using 2; unfold det3; ring
  have rotE : ∀ f ∈ M, ∀ g ∈ rots f, ⟪Y g.1, Y g.2.1⟫ = ⟪X g.1, X g.2.1⟫ ∧ ⟪Y g.2.1, Y g.2.2⟫ = ⟪X g.2.1, X g.2.2⟫ ∧ ⟪Y g.2.2, Y g.1⟫ = ⟪X g.2.2, X g.1⟫ := by
    intro f hf g hg
    obtain ⟨b1, b2, b3⟩ := eq f hf
    simp only [rots, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨b1, b2, b3⟩
    · exact ⟨b2, b3, b1⟩
    · exact ⟨b3, b1, b2⟩
  have all := cover (fun i => Y i = R (X i)) r0.symm r1.symm r2.symm fun f hf g hg p1 p2 => by
    have hx := rotX oX f hf g hg
    have hy := rotX oY f hf g hg
    obtain ⟨b1, b2, b3⟩ := rotE f hf g hg
    have ab : 0 < ⟪X g.1, X g.1⟫ * ⟪X g.2.1, X g.2.1⟫ - ⟪X g.1, X g.2.1⟫ ^ 2 := by
      have s := det3_sq (X g.1) (X g.2.1) (X g.2.2)
      have p : 0 < det3 (X g.1) (X g.2.1) (X g.2.2) ^ 2 := by
        refine pow_pos ?_ 2 |>.trans_eq (sq_abs _)
        exact abs_pos.mpr fun h => by rw [h, mul_zero] at hx; exact lt_irrefl _ hx
      rw [u X hX, u X hX, u X hX] at s
      rw [u X hX, u X hX]
      have c : ⟪X g.2.1, X g.2.2⟫ ^ 2 ≤ 1 := by
        have := abs_real_inner_le_norm (X g.2.1) (X g.2.2)
        rw [hX, hX, one_mul] at this
        exact (sq_le_one_iff_abs_le_one _).mpr this
      generalize ⟪X g.1, X g.2.1⟫ = t at *
      generalize ⟪X g.2.1, X g.2.2⟫ = r at *
      generalize ⟪X g.1, X g.2.2⟫ = q at *
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr h), sq_nonneg (q - t * r)]
    have t : R.symm (Y g.2.2) = X g.2.2 := by
      refine third ab ?_ ?_ ?_ ?_
      · rw [← R.inner_map_map, R.apply_symm_apply, ← p1, real_inner_comm, b3, real_inner_comm]
      · rw [← R.inner_map_map, R.apply_symm_apply, ← p2, b2]
      · rw [← R.inner_map_map, R.apply_symm_apply, u Y hY, u X hX]
      · have k := rd (X g.1) (X g.2.1) (R.symm (Y g.2.2))
        rw [R.apply_symm_apply, ← p1, ← p2] at k
        -- signs
        have e2 : 0 < e ^ 2 := by
          refine pow_pos ?_ 2 |>.trans_eq (sq_abs _)
          exact abs_pos.mpr fun h => by rw [h, zero_mul] at hy; exact lt_irrefl _ hy
        have m1 := mul_pos (mul_pos x0 hy) (mul_pos y0 hx)
        have m2 : 0 < (d * e) ^ 2 * det3 (Y f0.1) (Y f0.2.1) (Y f0.2.2) ^ 2 * (det3 (X g.1) (X g.2.1) (R.symm (Y g.2.2)) * det3 (X g.1) (X g.2.1) (X g.2.2)) := by
          refine m1.trans_eq ?_
          linear_combination (d * e) ^ 2 * det3 (Y f0.1) (Y f0.2.1) (Y f0.2.2) * det3 (X g.1) (X g.2.1) (X g.2.2) * k
        by_contra! hn
        exact absurd (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn) (not_le.mpr m2)
    rw [← t, R.apply_symm_apply]
  exact ⟨R, all⟩

end Tammes.Loc
