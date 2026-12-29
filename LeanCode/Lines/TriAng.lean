import Tammes.LocAngle

/-! # Certified values of an angle of a spherical triangle

For an integer `k` the angle `2 * arctan (k / N)` has a cosine and a sine that are proportional to the integers `N ^ 2 - k ^ 2` and `2 * k * N`.
So the angle `angle x y z` minus such an angle is the `arctan` of a quotient of two numbers that are linear in `sqrt D`:
* `angle_rot`: the exact formula; `angle_mem`: bounds, all conditions are linear in the bounds `d0`, `d1` of `sqrt D`;
* `arctan_le7`, `le_arctan7`: the polynomial of degree five;
* `arctan_step`: the recursion for a table of `arctan (k / N)`. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Real Set

/-- the numbers `x - y z` and `sqrt D` are proportional to the cosine and the sine of the angle -/
theorem angle_cs {x y z : ℝ} (g : Good x y z) : ∃ R : ℝ, 0 < R ∧ x - y * z = R * cos (angle x y z) ∧ √(D x y z) = R * sin (angle x y z) := by
  have e : (1 - y ^ 2) * (1 - z ^ 2) = (x - y * z) ^ 2 + D x y z := by unfold D; ring
  have p : 0 < (1 - y ^ 2) * (1 - z ^ 2) := mul_pos g.y g.z
  set R := √((1 - y ^ 2) * (1 - z ^ 2)) with hR
  have R0 : 0 < R := sqrt_pos.mpr p
  have R2 : R ^ 2 = (x - y * z) ^ 2 + D x y z := by rw [hR, sq_sqrt p.le, e]
  have q : ((x - y * z) / R) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity), R2]; linarith [g.d]
  have q' := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp q)
  refine ⟨R, R0, ?_, ?_⟩
  · unfold angle; rw [← hR, cos_arccos q'.1 q'.2]; field_simp
  · unfold angle
    rw [← hR, sin_arccos, sqrt_eq_iff_mul_self_eq g.d.le (mul_nonneg R0.le (sqrt_nonneg _))]
    have : √(1 - ((x - y * z) / R) ^ 2) ^ 2 = 1 - ((x - y * z) / R) ^ 2 := sq_sqrt (by linarith)
    have h : R ^ 2 * ((x - y * z) / R) ^ 2 = (x - y * z) ^ 2 := by field_simp
    nlinarith

/-- **the angle minus a known angle `φ`** (`c`, `s` proportional to its cosine and sine) -/
theorem angle_rot {x y z c s φ ρ : ℝ} (g : Good x y z) (φ0 : 0 ≤ φ) (φ1 : φ ≤ π) (ρ0 : 0 < ρ) (hc : c = ρ * cos φ) (hs : s = ρ * sin φ)
    (pos : 0 < (x - y * z) * c + √(D x y z) * s) :
    angle x y z = φ + arctan ((√(D x y z) * c - (x - y * z) * s) / ((x - y * z) * c + √(D x y z) * s)) := by
  obtain ⟨R, R0, hn, hd⟩ := angle_cs g
  have A0 : 0 ≤ angle x y z := arccos_nonneg _
  have A1 : angle x y z ≤ π := arccos_le_pi _
  rw [hn, hd, hc, hs] at pos ⊢
  generalize angle x y z = A at *
  have e1 : R * cos A * (ρ * cos φ) + R * sin A * (ρ * sin φ) = R * ρ * cos (A - φ) := by rw [cos_sub]; ring
  have e2 : R * sin A * (ρ * cos φ) - R * cos A * (ρ * sin φ) = R * ρ * sin (A - φ) := by rw [sin_sub]; ring
  rw [e1] at pos
  rw [e1, e2, mul_div_mul_left _ _ (mul_pos R0 ρ0).ne', ← tan_eq_sin_div_cos]
  have p : 0 < cos (A - φ) := pos_of_mul_pos_right pos (mul_pos R0 ρ0).le
  have l1 : A - φ < π / 2 := by
    by_contra h
    have := cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp h) (by linarith [pi_pos])
    linarith
  have l2 : -(π / 2) < A - φ := by
    by_contra h
    have := cos_nonpos_of_pi_div_two_le_of_le (x := -(A - φ)) (by linarith [not_lt.mp h]) (by linarith [pi_pos])
    rw [cos_neg] at this
    linarith
  rw [arctan_tan l2 l1]; ring

/-- cosine and sine of `2 * arctan (k / N)` -/
theorem two_arctan (k N : ℝ) (hN : 0 < N) : N ^ 2 - k ^ 2 = (N ^ 2 + k ^ 2) * cos (2 * arctan (k / N)) ∧ 2 * k * N = (N ^ 2 + k ^ 2) * sin (2 * arctan (k / N)) := by
  have p : 0 < N ^ 2 + k ^ 2 := by positivity
  have c2 : cos (arctan (k / N)) ^ 2 = N ^ 2 / (N ^ 2 + k ^ 2) := by rw [cos_sq_arctan]; field_simp
  have s1 : sin (arctan (k / N)) = k / N * cos (arctan (k / N)) := by
    have := tan_arctan (k / N)
    rw [tan_eq_sin_div_cos, div_eq_iff (cos_arctan_pos _).ne'] at this
    exact this
  constructor
  · rw [cos_two_mul, c2]; field_simp; ring
  · rw [sin_two_mul, s1, show 2 * (k / N * cos (arctan (k / N))) * cos (arctan (k / N)) = 2 * (k / N) * cos (arctan (k / N)) ^ 2 by ring, c2]; field_simp

/-- **bounds of an angle**: `n = x - y z`, `c = N ^ 2 - k ^ 2`, `s = 2 k N`; `d0`, `d1` bounds of `sqrt D`; `T0`, `T1` bounds of the quotient, checked without a division at both ends -/
theorem angle_mem {x y z k N d0 d1 T0 T1 : ℝ} (g : Good x y z) (hN : 0 < N) (hk : 0 ≤ k) (h0 : d0 ≤ √(D x y z)) (h1 : √(D x y z) ≤ d1)
    (pos : 0 < (x - y * z) * (N ^ 2 - k ^ 2) + d0 * (2 * k * N))
    (l0 : T0 * ((x - y * z) * (N ^ 2 - k ^ 2) + d0 * (2 * k * N)) ≤ d0 * (N ^ 2 - k ^ 2) - (x - y * z) * (2 * k * N))
    (l1 : T0 * ((x - y * z) * (N ^ 2 - k ^ 2) + d1 * (2 * k * N)) ≤ d1 * (N ^ 2 - k ^ 2) - (x - y * z) * (2 * k * N))
    (u0 : d0 * (N ^ 2 - k ^ 2) - (x - y * z) * (2 * k * N) ≤ T1 * ((x - y * z) * (N ^ 2 - k ^ 2) + d0 * (2 * k * N)))
    (u1 : d1 * (N ^ 2 - k ^ 2) - (x - y * z) * (2 * k * N) ≤ T1 * ((x - y * z) * (N ^ 2 - k ^ 2) + d1 * (2 * k * N))) :
    2 * arctan (k / N) + arctan T0 ≤ angle x y z ∧ angle x y z ≤ 2 * arctan (k / N) + arctan T1 := by
  obtain ⟨hc, hs⟩ := two_arctan k N hN
  have ak : 0 ≤ arctan (k / N) := arctan_nonneg.mpr (by positivity)
  have ak' := arctan_lt_pi_div_two (k / N)
  have s0 : 0 ≤ 2 * k * N := by positivity
  set d := √(D x y z) with hd
  have pd : 0 < (x - y * z) * (N ^ 2 - k ^ 2) + d * (2 * k * N) := by nlinarith [mul_le_mul_of_nonneg_right h0 s0]
  have e := angle_rot g (by linarith) (by linarith) (by positivity : 0 < N ^ 2 + k ^ 2) hc hs pd
  rw [e]
  -- a linear function of `d` with the right sign at both ends
  have lin : ∀ a b : ℝ, 0 ≤ a + b * d0 → 0 ≤ a + b * d1 → 0 ≤ a + b * d := fun a b q0 q1 => by
    rcases le_total 0 b with p | p
    · nlinarith [mul_le_mul_of_nonneg_left h0 p]
    · nlinarith [mul_le_mul_of_nonpos_left h1 p]
  constructor
  · have := lin (-(x - y * z) * (2 * k * N) - T0 * ((x - y * z) * (N ^ 2 - k ^ 2))) ((N ^ 2 - k ^ 2) - T0 * (2 * k * N)) (by linarith) (by linarith)
    have : T0 ≤ (d * (N ^ 2 - k ^ 2) - (x - y * z) * (2 * k * N)) / ((x - y * z) * (N ^ 2 - k ^ 2) + d * (2 * k * N)) := by
      rw [le_div_iff₀ pd]; linarith
    linarith [arctan_strictMono.monotone this]
  · have := lin ((x - y * z) * (2 * k * N) + T1 * ((x - y * z) * (N ^ 2 - k ^ 2))) (T1 * (2 * k * N) - (N ^ 2 - k ^ 2)) (by linarith) (by linarith)
    have : (d * (N ^ 2 - k ^ 2) - (x - y * z) * (2 * k * N)) / ((x - y * z) * (N ^ 2 - k ^ 2) + d * (2 * k * N)) ≤ T1 := by
      rw [div_le_iff₀ pd]; linarith
    linarith [arctan_strictMono.monotone this]

/-! ## `arctan` near zero -/

/-- the polynomial of degree five -/
def at5 (t : ℝ) : ℝ := t - t ^ 3 / 3 + t ^ 5 / 5

theorem at5_deriv (t : ℝ) : HasDerivAt at5 (1 - t ^ 2 + t ^ 4) t := by
  unfold at5
  exact (((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 3)).fun_add ((hasDerivAt_pow 5 t).div_const 5)).congr_deriv (by push_cast; ring)

theorem arctan_le5 {t : ℝ} (h : 0 ≤ t) : arctan t ≤ at5 t := by
  have m : MonotoneOn (fun t => at5 t - arctan t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => ((at5_deriv t).fun_sub (hasDerivAt_arctan t)).continuousAt.continuousWithinAt)
      (fun t _ => ((at5_deriv t).fun_sub (hasDerivAt_arctan t)).differentiableAt.differentiableWithinAt) fun t _ => ?_
    rw [((at5_deriv t).fun_sub (hasDerivAt_arctan t)).deriv]
    have p : 0 < 1 + t ^ 2 := by positivity
    have : 1 - t ^ 2 + t ^ 4 - 1 / (1 + t ^ 2) = t ^ 6 / (1 + t ^ 2) := by field_simp; ring
    rw [this]; positivity
  have := m self_mem_Ici (mem_Ici.mpr h) h
  simp [at5] at this
  unfold at5; linarith

theorem le_arctan5 {t : ℝ} (h : 0 ≤ t) : at5 t - t ^ 7 / 7 ≤ arctan t := by
  have d (t : ℝ) : HasDerivAt (fun t => arctan t - (at5 t - t ^ 7 / 7)) (1 / (1 + t ^ 2) - ((1 - t ^ 2 + t ^ 4) - t ^ 6)) t :=
    ((hasDerivAt_arctan t).fun_sub ((at5_deriv t).fun_sub ((hasDerivAt_pow 7 t).div_const 7))).congr_deriv (by push_cast; ring)
  have m : MonotoneOn (fun t => arctan t - (at5 t - t ^ 7 / 7)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t _ => ?_
    rw [(d t).deriv]
    have p : 0 < 1 + t ^ 2 := by positivity
    have : 1 / (1 + t ^ 2) - ((1 - t ^ 2 + t ^ 4) - t ^ 6) = t ^ 8 / (1 + t ^ 2) := by field_simp; ring
    rw [this]; positivity
  have := m self_mem_Ici (mem_Ici.mpr h) h
  simp [at5] at this
  unfold at5; linarith

/-- **both signs**: the error of the polynomial is at most `|t| ^ 7 / 7` -/
theorem arctan_at5 {t r : ℝ} (h : |t| ≤ r) : |arctan t - at5 t| ≤ r ^ 7 / 7 := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ r → |arctan t - at5 t| ≤ r ^ 7 / 7 := fun t h0 h1 => by
    have a := arctan_le5 h0
    have b := le_arctan5 h0
    have : t ^ 7 ≤ r ^ 7 := pow_le_pow_left₀ h0 h1 7
    have : 0 ≤ t ^ 7 := by positivity
    rw [abs_le]; constructor <;> linarith
  rcases le_total 0 t with p | p
  · exact key t p (by rwa [abs_of_nonneg p] at h)
  · have := key (-t) (by linarith) (by rwa [abs_of_nonpos p] at h)
    rw [arctan_neg, show at5 (-t) = -at5 t by unfold at5; ring, show -arctan t - -at5 t = -(arctan t - at5 t) by ring, abs_neg] at this
    exact this

/-- the recursion for the table of `arctan (k / N)` -/
theorem arctan_step (k N : ℝ) (hk : 0 ≤ k) (hN : 0 < N) : arctan ((k + 1) / N) = arctan (k / N) + arctan (N / (N ^ 2 + k * (k + 1))) := by
  have q : 0 < N ^ 2 + k * (k + 1) := by positivity
  have p : 0 < N ^ 2 + k ^ 2 := by positivity
  have l : k / N * (N / (N ^ 2 + k * (k + 1))) < 1 := by
    rw [div_mul_div_comm, div_lt_one (by positivity)]; nlinarith [mul_pos hN p]
  rw [arctan_add l]
  congr 1
  have : 1 - k / N * (N / (N ^ 2 + k * (k + 1))) = (N ^ 2 + k ^ 2) / (N ^ 2 + k * (k + 1)) := by field_simp; ring
  rw [this]; field_simp; ring

end Lines.TriS
#print axioms Lines.TriS.angle_mem
#print axioms Lines.TriS.arctan_at5
#print axioms Lines.TriS.arctan_step
