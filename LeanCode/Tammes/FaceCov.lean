import Tammes.FaceGrid
import Tammes.MainGrid

/-! # Every admissible tile lies in a cell of the table

`Tab G l`: the kernel checks of a table. `Tab.cov`: a table with these checks is correct for all tiles (`Tammes.Grid.Cov`, used by the grid theorems of `MainGrid`). -/
noncomputable section
namespace Tammes.FaceK
open Tammes.Face Real

/-! ### The lists of checks -/
theorem levelsOK_sound {G : Par} (l : List ℕ) : ∀ {k : ℕ}, levelsOK G l k = true → ∀ j < l.length, levelOK G (l.getD j 0) (k + j) = true := by
  induction l with
  | nil => intro k _ j hj; simp at hj
  | cons r l ih =>
    intro k h j hj
    have h' : and2 (levelOK G r k) (force (Nat.add k 1) (levelsOK G l)) = true := h
    rw [and2_iff, force_eq] at h'
    rcases j with _ | j
    · exact h'.1
    · have := ih h'.2 j (by simpa using hj)
      rw [show Nat.add k 1 + j = k + (j + 1) by show k + 1 + j = _; ring] at this
      simpa using this

theorem strips_sound {G : Par} (l : List ℕ) : ∀ {r0 : ℕ}, strips G l r0 = true → ∀ j < l.length, strip G ((r0 :: l).getD j 0) (l.getD j 0) = true := by
  induction l with
  | nil => intro r0 _ j hj; simp at hj
  | cons r l ih =>
    intro r0 h j hj
    have h' : and2 (strip G r0 r) (strips G l r) = true := h
    rw [and2_iff] at h'
    rcases j with _ | j
    · exact h'.1
    · simpa using ih h'.2 j (by simpa using hj)

theorem levels_app {G : Par} {l1 l2 : List ℕ} : ∀ {k : ℕ}, levelsOK G l1 k = true → levelsOK G l2 (k + l1.length) = true → levelsOK G (l1 ++ l2) k = true := by
  induction l1 with
  | nil => intro k _ h; exact h
  | cons r l ih =>
    intro k h h2
    have h' : and2 (levelOK G r k) (force (Nat.add k 1) (levelsOK G l)) = true := h
    rw [and2_iff, force_eq] at h'
    have : and2 (levelOK G r k) (force (Nat.add k 1) (levelsOK G (l ++ l2))) = true := by
      rw [and2_iff, force_eq]
      exact ⟨h'.1, ih h'.2 (by rw [show Nat.add k 1 + l.length = k + (r :: l).length by show k + 1 + l.length = k + (l.length + 1); ring]; exact h2)⟩
    exact this

theorem strips_app {G : Par} {l1 l2 : List ℕ} : ∀ {r0 r1 : ℕ}, strips G (l1 ++ [r1]) r0 = true → strips G l2 r1 = true → strips G (l1 ++ (r1 :: l2)) r0 = true := by
  induction l1 with
  | nil =>
    intro r0 r1 h h2
    have h' : and2 (FaceK.strip G r0 r1) (strips G [] r1) = true := h
    have : and2 (FaceK.strip G r0 r1) (strips G l2 r1) = true := by rw [and2_iff] at h' ⊢; exact ⟨h'.1, h2⟩
    exact this
  | cons r l ih =>
    intro r0 r1 h h2
    have h' : and2 (FaceK.strip G r0 r) (strips G (l ++ [r1]) r) = true := h
    have : and2 (FaceK.strip G r0 r) (strips G (l ++ (r1 :: l2)) r) = true := by rw [and2_iff] at h' ⊢; exact ⟨h'.1, ih h'.2 h2⟩
    exact this

/-- The checks of a table -/
structure Tab (G : Par) (l : List ℕ) : Prop where
  par : POK G
  m0 : 0 < G.m
  K0 : 0 < G.K
  cn : G.cn < G.cd
  len : l.length = G.K + 1
  node : ∀ k ≤ G.K, RowOK G (l.getD k 0) k
  level : ∀ k ≤ G.K, levelOK G (l.getD k 0) k = true
  strip : ∀ k < G.K, strip G (l.getD k 0) (l.getD (k + 1) 0) = true
  last : lastOK G (l.getD G.K 0) = true

/-! ### The coordinates of a tile -/
theorem ct_strict {x y : ℝ} (h0 : 0 < x) (h : x < y) (h1 : y < π) : ct y < ct x := by
  have a := sin_pos_of_pos_of_lt_pi h0 (h.trans h1)
  have b := sin_pos_of_pos_of_lt_pi (h0.trans h) h1
  have c := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith)
  rw [sin_sub] at c
  unfold ct
  rw [div_lt_div_iff₀ b a]; linarith

theorem ct_sq {g : ℝ} (h0 : 0 < g) (h1 : g < π) : 1 + ct g ^ 2 = (sin g ^ 2)⁻¹ := by
  have a := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  unfold ct
  field_simp
  exact sin_sq_add_cos_sq g

theorem side_id {c0 S R θ g : ℝ} (hS : S = (1 - c0) / 2) (hc : c0 < 1) (R0 : 0 < R) (R1 : R < π / 2) (t0 : 0 < θ) (t1 : θ < π) (h : sin θ ^ 2 * sin R ^ 2 = S) (g0 : 0 < g) (g1 : g < π) :
    kap S (ct θ) = cos R ∧ omF S (ct g) (ct θ) = om R g ∧ xF (ct g) (ct θ) = xs c0 R g := by
  have st := sin_pos_of_pos_of_lt_pi t0 t1
  have sg := sin_pos_of_pos_of_lt_pi g0 g1
  have cR := cos_pos_of_mem_Ioo (x := R) ⟨by linarith, R1⟩
  have sR := sin_pos_of_pos_of_lt_pi R0 (by linarith)
  have k : kap S (ct θ) = cos R := by
    unfold kap Face.p2
    rw [ct_sq t0 t1, show 1 - S * (sin θ ^ 2)⁻¹ = cos R ^ 2 by rw [← h, cos_sq']; field_simp, sqrt_sq cR.le]
  refine ⟨k, ?_, ?_⟩
  · unfold omF om
    rw [k]; congr 1; unfold ct; field_simp
  · unfold xF
    rw [ct_sq t0 t1, ct_sq g0 g1]
    unfold xs prd
    have h1 : 0 < 1 - c0 := by linarith
    have e : 1 - c0 = 2 * (sin θ ^ 2 * sin R ^ 2) := by rw [h, hS]; ring
    rw [show c0 - (1 - 2 * (sin R * sin g) ^ 2) = 2 * (sin R * sin g) ^ 2 - (1 - c0) by ring, e]
    field_simp

/-- the last level is beyond the largest circumradius -/
theorem Tab.end {G : Par} {l : List ℕ} (T : Tab G l) {c0 R θ : ℝ} (hc : c0 = (G.cn : ℝ) / G.cd) (hS : Sr G = (1 - c0) / 2) (S0 : 0 < Sr G) (c0n : 0 ≤ c0) (cR : c0 < cos R)
    (θ0 : 0 < θ) (θ1 : θ ≤ π / 2) (θ2 : θ < π) (sq : sin θ ^ 2 * sin R ^ 2 = Sr G) (a : θ < thr G (G.K * ur G)) : False := by
  have d0 : (0 : ℝ) < G.cd := by exact_mod_cast T.par.hd
  have m0 : (0 : ℝ) < G.m := by exact_mod_cast T.m0
  have u0 := T.par.u0
  have b := gar_range T.par.hG (b := 0) le_rfl m0.le (s := G.K * ur G) (by positivity) le_rfl
  rw [← thr_eq] at b
  have c := ct_strict θ0 a b.2
  have L := T.last
  unfold lastOK at L
  rw [forceI_eq, and2_iff, leI_iff, leI_iff] at L
  obtain ⟨L1, L2⟩ := L
  have L1' : (0 : ℝ) ≤ (nd (l.getD G.K 0) 0 0 : ℝ) - 2 := by
    have : (0 : ℤ) ≤ nd (l.getD G.K 0) 0 0 - 2 := L1
    exact_mod_cast this
  have L2' : ((G.cd : ℝ) + 2 * G.cn) * 1152921504606846976 ≤ ((nd (l.getD G.K 0) 0 0 : ℝ) - 2) * ((nd (l.getD G.K 0) 0 0 : ℝ) - 2) * G.cd := by
    have : (((G.cd + 2 * G.cn) * 1152921504606846976 : ℕ) : ℤ) ≤ (nd (l.getD G.K 0) 0 0 - 2) * (nd (l.getD G.K 0) 0 0 - 2) * (G.cd : ℕ) := L2
    exact_mod_cast this
  have N := (abs_le.mp (T.node G.K le_rfl).Q).1
  generalize (nd (l.getD G.K 0) 0 0 : ℝ) = q at *
  generalize ct (thr G (G.K * ur G)) = X at *
  have ctθ : 0 ≤ ct θ := div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith, θ1⟩) (sin_pos_of_pos_of_lt_pi θ0 θ2).le
  have x1 : 1 + ct θ ^ 2 ≤ 2 + 2 * c0 := by
    rw [ct_sq θ0 θ2]
    have : sin R ^ 2 ≤ 1 - c0 ^ 2 := by rw [sin_sq]; nlinarith
    rw [inv_le_comm₀ (pow_pos (sin_pos_of_pos_of_lt_pi θ0 θ2) 2) (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
    have e2 : sin θ ^ 2 * (1 - c0 ^ 2) ≥ Sr G := by rw [← sq]; exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    rw [hS] at e2
    nlinarith
  have x2 : (1 + 2 * c0) * 2 ^ 60 ≤ (q - 2) * (q - 2) := by
    rw [hc]
    rw [show (1 + 2 * ((G.cn : ℝ) / G.cd)) * 2 ^ 60 = ((G.cd : ℝ) + 2 * G.cn) * 1152921504606846976 / G.cd by field_simp; norm_num, div_le_iff₀ d0]
    exact L2'
  have x3 : q - 2 ≤ X * 2 ^ 30 := by linarith
  have x4 : (q - 2) * (q - 2) ≤ (X * 2 ^ 30) * (X * 2 ^ 30) := mul_le_mul x3 x3 L1' (by linarith)
  have x5 : X * X < ct θ * ct θ := mul_self_lt_mul_self (by nlinarith) c
  nlinarith

theorem Tab.cov {G : Par} {l : List ℕ} (T : Tab G l) {c0 : ℝ} (hc : c0 = (G.cn : ℝ) / G.cd) : Grid.Cov c0 G.m l := by
  intro R g0 g1 g2 t
  have d0 : (0 : ℝ) < G.cd := by exact_mod_cast T.par.hd
  have cl : (G.cn : ℝ) < G.cd := by exact_mod_cast T.cn
  have c0n : 0 ≤ c0 := by rw [hc]; positivity
  have c1 : c0 < 1 := by rw [hc, div_lt_one d0]; exact cl
  have hS : Sr G = (1 - c0) / 2 := by unfold Sr; rw [hc, Nat.cast_sub T.cn.le]; field_simp
  have S0 : 0 < Sr G := by rw [hS]; linarith
  have m0 : (0 : ℝ) < G.m := by exact_mod_cast T.m0
  have u0 := T.par.u0
  have sR := sin_pos_of_pos_of_lt_pi t.R_pos (by linarith [t.R_lt, pi_pos])
  have cR := t.R_cos
  have r0 := sqrt_pos.mpr S0
  have low : ∀ g, 0 < g → g < π → prd R g ≤ c0 → √(Sr G) ≤ sin R * sin g := fun g a b h => by
    have sg := sin_pos_of_pos_of_lt_pi a b
    refine sqrt_le_iff.mpr ⟨(mul_pos sR sg).le, ?_⟩
    unfold prd at h; rw [hS]; linarith
  have gp : g0 < π ∧ g1 < π ∧ g2 < π := ⟨by linarith [t.p1, t.p2, t.sum], by linarith [t.p0, t.p2, t.sum], by linarith [t.p0, t.p1, t.sum]⟩
  have q1 : √(Sr G) / sin R ≤ 1 := by
    rw [div_le_one sR]
    exact (low g0 t.p0 gp.1 t.s0).trans (mul_le_of_le_one_right sR.le (sin_le_one _))
  have q0 : 0 < √(Sr G) / sin R := div_pos r0 sR
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = arcsin (√(Sr G) / sin R) := ⟨_, rfl⟩
  have sθ : sin θ = √(Sr G) / sin R := by rw [hθ]; exact sin_arcsin (by linarith) q1
  have θ0 : 0 < θ := by rw [hθ]; exact arcsin_pos.mpr q0
  have θ1 : θ ≤ π / 2 := by rw [hθ]; exact arcsin_le_pi_div_two _
  have θ2 : θ < π := by linarith [pi_pos]
  have least : ∀ g, 0 < g → g < π → prd R g ≤ c0 → θ ≤ g := fun g a b h => by
    by_contra no
    have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) θ1 (not_le.mp no)
    rw [sθ, lt_div_iff₀ sR] at this
    linarith [low g a b h]
  have l0 := least g0 t.p0 gp.1 t.s0
  have l1 := least g1 t.p1 gp.2.1 t.s1
  have l2 := least g2 t.p2 gp.2.2 t.s2
  have sq : sin θ ^ 2 * sin R ^ 2 = Sr G := by rw [sθ, div_pow, sq_sqrt S0.le]; field_simp
  have θ3 : θ ≤ π / 3 := by linarith [t.sum]
  obtain ⟨s, hs⟩ : ∃ s, s = (π / 3 - θ) / G.m := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) m0.le
  have ths : thr G s = θ := by unfold thr; rw [hs, mul_div_cancel₀ _ m0.ne']; ring
  -- the end of the table
  have sK : s ≤ G.K * ur G := by
    by_contra no
    rw [not_le] at no
    have a : thr G s < thr G (G.K * ur G) := by unfold thr; nlinarith
    rw [ths] at a
    exact T.end hc hS S0 c0n cR θ0 θ1 θ2 sq a
  -- the cell of `s`
  obtain ⟨k, hk, lam, a0, a1, e⟩ := Grid.place T.K0 (b := s / ur G) (div_nonneg s0 u0.le) (by rw [div_le_iff₀ u0]; exact sK)
  have es : s = (k + lam) * ur G := by rw [← e]; field_simp
  refine ⟨k, by rw [T.len]; omega, lam, a0, a1, ?_⟩
  have fin : ∀ g b, 0 < g → g < π → gar G b s = g → Grid.InCell c0 l G.m k lam b R g := fun g b g0 g1 eb i hi be h0 h1 e j => by
    obtain ⟨-, i1, i2⟩ := side_id hS c1 t.R_pos t.R_lt θ0 θ2 sq g0 g1
    have w := cell_bd T.par hk hi (T.node k hk.le) (T.node (k + 1) hk) (T.level k hk.le) (T.level (k + 1) hk) (T.strip k hk) h0 h1 a0 a1 j
    have v : ff G j (i + be) ((k + lam) * ur G) = Grid.F4 c0 j R g := by
      unfold ff
      rw [← es, ← e, eb, ths]
      match j with
      | 0 => exact i1
      | 1 => exact i2
      | 2 => simp only [fn, Grid.F4]; rw [i1, i2]
      | 3 => simp only [fn, Grid.F4]; rw [i1, i2]; ring
    rw [v, mul_comm] at w
    exact ⟨w.2, w.1⟩
  rcases eq_or_lt_of_le s0 with z | z
  · have θe : θ = π / 3 := by rw [← z] at ths; unfold thr at ths; linarith
    have ga : ∀ b, gar G b s = π / 3 := fun b => by rw [← z]; unfold gar; ring
    have := t.sum
    refine ⟨G.m, 0, 0, m0.le, le_rfl, le_rfl, by ring, fin _ _ t.p0 gp.1 ?_, fin _ _ t.p1 gp.2.1 ?_, fin _ _ t.p2 gp.2.2 ?_⟩ <;> rw [ga] <;> linarith
  · have ms : G.m * s = π / 3 - θ := by rw [hs, mul_div_cancel₀ _ m0.ne']
    have ga : ∀ g, gar G ((g - θ) / (3 * s)) s = g := fun g => by
      unfold gar
      rw [show π / 3 + (3 * ((g - θ) / (3 * s)) - G.m) * s = π / 3 + (g - θ) - G.m * s by field_simp; ring, ms]; ring
    refine ⟨(g0 - θ) / (3 * s), (g1 - θ) / (3 * s), (g2 - θ) / (3 * s), div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith), ?_,
      fin _ _ t.p0 gp.1 (ga _), fin _ _ t.p1 gp.2.1 (ga _), fin _ _ t.p2 gp.2.2 (ga _)⟩
    rw [← add_div, ← add_div, div_eq_iff (by positivity)]
    linarith [t.sum]

/-! ### The first point of the unit circle -/
theorem zok_eu {u ec es : ℝ} {c s : ℤ} {e : ℕ} (u0 : 0 ≤ u) (u1 : u ≤ 1) (hc : |(c : ℝ) - 2 ^ 60 * (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)| ≤ ec)
    (hs : |(s : ℝ) - 2 ^ 60 * (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)| ≤ es) (h : ec + es + 2 ^ 60 * u ^ 8 ≤ (e : ℝ)) : ZOK u ⟨c, s, e⟩ := by
  have n : ‖(u : ℂ) * Complex.I‖ = u := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs, abs_of_nonneg u0]
  have B := Complex.exp_bound (x := (u : ℂ) * Complex.I) (by rw [n]; exact u1) (n := 8) (by norm_num)
  rw [n] at B
  have P : ∑ m ∈ Finset.range 8, ((u : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      ((1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 : ℝ) : ℂ) + ((u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 : ℝ) : ℂ) * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow]
    have i2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have i3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
    have i4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
    have i5 : Complex.I ^ 5 = Complex.I := by rw [show Complex.I ^ 5 = Complex.I ^ 4 * Complex.I by ring, i4, one_mul]
    have i6 : Complex.I ^ 6 = -1 := by rw [show Complex.I ^ 6 = Complex.I ^ 4 * Complex.I ^ 2 by ring, i4, i2, one_mul]
    have i7 : Complex.I ^ 7 = -Complex.I := by rw [show Complex.I ^ 7 = Complex.I ^ 4 * Complex.I ^ 3 by ring, i4, i3, one_mul]
    rw [i2, i3, i4, i5, i6, i7]
    norm_num [Nat.factorial]
    ring
  rw [P] at B
  have B' : u ^ 8 * (((Nat.succ 8 : ℕ) : ℝ) * (((Nat.factorial 8 : ℕ) : ℝ) * ((8 : ℕ) : ℝ))⁻¹) ≤ u ^ 8 := by
    refine mul_le_of_le_one_right (by positivity) ?_
    norm_num [Nat.factorial]
  unfold ZOK Zc
  generalize (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 : ℝ) = X at *
  generalize (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 : ℝ) = Y at *
  have e1 : (((c : ℤ) : ℝ) : ℂ) + (((s : ℤ) : ℝ) : ℂ) * Complex.I - 2 ^ 60 * Complex.exp (u * Complex.I)
      = ((((c : ℝ) - 2 ^ 60 * X : ℝ) : ℂ) + (((s : ℝ) - 2 ^ 60 * Y : ℝ) : ℂ) * Complex.I) - 2 ^ 60 * (Complex.exp (u * Complex.I) - ((X : ℂ) + (Y : ℂ) * Complex.I)) := by
    push_cast; ring
  show ‖(((c : ℤ) : ℝ) : ℂ) + (((s : ℤ) : ℝ) : ℂ) * Complex.I - 2 ^ 60 * Complex.exp (u * Complex.I)‖ ≤ (e : ℝ)
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  have a := norm_parts ((c : ℝ) - 2 ^ 60 * X) ((s : ℝ) - 2 ^ 60 * Y)
  have b : ‖(2 : ℂ) ^ 60 * (Complex.exp (u * Complex.I) - ((X : ℂ) + (Y : ℂ) * Complex.I))‖ ≤ 2 ^ 60 * u ^ 8 := by
    rw [norm_mul, norm_pow, Complex.norm_two]
    exact mul_le_mul_of_nonneg_left (B.trans B') (by positivity)
  linarith

/-- **A table from its kernel checks.** The checks of the levels and of the strips may be put together from parts (`levels_app`, `strips_app`). -/
theorem Tab.of {G : Par} {eu : Z} {r0 : ℕ} {l : List ℕ} (par : POK G) (m0 : 0 < G.m) (K0 : 0 < G.K) (cn : G.cn < G.cd) (hu : ZOK (ur G) eu) (len : l.length = G.K)
    (hn : nodesOK G eu (r0 :: l) = true) (hl : levelsOK G (r0 :: l) 0 = true) (hs : strips G l r0 = true) (last : lastOK G ((r0 :: l).getD G.K 0) = true) : Tab G (r0 :: l) :=
  have len' : (r0 :: l).length = G.K + 1 := by rw [List.length_cons, len]
  ⟨par, m0, K0, cn, len', nodesOK_sound par.hd par.hG hu len' hn, fun k hk => by have := levelsOK_sound _ hl k (by omega); rwa [zero_add] at this,
    fun k hk => by have := strips_sound _ hs k (by omega); simpa using this, last⟩
end Tammes.FaceK
