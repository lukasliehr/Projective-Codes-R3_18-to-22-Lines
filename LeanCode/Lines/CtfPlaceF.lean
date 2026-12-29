import Tammes.MainGrid
import Tammes.CertSign

/-! # The place of a tile is the same on all nested tables

`Tammes/MainGrid.lean` finds a cell for every tile, table by table. If tables are used one after the other, coarse and fine, the cells must belong together: `place_of` gives one level `y` (between
0 and 1) and three parts `b0 + b1 + b2 = 1` for a tile, and on EVERY table with `K m u = U` the tile lies at the level `K y` and the places `m b0, m b1, m b2`. `cell_ok`: if no node of a product of
intervals fails, the bound holds for all tiles with a place there. -/

noncomputable section
namespace Tammes.Grid
open FaceK (nd)
open Real

/-- place of the tile with the angles `g0 g1 g2`; `U`: the common value of `K m u` -/
def PlaceOf (c0 U R g0 g1 g2 y b0 b1 b2 : ℝ) : Prop :=
  (0 ≤ y ∧ y ≤ 1) ∧ (0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2 ∧ b0 + b1 + b2 = 1) ∧
  ∀ (K m : ℕ) (u : ℝ) (l : List ℕ), 0 < K → 0 < m → K * m * u = U → Cells c0 K m u l → ∀ k < K, ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → K * y = k + lam →
    InCell c0 l m k lam (m * b0) R g0 ∧ InCell c0 l m k lam (m * b1) R g1 ∧ InCell c0 l m k lam (m * b2) R g2

/-- **Every tile has a place.** The proof is that of `Cells.cov`. -/
theorem place_of {c0 U : ℝ} (h0 : 0 ≤ c0) (h1 : c0 < 1) (U0 : 0 < U) (last : 0 ≤ cos (π / 3 - U) / sin (π / 3 - U) ∧
      1 + 2 * c0 ≤ (cos (π / 3 - U) / sin (π / 3 - U)) ^ 2) {R g0 g1 g2 : ℝ} (t : Tile c0 c0 R g0 g1 g2) : ∃ y b0 b1 b2, PlaceOf c0 U R g0 g1 g2 y b0 b1 b2 := by
  have R1 := t.R_lt
  have sR : 0 < sin R := sin_pos_of_pos_of_lt_pi t.R_pos (by linarith [pi_pos])
  have S0 : 0 < (1 - c0) / 2 := by linarith
  set r := √((1 - c0) / 2) with hr
  have r0 : 0 < r := sqrt_pos.mpr S0
  have r2 : r ^ 2 = (1 - c0) / 2 := sq_sqrt S0.le
  have ge {g : ℝ} (a : 0 < g) (b : g < π) (p : prd R g ≤ c0) : r / sin R ≤ sin g := by
    have sg := sin_pos_of_pos_of_lt_pi a b
    rw [div_le_iff₀ sR]
    unfold prd at p
    have : r ^ 2 ≤ (sin g * sin R) ^ 2 := by rw [r2]; nlinarith
    exact le_of_sq_le_sq this (by positivity)
  have p3 := pi_gt_three
  have a0 := t.p0; have a1 := t.p1; have a2 := t.p2; have as := t.sum
  have b0 : g0 < π := by linarith
  have b1 : g1 < π := by linarith
  have b2 : g2 < π := by linarith
  have v0 := ge a0 b0 t.s0
  have v1 := ge a1 b1 t.s1
  have v2 := ge a2 b2 t.s2
  set θ := arcsin (r / sin R) with hθ
  have w0 : 0 < r / sin R := by positivity
  have st : sin θ = r / sin R := sin_arcsin (by linarith) (v0.trans (sin_le_one _))
  have θ0 : 0 < θ := arcsin_pos.mpr w0
  have θ1 : θ ≤ π / 2 := arcsin_le_pi_div_two _
  have gt {g : ℝ} (a : 0 < g) (v : r / sin R ≤ sin g) : θ ≤ g := by
    by_contra h
    have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith : -(π / 2) ≤ g) θ1 (not_le.mp h)
    rw [st] at this; linarith
  have y0 := gt a0 v0
  have y1 := gt a1 v1
  have y2 := gt a2 v2
  have e : (sin R * sin θ) ^ 2 = (1 - c0) / 2 := by rw [st, mul_div_cancel₀ _ sR.ne', r2]
  have sθ : 0 < sin θ := by rw [st]; exact w0
  -- the level
  set s := π / 3 - θ with hs
  have s0 : 0 ≤ s := by linarith
  have thr : π / 3 - s = θ := by ring
  have s1 : s ≤ U := by
    by_contra h
    have h := not_le.mp h
    have j3 := cot_lt θ0 (by linarith : θ < π / 3 - U) (by linarith)
    have j4 : (cos θ / sin θ) ^ 2 < 1 + 2 * c0 := by
      have cR := t.R_cos
      have q : 1 + (cos θ / sin θ) ^ 2 = 1 / sin θ ^ 2 := by have := sθ.ne'; field_simp; linarith [sin_sq_add_cos_sq θ]
      have q2 : 1 / sin θ ^ 2 = sin R ^ 2 * 2 / (1 - c0) := by rw [div_eq_div_iff (by positivity) (by linarith)]; linarith [e]
      have q3 : sin R ^ 2 * 2 / (1 - c0) < 2 * (1 + c0) := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith [sin_sq_add_cos_sq R]
      linarith
    have := pow_lt_pow_left₀ j3 last.1 (two_ne_zero)
    linarith [last.2]
  -- one side
  have one {K m : ℕ} {u : ℝ} {l : List ℕ} (hK : 0 < K) (hm : 0 < m) (hU : K * m * u = U) (C : Cells c0 K m u l) {k : ℕ} (hk : k < K) {lam : ℝ} (l0 : 0 ≤ lam) (l1 : lam ≤ 1)
      (hy : K * (s / U) = k + lam) (b g : ℝ) (a : 0 < g) (c : g < π) (h : g = θ + 3 * b * s) : InCell c0 l m k lam (m * b) R g := by
    intro i hi be be0 be1 hb j
    have m' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have K' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    have sk : m * ((k + lam) * u) = s := by
      rw [← hy, ← hU]
      have u' : u ≠ 0 := by rintro rfl; rw [mul_zero] at hU; linarith
      field_simp
    have := C k hk lam l0 l1 i hi be be0 be1 j
    simp only at this
    have e1 : π / 3 + (3 * ((i : ℝ) + be) - m) * ((k + lam) * u) = g := by
      rw [← hb, show π / 3 + (3 * (m * b) - m) * ((k + lam) * u) = π / 3 - m * ((k + lam) * u) + 3 * b * (m * ((k + lam) * u)) by ring, sk, thr, h]
    rw [sk, thr, e1, fn_eq h1 t.R_pos R1 a c sθ e j] at this
    exact this
  have hy : 0 ≤ s / U ∧ s / U ≤ 1 := ⟨div_nonneg s0 U0.le, (div_le_one U0).mpr s1⟩
  rcases eq_or_lt_of_le s0 with z | z
  · have q : θ = π / 3 := by linarith
    refine ⟨s / U, 1 / 3, 1 / 3, 1 / 3, hy, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, fun K m u l hK hm hU C k hk lam l0 l1 e => ?_⟩
    refine ⟨one hK hm hU C hk l0 l1 e _ _ a0 b0 ?_, one hK hm hU C hk l0 l1 e _ _ a1 b1 ?_, one hK hm hU C hk l0 l1 e _ _ a2 b2 ?_⟩ <;> rw [← z, mul_zero, add_zero] <;> linarith
  · have f (g : ℝ) : g = θ + 3 * ((g - θ) / (3 * s)) * s := by field_simp; ring
    refine ⟨s / U, (g0 - θ) / (3 * s), (g1 - θ) / (3 * s), (g2 - θ) / (3 * s), hy, ⟨div_nonneg (by linarith) (by positivity), div_nonneg (by linarith) (by positivity),
      div_nonneg (by linarith) (by positivity), ?_⟩, fun K m u l hK hm hU C k hk lam l0 l1 e =>
        ⟨one hK hm hU C hk l0 l1 e _ _ a0 b0 (f _), one hK hm hU C hk l0 l1 e _ _ a1 b1 (f _), one hK hm hU C hk l0 l1 e _ _ a2 b2 (f _)⟩⟩
    rw [← add_div, ← add_div, div_eq_iff (by positivity)]; linarith

/-- the cell of a number between two integers -/
theorem place' {a c : ℕ} (h : a < c) {b : ℝ} (b0 : (a : ℝ) ≤ b) (b1 : b ≤ c) : ∃ i, a ≤ i ∧ i < c ∧ ∃ be : ℝ, 0 ≤ be ∧ be ≤ 1 ∧ b = i + be := by
  obtain ⟨i, hi, be, e0, e1, e⟩ := place (m := c - a) (by omega) (b := b - a) (by linarith) (by rw [Nat.cast_sub h.le]; linarith)
  exact ⟨a + i, by omega, by omega, be, e0, e1, by push_cast; linarith⟩

/-- **No node fails in a product of intervals of the table: the bound holds for all tiles with a place there.** -/
theorem cell_ok {c0 U u : ℝ} {K m : ℕ} {l : List ℕ} (C : Cells c0 K m u l) (hU : K * m * u = U) (hl : l.length = K + 1) {k0 k1 i0 i1 j0 j1 : ℕ} (hk : k0 < k1) (hk1 : k1 ≤ K)
    (hi : i0 < i1) (hi1 : i1 ≤ m) (hj : j0 < j1) (hj1 : j1 ≤ m) {f0 f1 f2 : ℤ × ℤ × ℤ × ℤ} {M : ℤ} {lo0 hi0 lo1 hi1' lo2 hi2 : ℤ}
    (H : ∀ k, k0 ≤ k → k ≤ k1 → ∀ a, i0 ≤ a → a ≤ i1 → ∀ b, j0 ≤ b → b ≤ j1 → ∀ c, a + b + c = m → Keep l m k a lo0 hi0 → Keep l m k b lo1 hi1' → Keep l m k c lo2 hi2 →
      ndv4 (l.getD k 0) a f0 + ndv4 (l.getD k 0) b f1 + ndv4 (l.getD k 0) c f2 ≤ M)
    {R g0 g1 g2 y b0 b1 b2 : ℝ} (P : PlaceOf c0 U R g0 g1 g2 y b0 b1 b2) (y0 : (k0 : ℝ) ≤ K * y) (y1 : K * y ≤ k1) (z0 : (i0 : ℝ) ≤ m * b0) (z1 : m * b0 ≤ i1)
    (w0 : (j0 : ℝ) ≤ m * b1) (w1 : m * b1 ≤ j1)
    (x0 : (lo0 : ℝ) ≤ 2 ^ 16 * xs c0 R g0 ∧ 2 ^ 16 * xs c0 R g0 ≤ hi0)
    (x1 : (lo1 : ℝ) ≤ 2 ^ 16 * xs c0 R g1 ∧ 2 ^ 16 * xs c0 R g1 ≤ hi1') (x2 : (lo2 : ℝ) ≤ 2 ^ 16 * xs c0 R g2 ∧ 2 ^ 16 * xs c0 R g2 ≤ hi2) :
    side c0 f0.1 f0.2.1 f0.2.2.1 f0.2.2.2 R g0 + side c0 f1.1 f1.2.1 f1.2.2.1 f1.2.2.2 R g1 + side c0 f2.1 f2.2.1 f2.2.2.1 f2.2.2.2 R g2 ≤ M / 2 ^ 16 := by
  obtain ⟨-, ⟨h0, h1, h2, sum⟩, Q⟩ := P
  have hm : 0 < m := by omega
  have m' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨k, ka, kb, lam, l0, l1, ek⟩ := place' hk y0 y1
  obtain ⟨c1, c2, c3⟩ := Q K m u l (by omega) hm hU C k (by omega) lam l0 l1 ek
  have sum : m * b0 + m * b1 + m * b2 = m := by rw [← mul_add, ← mul_add, sum, mul_one]
  have n0 : 0 ≤ m * b0 := by positivity
  have n1 : 0 ≤ m * b1 := by positivity
  have n2 : 0 ≤ m * b2 := by positivity
  obtain ⟨a0, p0, p0', e0, r0, s0, t0⟩ := place' hi z0 z1
  obtain ⟨a1, p1, p1', e1, r1, s1, t1⟩ := place' hj w0 w1
  obtain ⟨a2, p2, e2, r2, s2, t2⟩ := place hm n2 (by linarith)
  have v0 := side_le4 (f := f0) c1 (by omega) r0 s0 t0
  have v1 := side_le4 (f := f1) c2 (by omega) r1 s1 t1
  have v2 := side_le4 (f := f2) c3 p2 r2 s2 t2
  have hk' : k + 1 < l.length := by omega
  have lev : ∀ k1, (k1 = k ∨ k1 = k + 1) → _ := fun k1 hk1 =>
    level_le (m := m) (M := (M : ℝ)) (fun i => ((ndv4 (l.getD k1 0) i f0 : ℤ) : ℝ)) (fun i => ((ndv4 (l.getD k1 0) i f1 : ℤ) : ℝ))
      (fun i => ((ndv4 (l.getD k1 0) i f2 : ℤ) : ℝ)) r0 s0 r1 s1 r2 s2 (by rw [← t0, ← t1, ← t2]; exact sum)
      (fun q0 q1 q2 a b c d => by
        have := H k1 (by omega) (by omega) q0 (by omega) (by omega) q1 (by omega) (by omega) q2 d (keep_of c1 hk' l0 l1 (by omega) r0 s0 t0 x0.1 x0.2 hk1 a)
          (keep_of c2 hk' l0 l1 (by omega) r1 s1 t1 x1.1 x1.2 hk1 b) (keep_of c3 hk' l0 l1 p2 r2 s2 t2 x2.1 x2.2 hk1 c)
        exact_mod_cast this)
  have u := mul_le_mul_of_nonneg_left (lev k (.inl rfl)) (sub_nonneg.mpr l1)
  have v := mul_le_mul_of_nonneg_left (lev (k + 1) (.inr rfl)) l0
  unfold bil at v0 v1 v2
  rw [le_div_iff₀ (by norm_num)]
  linarith
end Tammes.Grid
#print axioms Tammes.Grid.place_of
#print axioms Tammes.Grid.cell_ok
