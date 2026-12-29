import Tammes.MainHull
import Tammes.FaceTabK
import Tammes.FaceFun

/-! # From the tables to the bounds for tiles

A table has the levels `0, ..., K` and on each level the nodes `(i0, i1, i2)`, `i0 + i1 + i2 = m`. `Cov`: every tile lies in a cell, and there the functions of a side
are between the bilinear interpolations of the lower and the upper table. Then a linear bound at the nodes is a bound for all tiles, without loss:
the three fractional parts have the sum 0, 1, 2 or 3 and are a mixture of 0-1 vectors with the same sum. -/

namespace Tammes.Grid
open FaceK (nd)

/-- the entry `c` of the node `i` on the level `k` -/
noncomputable def tb (l : List ℕ) (c k i : ℕ) : ℝ := (nd (l.getD k 0) i c : ℤ)

/-- bilinear interpolation in a cell -/
def bil (v : ℕ → ℕ → ℝ) (k : ℕ) (lam : ℝ) (i : ℕ) (be : ℝ) : ℝ :=
  (1 - lam) * ((1 - be) * v k i + be * v k (i + 1)) + lam * ((1 - be) * v (k + 1) i + be * v (k + 1) (i + 1))

/-- the four functions of a side -/
noncomputable def F4 (c0 : ℝ) (j : Fin 4) (R g : ℝ) : ℝ := match j with
  | 0 => om R g | 1 => xs c0 R g | 2 => xs c0 R g * om R g | 3 => xs c0 R g ^ 2 * om R g

/-- the side with the angle `g` is at the place `b` of the level between `k` and `k + 1` -/
def InCell (c0 : ℝ) (l : List ℕ) (m k : ℕ) (lam b R g : ℝ) : Prop := ∀ i < m, ∀ be : ℝ, 0 ≤ be → be ≤ 1 → b = i + be → ∀ j : Fin 4,
  bil (tb l (6 + 2 * j)) k lam i be ≤ 2 ^ 16 * F4 c0 j R g ∧ 2 ^ 16 * F4 c0 j R g ≤ bil (tb l (5 + 2 * j)) k lam i be

/-- the tables are correct for all tiles -/
def Cov (c0 : ℝ) (m : ℕ) (l : List ℕ) : Prop := ∀ R g0 g1 g2, Tile c0 c0 R g0 g1 g2 → ∃ k, k + 1 < l.length ∧ ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ ∃ b0 b1 b2 : ℝ,
  0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2 ∧ b0 + b1 + b2 = m ∧ InCell c0 l m k lam b0 R g0 ∧ InCell c0 l m k lam b1 R g1 ∧ InCell c0 l m k lam b2 R g2

/-- the value of a side at a node -/
def ndv (r i : ℕ) (f : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  (if 0 ≤ f.1 then f.1 * nd r i 5 else f.1 * nd r i 6) + f.2.1 * nd r i 9 + f.2.2.1 * nd r i 11 + (if 0 ≤ f.2.2.2 then f.2.2.2 * nd r i 7 else f.2.2.2 * nd r i 8)

theorem bil_lin (v0 v1 v2 v3 : ℕ → ℕ → ℝ) (a0 a1 a2 a3 : ℝ) (k : ℕ) (lam : ℝ) (i : ℕ) (be : ℝ) :
    bil (fun k i => a0 * v0 k i + a1 * v1 k i + a2 * v2 k i + a3 * v3 k i) k lam i be
      = a0 * bil v0 k lam i be + a1 * bil v1 k lam i be + a2 * bil v2 k lam i be + a3 * bil v3 k lam i be := by unfold bil; ring

/-- one side in a cell -/
theorem side_le {c0 : ℝ} {l : List ℕ} {m k : ℕ} {lam b R g : ℝ} (h : InCell c0 l m k lam b R g) {f : ℤ × ℤ × ℤ × ℤ} (hn : 0 ≤ f.2.1) (hq : 0 ≤ f.2.2.1)
    {i : ℕ} (hi : i < m) {be : ℝ} (h0 : 0 ≤ be) (h1 : be ≤ 1) (e : b = i + be) :
    2 ^ 16 * side c0 f.1 f.2.1 f.2.2.1 f.2.2.2 R g ≤ bil (fun k i => (ndv (l.getD k 0) i f : ℤ)) k lam i be := by
  have w := h i hi be h0 h1 e
  have w0 := w 0; have w1 := w 1; have w2 := w 2; have w3 := w 3
  simp only [F4] at w0 w1 w2 w3
  have n' : (0 : ℝ) ≤ f.2.1 := by exact_mod_cast hn
  have q' : (0 : ℝ) ≤ f.2.2.1 := by exact_mod_cast hq
  have t2 := mul_le_mul_of_nonneg_left w2.2 n'
  have t3 := mul_le_mul_of_nonneg_left w3.2 q'
  -- a term whose sign decides the table
  have sg (a : ℤ) (t U L : ℝ) (lo : L ≤ t) (up : t ≤ U) : (a : ℝ) * t ≤ if 0 ≤ a then (a : ℝ) * U else (a : ℝ) * L := by
    split_ifs with s
    · exact mul_le_mul_of_nonneg_left up (by exact_mod_cast s)
    · exact mul_le_mul_of_nonpos_left lo (by exact_mod_cast (not_le.mp s).le)
  have t0 := sg f.1 _ _ _ w0.1 w0.2
  have t1 := sg f.2.2.2 _ _ _ w1.1 w1.2
  have e : (fun k i => ((ndv (l.getD k 0) i f : ℤ) : ℝ)) = fun k i => (f.1 : ℝ) * tb l (if 0 ≤ f.1 then 5 else 6) k i + (f.2.1 : ℝ) * tb l 9 k i
      + (f.2.2.1 : ℝ) * tb l 11 k i + (f.2.2.2 : ℝ) * tb l (if 0 ≤ f.2.2.2 then 7 else 8) k i := by
    funext k i; unfold ndv tb; split_ifs <;> push_cast <;> ring
  rw [e, bil_lin]
  have s : 2 ^ 16 * side c0 f.1 f.2.1 f.2.2.1 f.2.2.2 R g = f.1 * (2 ^ 16 * om R g) + f.2.1 * (2 ^ 16 * (xs c0 R g * om R g))
      + f.2.2.1 * (2 ^ 16 * (xs c0 R g ^ 2 * om R g)) + f.2.2.2 * (2 ^ 16 * xs c0 R g) := by unfold side; ring
  rw [s]
  refine add_le_add (add_le_add (add_le_add ?_ t2) t3) ?_
  · refine t0.trans (le_of_eq ?_); split_ifs <;> rfl
  · refine t1.trans (le_of_eq ?_); split_ifs <;> rfl

/-- a linear function on one level: the nodes suffice -/
theorem level_le {m : ℕ} (u0 u1 u2 : ℕ → ℝ) {M : ℝ} {i0 i1 i2 : ℕ} {x y z : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (sum : (i0 + x) + (i1 + y) + (i2 + z) = m)
    (h : ∀ j0 j1 j2, (j0 = i0 ∨ j0 = i0 + 1) → (j1 = i1 ∨ j1 = i1 + 1) → (j2 = i2 ∨ j2 = i2 + 1) → j0 + j1 + j2 = m → u0 j0 + u1 j1 + u2 j2 ≤ M) :
    ((1 - x) * u0 i0 + x * u0 (i0 + 1)) + ((1 - y) * u1 i1 + y * u1 (i1 + 1)) + ((1 - z) * u2 i2 + z * u2 (i2 + 1)) ≤ M := by
  have le : i0 + i1 + i2 ≤ m := by
    have : ((i0 + i1 + i2 : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le le
  have s : x + y + z = r := by
    have : (m : ℝ) = i0 + i1 + i2 + r := by exact_mod_cast hr
    linarith
  have r3 : r ≤ 3 := by
    have : (r : ℝ) ≤ 3 := by linarith
    exact_mod_cast this
  interval_cases r
  · have a := h i0 i1 i2 (.inl rfl) (.inl rfl) (.inl rfl) (by omega)
    push_cast at s
    have : x = 0 := by linarith
    have : y = 0 := by linarith
    have : z = 0 := by linarith
    subst_vars; linarith
  · have a := h (i0 + 1) i1 i2 (.inr rfl) (.inl rfl) (.inl rfl) (by omega)
    have b := h i0 (i1 + 1) i2 (.inl rfl) (.inr rfl) (.inl rfl) (by omega)
    have c := h i0 i1 (i2 + 1) (.inl rfl) (.inl rfl) (.inr rfl) (by omega)
    push_cast at s
    have z' : z = 1 - x - y := by linarith
    have := add_le_add (add_le_add (mul_le_mul_of_nonneg_left a x0) (mul_le_mul_of_nonneg_left b y0)) (mul_le_mul_of_nonneg_left c z0)
    subst z'; linarith
  · have a := h i0 (i1 + 1) (i2 + 1) (.inl rfl) (.inr rfl) (.inr rfl) (by omega)
    have b := h (i0 + 1) i1 (i2 + 1) (.inr rfl) (.inl rfl) (.inr rfl) (by omega)
    have c := h (i0 + 1) (i1 + 1) i2 (.inr rfl) (.inr rfl) (.inl rfl) (by omega)
    push_cast at s
    have z' : z = 2 - x - y := by linarith
    have := add_le_add (add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr x1)) (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr y1)))
      (mul_le_mul_of_nonneg_left c (sub_nonneg.mpr z1))
    subst z'; linarith
  · have a := h (i0 + 1) (i1 + 1) (i2 + 1) (.inr rfl) (.inr rfl) (.inr rfl) (by omega)
    push_cast at s
    have : x = 1 := by linarith
    have : y = 1 := by linarith
    have : z = 1 := by linarith
    subst_vars; linarith

/-- the cell of a place -/
theorem place {m : ℕ} (hm : 0 < m) {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ m) : ∃ i < m, ∃ be : ℝ, 0 ≤ be ∧ be ≤ 1 ∧ b = i + be := by
  by_cases h : ⌊b⌋₊ < m
  · exact ⟨_, h, b - ⌊b⌋₊, sub_nonneg.mpr (Nat.floor_le b0), by linarith [Nat.lt_floor_add_one b], by ring⟩
  · have : (m : ℝ) ≤ b := (Nat.le_floor_iff b0).mp (not_lt.mp h)
    refine ⟨m - 1, by omega, 1, zero_le_one, le_rfl, ?_⟩
    rw [Nat.cast_pred hm]; linarith

/-- if an interpolated value is at least `t`, then so is a corner of the cell -/
theorem corner_ge {v : ℕ → ℕ → ℝ} {k : ℕ} {lam : ℝ} {i : ℕ} {be t : ℝ} (l0 : 0 ≤ lam) (l1 : lam ≤ 1) (b0 : 0 ≤ be) (b1 : be ≤ 1) (h : t ≤ bil v k lam i be) :
    ∃ k' i', (k' = k ∨ k' = k + 1) ∧ (i' = i ∨ i' = i + 1) ∧ t ≤ v k' i' := by
  by_contra no
  push Not at no
  have a := no k i (.inl rfl) (.inl rfl)
  have b := no k (i + 1) (.inl rfl) (.inr rfl)
  have c := no (k + 1) i (.inr rfl) (.inl rfl)
  have d := no (k + 1) (i + 1) (.inr rfl) (.inr rfl)
  have mix {p q s w : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (hp : p < w) (hq : q < w) : (1 - s) * p + s * q < w := by
    rcases eq_or_lt_of_le s0 with e | e
    · subst e; linarith
    · have := mul_lt_mul_of_pos_left hq e
      have := mul_le_mul_of_nonneg_left hp.le (sub_nonneg.mpr s1)
      linarith
  exact absurd (mix l0 l1 (mix b0 b1 a b) (mix b0 b1 c d)) (not_lt.mpr h)

theorem corner_le {v : ℕ → ℕ → ℝ} {k : ℕ} {lam : ℝ} {i : ℕ} {be t : ℝ} (l0 : 0 ≤ lam) (l1 : lam ≤ 1) (b0 : 0 ≤ be) (b1 : be ≤ 1) (h : bil v k lam i be ≤ t) :
    ∃ k' i', (k' = k ∨ k' = k + 1) ∧ (i' = i ∨ i' = i + 1) ∧ v k' i' ≤ t := by
  have e : bil (fun k i => -v k i) k lam i be = -bil v k lam i be := by unfold bil; ring
  obtain ⟨k', i', a, b, c⟩ := corner_ge (v := fun k i => -v k i) (t := -t) l0 l1 b0 b1 (by rw [e]; linarith)
  exact ⟨k', i', a, b, by linarith⟩

/-- The node `(k, i)` cannot be left out if the coordinate `2¹⁶ x` of the side is in `[lo, hi]`: a neighbour reaches the interval. -/
def Keep (l : List ℕ) (m k i : ℕ) (lo hi : ℤ) : Prop :=
  (∃ k' i', k' ≤ k + 1 ∧ k ≤ k' + 1 ∧ i' ≤ i + 1 ∧ i ≤ i' + 1 ∧ k' < l.length ∧ i' ≤ m ∧ lo ≤ nd (l.getD k' 0) i' 7) ∧
  ∃ k' i', k' ≤ k + 1 ∧ k ≤ k' + 1 ∧ i' ≤ i + 1 ∧ i ≤ i' + 1 ∧ k' < l.length ∧ i' ≤ m ∧ nd (l.getD k' 0) i' 8 ≤ hi

theorem keep_of {c0 : ℝ} {l : List ℕ} {m k : ℕ} {lam b R g : ℝ} (h : InCell c0 l m k lam b R g) (hk : k + 1 < l.length) (l0 : 0 ≤ lam) (l1 : lam ≤ 1)
    {i : ℕ} (hi : i < m) {be : ℝ} (h0 : 0 ≤ be) (h1 : be ≤ 1) (e : b = i + be) {lo hi' : ℤ} (hlo : (lo : ℝ) ≤ 2 ^ 16 * xs c0 R g) (hhi : 2 ^ 16 * xs c0 R g ≤ hi')
    {k1 i1 : ℕ} (hk1 : k1 = k ∨ k1 = k + 1) (hi1 : i1 = i ∨ i1 = i + 1) : Keep l m k1 i1 lo hi' := by
  have w := h i hi be h0 h1 e 1
  simp only [F4] at w
  obtain ⟨k', i', a, b, c⟩ := corner_ge l0 l1 h0 h1 (hlo.trans w.2)
  obtain ⟨k'', i'', a', b', c'⟩ := corner_le l0 l1 h0 h1 (w.1.trans hhi)
  exact ⟨⟨k', i', by omega, by omega, by omega, by omega, by omega, by omega, by unfold tb at c; exact_mod_cast c⟩,
    ⟨k'', i'', by omega, by omega, by omega, by omega, by omega, by omega, by unfold tb at c'; exact_mod_cast c'⟩⟩

/-- **Grid theorem with side intervals**: `lo ≤ 2¹⁶ x ≤ hi` for the three sides. -/
theorem box {c0 : ℝ} {m : ℕ} {l : List ℕ} (C : Cov c0 m l) (hm : 0 < m) {f0 f1 f2 : ℤ × ℤ × ℤ × ℤ} {M : ℤ} (n0 : 0 ≤ f0.2.1) (n1 : 0 ≤ f1.2.1) (n2 : 0 ≤ f2.2.1)
    (q0 : 0 ≤ f0.2.2.1) (q1 : 0 ≤ f1.2.2.1) (q2 : 0 ≤ f2.2.2.1) {lo0 hi0 lo1 hi1 lo2 hi2 : ℤ}
    (H : ∀ k < l.length, ∀ i0 i1 i2, i0 + i1 + i2 = m → Keep l m k i0 lo0 hi0 → Keep l m k i1 lo1 hi1 → Keep l m k i2 lo2 hi2 →
      ndv (l.getD k 0) i0 f0 + ndv (l.getD k 0) i1 f1 + ndv (l.getD k 0) i2 f2 ≤ M)
    {R g0 g1 g2 : ℝ} (t : Tile c0 c0 R g0 g1 g2) (x0 : (lo0 : ℝ) ≤ 2 ^ 16 * xs c0 R g0 ∧ 2 ^ 16 * xs c0 R g0 ≤ hi0)
    (x1 : (lo1 : ℝ) ≤ 2 ^ 16 * xs c0 R g1 ∧ 2 ^ 16 * xs c0 R g1 ≤ hi1) (x2 : (lo2 : ℝ) ≤ 2 ^ 16 * xs c0 R g2 ∧ 2 ^ 16 * xs c0 R g2 ≤ hi2) :
    side c0 f0.1 f0.2.1 f0.2.2.1 f0.2.2.2 R g0 + side c0 f1.1 f1.2.1 f1.2.2.1 f1.2.2.2 R g1 + side c0 f2.1 f2.2.1 f2.2.2.1 f2.2.2.2 R g2 ≤ M / 2 ^ 16 := by
  obtain ⟨k, hk, lam, l0, l1, b0, b1, b2, h0, h1, h2, sum, c1, c2, c3⟩ := C _ _ _ _ t
  obtain ⟨i0, p0, e0, r0, s0, t0⟩ := place hm h0 (by linarith)
  obtain ⟨i1, p1, e1, r1, s1, t1⟩ := place hm h1 (by linarith)
  obtain ⟨i2, p2, e2, r2, s2, t2⟩ := place hm h2 (by linarith)
  have a0 := side_le c1 n0 q0 p0 r0 s0 t0
  have a1 := side_le c2 n1 q1 p1 r1 s1 t1
  have a2 := side_le c3 n2 q2 p2 r2 s2 t2
  have lev : ∀ k1, (k1 = k ∨ k1 = k + 1) → _ := fun k1 hk1 =>
    level_le (m := m) (M := (M : ℝ)) (fun i => ((ndv (l.getD k1 0) i f0 : ℤ) : ℝ)) (fun i => ((ndv (l.getD k1 0) i f1 : ℤ) : ℝ))
      (fun i => ((ndv (l.getD k1 0) i f2 : ℤ) : ℝ)) r0 s0 r1 s1 r2 s2 (by rw [← t0, ← t1, ← t2]; exact sum)
      (fun j0 j1 j2 a b c d => by
        have := H k1 (by omega) j0 j1 j2 d (keep_of c1 hk l0 l1 p0 r0 s0 t0 x0.1 x0.2 hk1 a) (keep_of c2 hk l0 l1 p1 r1 s1 t1 x1.1 x1.2 hk1 b)
          (keep_of c3 hk l0 l1 p2 r2 s2 t2 x2.1 x2.2 hk1 c)
        exact_mod_cast this)
  have u := mul_le_mul_of_nonneg_left (lev k (.inl rfl)) (sub_nonneg.mpr l1)
  have v := mul_le_mul_of_nonneg_left (lev (k + 1) (.inr rfl)) l0
  unfold bil at a0 a1 a2
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- **Grid theorem**: a bound at all nodes is a bound for all tiles. -/
theorem bound {c0 : ℝ} {m : ℕ} {l : List ℕ} (C : Cov c0 m l) (hm : 0 < m) {f0 f1 f2 : ℤ × ℤ × ℤ × ℤ} {M : ℤ} (n0 : 0 ≤ f0.2.1) (n1 : 0 ≤ f1.2.1) (n2 : 0 ≤ f2.2.1)
    (q0 : 0 ≤ f0.2.2.1) (q1 : 0 ≤ f1.2.2.1) (q2 : 0 ≤ f2.2.2.1)
    (H : ∀ k < l.length, ∀ i0 i1 i2, i0 + i1 + i2 = m → ndv (l.getD k 0) i0 f0 + ndv (l.getD k 0) i1 f1 + ndv (l.getD k 0) i2 f2 ≤ M) : TileBound c0 f0 f1 f2 M :=
  fun _ _ _ _ t => box C hm n0 n1 n2 q0 q1 q2 (fun k hk i0 i1 i2 s _ _ _ => H k hk i0 i1 i2 s) t ⟨Int.floor_le _, Int.le_ceil _⟩ ⟨Int.floor_le _, Int.le_ceil _⟩
    ⟨Int.floor_le _, Int.le_ceil _⟩

/-- the same in the form that the certificates use (`Grid` in `Tammes/CertSound.lean`, `n = m + 1`) -/
theorem Cov.grid {c0 : ℝ} {m : ℕ} {l : List ℕ} (C : Cov c0 m l) (hm : 0 < m) (f0 f1 f2 : ℤ × ℤ × ℤ × ℤ) (M : ℤ) (n0 : 0 ≤ f0.2.1) (n1 : 0 ≤ f1.2.1) (n2 : 0 ≤ f2.2.1)
    (q0 : 0 ≤ f0.2.2.1) (q1 : 0 ≤ f1.2.2.1) (q2 : 0 ≤ f2.2.2.1)
    (H : ∀ r ∈ l, ∀ i0 i1 i2, i0 + i1 + i2 + 1 = m + 1 → ndv r i0 f0 + ndv r i1 f1 + ndv r i2 f2 ≤ M) : TileBound c0 f0 f1 f2 M :=
  bound C hm n0 n1 n2 q0 q1 q2 fun k hk i0 i1 i2 s => H _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk) i0 i1 i2 (by omega)

/-! ## Every tile lies in a cell

`θ` with `sin R sin θ = sin (d₀/2)` is the smallest possible angle; `θ = π/3 - m s`, and `g = θ + 3 b s`. -/
open Real

/-- the statement on the tables: `P = cot γ`, `Q = cot θ`, `s = (k + lam) u` -/
def Cells (c0 : ℝ) (K m : ℕ) (u : ℝ) (l : List ℕ) : Prop := ∀ k < K, ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ i < m, ∀ be : ℝ, 0 ≤ be → be ≤ 1 → ∀ j : Fin 4,
  let s := (k + lam) * u
  let g := π / 3 + (3 * (i + be) - m) * s
  let f := Face.fn ((1 - c0) / 2) (cos g / sin g) (cos (π / 3 - m * s) / sin (π / 3 - m * s)) j
  bil (tb l (6 + 2 * j)) k lam i be ≤ 2 ^ 16 * f ∧ 2 ^ 16 * f ≤ bil (tb l (5 + 2 * j)) k lam i be

/-- the functions of a side in the coordinates of the tables -/
theorem fn_eq {c0 R g θ : ℝ} (h1 : c0 < 1) (R0 : 0 < R) (R1 : R < π / 2) (g0 : 0 < g) (g1 : g < π) (θ0 : 0 < sin θ)
    (e : (sin R * sin θ) ^ 2 = (1 - c0) / 2) (j : Fin 4) : Face.fn ((1 - c0) / 2) (cos g / sin g) (cos θ / sin θ) j = F4 c0 j R g := by
  have sR : 0 < sin R := sin_pos_of_pos_of_lt_pi R0 (by linarith [pi_pos])
  have cR : 0 < cos R := cos_pos_of_mem_Ioo ⟨by linarith, R1⟩
  have sg : 0 < sin g := sin_pos_of_pos_of_lt_pi g0 g1
  have T (x : ℝ) (h : 0 < sin x) : 1 + (cos x / sin x) ^ 2 = 1 / sin x ^ 2 := by
    have := h.ne'
    field_simp; linarith [sin_sq_add_cos_sq x]
  have p : Face.p2 ((1 - c0) / 2) (cos θ / sin θ) = cos R ^ 2 := by
    have := θ0.ne'
    unfold Face.p2; rw [T θ θ0, ← e]; field_simp; linarith [sin_sq_add_cos_sq R]
  have o : Face.omF ((1 - c0) / 2) (cos g / sin g) (cos θ / sin θ) = om R g := by
    unfold Face.omF Face.kap om; rw [p, sqrt_sq cR.le, div_div, mul_comm (sin g)]
  have x : Face.xF (cos g / sin g) (cos θ / sin θ) = xs c0 R g := by
    have a := θ0.ne'
    have b := sg.ne'
    have c : 1 - c0 ≠ 0 := by linarith
    have q : 1 / sin θ ^ 2 = sin R ^ 2 * 2 / (1 - c0) := by rw [div_eq_div_iff (by positivity) c]; linarith [e]
    unfold Face.xF xs prd; rw [T θ θ0, T g sg, q]; field_simp; ring
  match j with
  | 0 => exact o
  | 1 => exact x
  | 2 => show Face.xF _ _ * Face.omF _ _ _ = _; rw [o, x]; rfl
  | 3 => show Face.xF _ _ * (Face.xF _ _ * Face.omF _ _ _) = _; rw [o, x]; unfold F4; ring

/-- `cot` decreases -/
theorem cot_lt {x y : ℝ} (x0 : 0 < x) (xy : x < y) (y1 : y < π) : cos y / sin y < cos x / sin x := by
  have sx := sin_pos_of_pos_of_lt_pi x0 (xy.trans y1)
  have sy := sin_pos_of_pos_of_lt_pi (x0.trans xy) y1
  rw [div_lt_div_iff₀ sy sx]
  have := sin_pos_of_pos_of_lt_pi (sub_pos.mpr xy) (by linarith)
  rw [sin_sub] at this; linarith

/-- **Cover**: from the statement on the tables to the statement on the tiles. `last`: the last level is beyond the largest radius. -/
theorem Cells.cov {c0 : ℝ} {K m : ℕ} {u : ℝ} {l : List ℕ} (C : Cells c0 K m u l) (h0 : 0 ≤ c0) (h1 : c0 < 1) (hK : 0 < K) (hm : 0 < m) (hu : 0 < u) (hl : l.length = K + 1)
    (small : K * m * u ≤ 1) (last : 0 ≤ cos (π / 3 - m * (K * u)) / sin (π / 3 - m * (K * u)) ∧
      1 + 2 * c0 ≤ (cos (π / 3 - m * (K * u)) / sin (π / 3 - m * (K * u))) ^ 2) : Cov c0 m l := by
  intro R g0 g1 g2 t
  have m' : (0 : ℝ) < m := by exact_mod_cast hm
  have K' : (0 : ℝ) < K := by exact_mod_cast hK
  have R1 := t.R_lt
  have sR : 0 < sin R := sin_pos_of_pos_of_lt_pi t.R_pos (by linarith [pi_pos])
  have S0 : 0 < (1 - c0) / 2 := by linarith
  set r := √((1 - c0) / 2) with hr
  have r0 : 0 < r := sqrt_pos.mpr S0
  have r2 : r ^ 2 = (1 - c0) / 2 := sq_sqrt S0.le
  -- a side is at least `r / sin R`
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
  set s := (π / 3 - θ) / m with hs
  have s0 : 0 ≤ s := div_nonneg (by linarith) m'.le
  have ms : m * s = π / 3 - θ := by rw [hs]; field_simp
  have thr : π / 3 - m * s = θ := by rw [ms]; ring
  have s1 : s ≤ K * u := by
    by_contra h
    have h := not_le.mp h
    have j1 : m * (K * u) < m * s := mul_lt_mul_of_pos_left h m'
    have j2 : θ < π / 3 - m * (K * u) := by linarith
    have j3 := cot_lt θ0 j2 (by have : 0 < m * (K * u) := by positivity
                                linarith)
    have j4 : (cos θ / sin θ) ^ 2 < 1 + 2 * c0 := by
      have cR := t.R_cos
      have q : 1 + (cos θ / sin θ) ^ 2 = 1 / sin θ ^ 2 := by have := sθ.ne'; field_simp; linarith [sin_sq_add_cos_sq θ]
      have q2 : 1 / sin θ ^ 2 = sin R ^ 2 * 2 / (1 - c0) := by rw [div_eq_div_iff (by positivity) (by linarith)]; linarith [e]
      have q3 : sin R ^ 2 * 2 / (1 - c0) < 2 * (1 + c0) := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith [sin_sq_add_cos_sq R]
      linarith
    have := pow_lt_pow_left₀ j3 last.1 (two_ne_zero)
    linarith [last.2]
  obtain ⟨k, hk, lam, l0, l1, hkl⟩ := place hK (div_nonneg s0 hu.le) ((div_le_iff₀ hu).mpr s1)
  have sk : s = (k + lam) * u := by rw [← hkl]; field_simp
  -- one side
  have one (b g : ℝ) (a : 0 < g) (c : g < π) (h : g = θ + 3 * b * s) : InCell c0 l m k lam b R g := by
    intro i hi be be0 be1 hb j
    have := C k hk lam l0 l1 i hi be be0 be1 j
    simp only at this
    rw [← sk, thr, ← hb, show π / 3 + (3 * b - m) * s = g by rw [h]; linarith, fn_eq h1 t.R_pos R1 a c sθ e j] at this
    exact this
  refine ⟨k, by omega, lam, l0, l1, ?_⟩
  rcases eq_or_lt_of_le s0 with z | z
  · have q : θ = π / 3 := by rw [← z, mul_zero] at ms; linarith
    refine ⟨m / 3, m / 3, m / 3, by positivity, by positivity, by positivity, by ring, one _ _ a0 b0 ?_, one _ _ a1 b1 ?_, one _ _ a2 b2 ?_⟩ <;> rw [← z, mul_zero, add_zero] <;> linarith
  · have f (g : ℝ) : g = θ + 3 * ((g - θ) / (3 * s)) * s := by field_simp; ring
    refine ⟨(g0 - θ) / (3 * s), (g1 - θ) / (3 * s), (g2 - θ) / (3 * s), div_nonneg (by linarith) (by positivity), div_nonneg (by linarith) (by positivity),
      div_nonneg (by linarith) (by positivity), ?_, one _ _ a0 b0 (f _), one _ _ a1 b1 (f _), one _ _ a2 b2 (f _)⟩
    rw [← add_div, ← add_div, div_eq_iff (by positivity)]; linarith

end Tammes.Grid
