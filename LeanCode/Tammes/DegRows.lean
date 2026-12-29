import Tammes.DegMark
import Tammes.GeoMain

/-! # The degree theorems from integer rows

The hypotheses are `TileBound`s (integers, unit `2⁻¹⁶`) and inequalities between integers; `π` enters through `3.141592 < π < 3.141593`. One case = numbers only. -/

namespace Tammes
open Hull27
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

theorem TileBound.mono {f0 f1 f2 : ℤ × ℤ × ℤ × ℤ} {M M' : ℤ} (h : TileBound c0 f0 f1 f2 M) (le : M ≤ M') : TileBound c0 f0 f1 f2 M' :=
  fun R g0 g1 g2 t => (h R g0 g1 g2 t).trans (div_le_div_of_nonneg_right (by exact_mod_cast le) (by norm_num))

theorem TileBound.rot' {f0 f1 f2 : ℤ × ℤ × ℤ × ℤ} {M : ℤ} (h : TileBound c0 f0 f1 f2 M) : TileBound c0 f1 f2 f0 M := fun R g0 g1 g2 t => by
  have := h R g2 g0 g1 t.rot.rot; linarith
theorem TileBound.swap' {f0 f1 f2 : ℤ × ℤ × ℤ × ℤ} {M : ℤ} (h : TileBound c0 f0 f1 f2 M) : TileBound c0 f2 f1 f0 M := fun R g0 g1 g2 t => by
  have := h R g2 g1 g0 t.swap; linarith

/-- `2 · 3.141593 · 2¹⁶ · 10⁶`, a bound from above for `2 π 2¹⁶ · 10⁶` -/
abbrev piHi : ℤ := 411774877696

theorem two_pi_ge {w : ℤ} (hw : w ≤ 0) : (w : ℝ) * piHi / 10 ^ 6 / 2 ^ 16 ≤ 2 * Real.pi * w := by
  have p2 := Real.pi_lt_d6
  have w0 : (w : ℝ) ≤ 0 := by exact_mod_cast hw
  unfold piHi; push_cast
  nlinarith

theorem xs_nonneg (h1 : c0 < 1) {t : ℝ} (ht : t ≤ c0) : 0 ≤ (c0 - t) / (1 - c0) := div_nonneg (by linarith) (by linarith)

theorem conv_nonneg (h1 : c0 < 1) {n q : ℤ} (hn : 0 ≤ n) (hq : 0 ≤ q) {t : ℝ} (ht : t ≤ c0) :
    0 ≤ (n * ((c0 - t) / (1 - c0)) + q * ((c0 - t) / (1 - c0)) ^ 2) / 2 := by
  have a := xs_nonneg h1 ht
  have b : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have c : (0 : ℝ) ≤ q := by exact_mod_cast hq
  positivity

theorem ord_of_area {A : ℤ} (area : TileBound c0 (-1, 0, 0, 0) (-1, 0, 0, 0) (-1, 0, 0, 0) (-A)) {w : ℤ} (hw : w ≤ 0) (R g0 g1 g2 : ℝ)
    (t : Tile c0 c0 R g0 g1 g2) : ordT w R g0 g1 g2 ≤ (2 * w * A : ℤ) / 2 ^ 16 := by
  have a := area _ _ _ _ t
  have b : ordT w R g0 g1 g2 = 2 * w * (om R g0 + om R g1 + om R g2) := by unfold ordT phi; ring
  have w0 : (w : ℝ) ≤ 0 := by exact_mod_cast hw
  simp only [side] at a
  push_cast at a ⊢
  have c : (A : ℝ) / 2 ^ 16 ≤ om R g0 + om R g1 + om R g2 := by rw [neg_div] at a; linarith
  have := mul_le_mul_of_nonpos_left c (by linarith : 2 * (w : ℝ) ≤ 0)
  rw [b]; linarith [mul_div_assoc (2 * (w : ℝ)) A (2 ^ 16)]

/-- **No `n0` points**: weights `wl` for the degrees `< K` and `wh` for the others, convexity `(n x) / 2`. -/
theorem none_of_rows (h0 : 0 ≤ c0) (h1 : c0 < 1) {n0 K : ℕ} {wl wh n pl ph lam mu : ℤ}
    (t0 : TileBound c0 (2 * wl, n, 0, 0) (2 * wl, n, 0, 0) (2 * wl, n, 0, 0) (3 * pl))
    (t1 : TileBound c0 (2 * wl, n, 0, 0) (wl + wh, n, 0, 0) (wl + wh, n, 0, 0) (2 * pl + ph))
    (t2 : TileBound c0 (2 * wh, n, 0, 0) (wl + wh, n, 0, 0) (wl + wh, n, 0, 0) (pl + 2 * ph))
    (t3 : TileBound c0 (2 * wh, n, 0, 0) (2 * wh, n, 0, 0) (2 * wh, n, 0, 0) (3 * ph))
    (num : wl ≤ 0 ∧ wh ≤ 0 ∧ 0 ≤ n ∧ 3 ≤ K ∧ ph ≤ -lam ∧ 0 ≤ mu ∧ 12 * lam < n0 * mu ∧
      (∀ k : ℕ, k < K → 3 ≤ k → mu * 10 ^ 6 ≤ wl * piHi + (-(k * pl) + lam * (6 - k)) * 10 ^ 6) ∧
      mu * 10 ^ 6 ≤ wh * piHi + (-(K * ph) + lam * (6 - K)) * 10 ^ 6) : ∀ X : Fin n0 → V, ¬ Sep c0 X := by
  obtain ⟨hl, hh, hn, hK, top, m0, sm, low, high⟩ := num
  have cv : (0 : ℝ) < 1 - c0 := by linarith
  have key (x y z : ℤ) (R g0 g1 g2 : ℝ) : tw c0 (n / (2 * (1 - c0))) x y z R g0 g1 g2 =
      side c0 (x + y) n 0 0 R g0 + side c0 (y + z) n 0 0 R g1 + side c0 (z + x) n 0 0 R g2 := by
    have := cv.ne'
    unfold tw side phi xs; push_cast; field_simp; ring
  have star (w p : ℤ) (hw : w ≤ 0) (k : ℕ) (h : mu * 10 ^ 6 ≤ w * piHi + (-(k * p) + lam * (6 - k)) * 10 ^ 6) :
      (mu : ℝ) / 2 ^ 16 ≤ 2 * Real.pi * w - k * ((p : ℝ) / 2 ^ 16) + (lam : ℝ) / 2 ^ 16 * (6 - k) := by
    have a := two_pi_ge hw
    have h' : (mu : ℝ) * 10 ^ 6 ≤ w * piHi + (-(k * p) + lam * (6 - k)) * 10 ^ 6 := by exact_mod_cast h
    have : (mu : ℝ) / 2 ^ 16 ≤ (w : ℝ) * piHi / 10 ^ 6 / 2 ^ 16 - k * ((p : ℝ) / 2 ^ 16) + (lam : ℝ) / 2 ^ 16 * (6 - k) := by
      rw [← sub_nonneg]
      have e : (w : ℝ) * piHi / 10 ^ 6 / 2 ^ 16 - k * ((p : ℝ) / 2 ^ 16) + (lam : ℝ) / 2 ^ 16 * (6 - k) - mu / 2 ^ 16
          = (w * piHi + (-(k * p) + lam * (6 - k)) * 10 ^ 6 - mu * 10 ^ 6) / 10 ^ 6 / 2 ^ 16 := by ring
      rw [e]
      exact div_nonneg (div_nonneg (by linarith) (by norm_num)) (by norm_num)
    linarith
  refine TwoCert.noPoints (K := K) (wl := (wl : ℝ)) (wh := (wh : ℝ)) (pl := (pl : ℝ) / 2 ^ 16) (ph := (ph : ℝ) / 2 ^ 16) (a := n / (2 * (1 - c0)))
    (lam := (lam : ℝ) / 2 ^ 16) (mu := (mu : ℝ) / 2 ^ 16)
    ⟨fun R g0 g1 g2 t => ?_, fun R g0 g1 g2 t => ?_, fun R g0 g1 g2 t => ?_, fun R g0 g1 g2 t => ?_, ?_, fun k h3 h6 => star wl pl hl k (low k h6 h3), star wh ph hh K high,
      ?_, hK, ?_, ?_⟩ h0 h1 fun _ => ?_
  · have a := t0 _ _ _ _ t; rw [key]; push_cast at a ⊢; simp only [two_mul] at a; linarith
  · have a := t1 _ _ _ _ t; rw [key]; push_cast at a ⊢; simp only [two_mul] at a; rw [add_comm wh wl]; linarith
  · have a := t2 _ _ _ _ t; rw [key]; push_cast at a ⊢; simp only [two_mul] at a; rw [add_comm wh wl]; linarith
  · have a := t3 _ _ _ _ t; rw [key]; push_cast at a ⊢; simp only [two_mul] at a; linarith
  · exact div_nonneg (by exact_mod_cast hn) (by linarith)
  · rw [← neg_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast top) (by norm_num)
  · exact div_nonneg (by exact_mod_cast m0) (by norm_num)
  · have : (12 : ℝ) * lam < n0 * mu := by exact_mod_cast sm
    rw [← mul_div_assoc, ← mul_div_assoc]; exact div_lt_div_of_pos_right this (by norm_num)
  · exact exists_hull

/-- **No vertex of degree 3**: weight `w1` there, `w0` elsewhere; convexity `(n x + q x²) / 2` and transfer `b x` at the rim. -/
theorem four_le_of_rows (h1 : c0 < 1) {A w0 w1 n q b mc mr : ℤ} (area : TileBound c0 (-1, 0, 0, 0) (-1, 0, 0, 0) (-1, 0, 0, 0) (-A))
    (r0 : TileBound c0 (w0 + w1, 0, 0, 0) (2 * w0, n, q, b) (w0 + w1, 0, 0, 0) mc)
    (r1 : TileBound c0 (2 * w0, n, q, -b) (2 * w0, 0, 0, 0) (2 * w0, 0, 0, 0) mr)
    (num : 5 ≤ N ∧ w0 ≤ 0 ∧ w1 ≤ 0 ∧ 0 ≤ n ∧ 0 ≤ q ∧ (3 * mc + 3 * mr + (2 * N - 10) * (2 * w0 * A)) * 10 ^ 6 < (w1 + (N - 1) * w0) * piHi)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin N) : 4 ≤ (T.nbr v).card := by
  obtain ⟨hN, h0', h1', hn, hq, lt⟩ := num
  refine no_degree_three (w0 := (w0 : ℝ)) (w1 := (w1 : ℝ)) (mc := (mc : ℝ) / 2 ^ 16) (mr := (mr : ℝ) / 2 ^ 16) (ns := fun _ => 0)
    (no := fun t => (n * ((c0 - t) / (1 - c0)) + q * ((c0 - t) / (1 - c0)) ^ 2) / 2) (b := fun t => b * ((c0 - t) / (1 - c0))) H s hN (fun _ _ => le_rfl)
    (fun t ht => conv_nonneg h1 hn hq ht) (fun R g0 g1 g2 t => ?_) (fun R g0 g1 g2 t => ?_) (ord_of_area area h0') ?_ v
  · refine le_trans (le_of_eq ?_) (r0 _ _ _ _ t)
    simp only [hubT, side, phi, xs]; push_cast; ring
  · refine le_trans (le_of_eq ?_) (r1 _ _ _ _ t)
    simp only [rimT, side, phi, xs]; push_cast; ring
  · have hw : w1 + (N - 1) * w0 ≤ 0 := by
      have : (0 : ℤ) ≤ N - 1 := by omega
      nlinarith
    have a := two_pi_ge hw
    have b : ((3 * mc + 3 * mr + (2 * N - 10) * (2 * w0 * A) : ℤ) : ℝ) * 10 ^ 6 < ((w1 + (N - 1) * w0 : ℤ) : ℝ) * piHi := by exact_mod_cast lt
    push_cast at a b ⊢
    refine lt_of_lt_of_le ?_ a
    rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]
    linarith

/-- **No vertex of degree at least `k0`**: weight `w1` there, `w0` elsewhere; convexity `(n x + q x²) / 2` at the spokes. -/
theorem lt_of_rows (h1 : c0 < 1) {k0 : ℕ} {A w0 w1 n q mc : ℤ} (area : TileBound c0 (-1, 0, 0, 0) (-1, 0, 0, 0) (-1, 0, 0, 0) (-A))
    (h : TileBound c0 (w0 + w1, n, q, 0) (2 * w0, 0, 0, 0) (w0 + w1, n, q, 0) mc)
    (num : 1 ≤ N ∧ w0 ≤ 0 ∧ w1 ≤ 0 ∧ 0 ≤ n ∧ 0 ≤ q ∧ mc ≤ 2 * w0 * A ∧
      (k0 * mc + (2 * N - 4 - k0) * (2 * w0 * A)) * 10 ^ 6 < (w1 + (N - 1) * w0) * piHi)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin N) : (T.nbr v).card < k0 := by
  obtain ⟨hN, h0', h1', hn, hq, le, lt⟩ := num
  refine no_large_degree (w0 := (w0 : ℝ)) (w1 := (w1 : ℝ)) (mc := (mc : ℝ) / 2 ^ 16)
    (ns := fun t => (n * ((c0 - t) / (1 - c0)) + q * ((c0 - t) / (1 - c0)) ^ 2) / 2) H s (fun t ht => conv_nonneg h1 hn hq ht)
    (fun R g0 g1 g2 t => ?_) (ord_of_area area h0') ?_ ?_ v
  · refine le_trans (le_of_eq ?_) (h _ _ _ _ t)
    simp only [hubT, side, phi, xs]; push_cast; ring
  · exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by norm_num)
  · have hw : w1 + (N - 1) * w0 ≤ 0 := by
      have : (0 : ℤ) ≤ N - 1 := by omega
      nlinarith
    have a := two_pi_ge hw
    have b : ((k0 * mc + (2 * N - 4 - k0) * (2 * w0 * A) : ℤ) : ℝ) * 10 ^ 6 < ((w1 + (N - 1) * w0 : ℤ) : ℝ) * piHi := by exact_mod_cast lt
    push_cast at a b ⊢
    refine lt_of_lt_of_le ?_ a
    rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]
    linarith

end Tammes
