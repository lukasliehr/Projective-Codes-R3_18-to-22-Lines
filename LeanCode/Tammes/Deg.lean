import Tammes.MainHull

/-! # Weights that depend on the degrees; no `n ≥ n0` points

`DegCert`: weights `w k`, prices `p k` for the degrees `3 ≤ k ≤ K` (every degree above `K` counts as `K`), one function `q ≥ 0` of the inner product for the
convexity. `DegCert.none`: no hull triangulation with `n ≥ n0` vertices. All `n` are treated at the same time, without an area argument and without a bound for the
degrees: from `2 π w k - k (p k) + lam (6 - k) ≥ mu` and `∑ (6 - k) = 12` follows `n mu - 12 lam ≤ 0`. -/

namespace Tammes
open Finset Hull27
open scoped RealInnerProductSpace
noncomputable section

variable {N : ℕ}

/-- the degree of a vertex, counted up to `K` -/
def Hull27.Atlas.dg (T : Atlas N) (K : ℕ) (v : Fin N) : ℕ := min (T.nbr v).card K

structure DegCert (c0 : ℝ) (n0 K : ℕ) (w p : ℕ → ℝ) (q : ℝ → ℝ) (lam mu : ℝ) : Prop where
  q0 : ∀ t, t ≤ c0 → 0 ≤ q t
  tile : ∀ R g0 g1 g2 : ℝ, Tile c0 c0 R g0 g1 g2 → ∀ i j k : ℕ, 3 ≤ i → i ≤ K → 3 ≤ j → j ≤ K → 3 ≤ k → k ≤ K →
    phi (w i + w j) (q (prd R g0)) 0 R g0 + phi (w j + w k) (q (prd R g1)) 0 R g1 + phi (w k + w i) (q (prd R g2)) 0 R g2 ≤ p i + p j + p k
  star : ∀ k : ℕ, 3 ≤ k → k ≤ K → mu ≤ 2 * Real.pi * w k - k * p k + lam * (6 - k)
  top : p K ≤ -lam
  K3 : 3 ≤ K
  mu0 : 0 ≤ mu
  sum : 12 * lam < n0 * mu

theorem DegCert.none {c0 : ℝ} {n0 K : ℕ} {w p : ℕ → ℝ} {q : ℝ → ℝ} {lam mu : ℝ} (D : DegCert c0 n0 K w p q lam mu) (hN : n0 ≤ N)
    {T : Atlas N} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} (H : IsHull T c0 Y R g) (s : Sep c0 Y) : False := by
  have r := H.sphere.toRegular
  have M := H.toMetric
  let d := T.dg K
  have d3 v : 3 ≤ d v := le_min (r.degree v) D.K3
  have dK v : d v ≤ K := min_le_right _ _
  have a := M.prices r (fun v => w (d v)) (fun x u => q (prd (R x u) (g x u))) (fun _ _ => 0) (fun x _ => p (d x))
    (fun x u e => D.q0 _ (by rw [← M.prd_eq e]; exact s.2 _ _ (r.ne e))) (fun x u e => by rw [M.prd_rev r e]) (fun _ _ _ => by simp) (fun x u y t => by
      have := D.tile _ _ _ _ (M.tile r s t) (d x) (d u) (d y) (d3 x) (dK x) (d3 u) (dK u) (d3 y) (dK y)
      simp only [M.R_tri t, (M.R_tri t.rot).trans (M.R_tri t)]
      linarith)
  have b : ∀ v : Fin N, mu - lam * (6 - ((T.nbr v).card : ℝ)) ≤ 2 * Real.pi * w (d v) - ∑ _u ∈ T.nbr v, p (d v) := by
    intro v
    rw [sum_const, nsmul_eq_mul]
    rcases le_total (T.nbr v).card K with h | h
    · have e : d v = (T.nbr v).card := min_eq_left h
      have := D.star (d v) (d3 v) (dK v)
      rw [e] at this ⊢; linarith
    · have e : d v = K := min_eq_right h
      have := D.star K D.K3 le_rfl
      have t := D.top
      have h' : (K : ℝ) ≤ (T.nbr v).card := by exact_mod_cast h
      rw [e]
      nlinarith
  have c := (sum_le_sum fun v _ => b v).trans a
  have ds : (∑ v, ((T.nbr v).card : ℝ)) + 12 = 6 * N := by exact_mod_cast H.degsum
  have e : ∑ v : Fin N, (mu - lam * (6 - ((T.nbr v).card : ℝ))) = N * mu - 12 * lam := by
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination lam * ds
  rw [e] at c
  have h : (n0 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [D.sum, D.mu0, mul_le_mul_of_nonneg_right h D.mu0]

/-- The number of points with inner products at most `c < 1` is bounded. -/
theorem sep_bounded {c : ℝ} (hc : c < 1) : ∃ B : ℕ, ∀ (n : ℕ) (X : Fin n → V), Sep c X → n ≤ B := by
  have tb : TotallyBounded (Metric.sphere (0 : V) 1) := (isCompact_sphere _ _).totallyBounded
  set r := Real.sqrt (2 * (1 - c)) with hr
  have r0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨t, ht, cov⟩ := _root_.Metric.totallyBounded_iff.mp tb (r / 2) (by linarith)
  refine ⟨ht.toFinset.card, fun n X s => ?_⟩
  have h : ∀ i, ∃ y ∈ ht.toFinset, dist (X i) y < r / 2 := by
    intro i
    have m : X i ∈ Metric.sphere (0 : V) 1 := by simp [s.1 i]
    have := cov m
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at this
    obtain ⟨y, hy, d⟩ := this
    exact ⟨y, ht.mem_toFinset.mpr hy, d⟩
  choose f hf hd using h
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have p := s.2 i j ne
    have d : dist (X i) (X j) < r := by
      have a := hd i; have b := hd j
      rw [← e] at b
      calc dist (X i) (X j) ≤ dist (X i) (f i) + dist (X j) (f i) := dist_triangle_right _ _ _
        _ < r := by linarith
    have e2 : dist (X i) (X j) ^ 2 = 2 - 2 * inner ℝ (X i) (X j) := by
      rw [dist_eq_norm, norm_sub_sq_real, s.1 i, s.1 j]; ring
    have e3 : r ^ 2 = 2 * (1 - c) := Real.sq_sqrt (by linarith)
    have := pow_lt_pow_left₀ d dist_nonneg two_ne_zero
    rw [e2, e3] at this; linarith
  calc n = (univ : Finset (Fin n)).card := by simp
    _ ≤ _ := card_le_card_of_injOn f (fun i _ => hf i) (inj.injOn)

/-- If no saturated configuration has `n ≥ n0` points, then there are no `n0` points at all (add points as long as possible). -/
theorem none_of_saturated {c0 : ℝ} (hc : c0 < 1) {n0 : ℕ} (h : ∀ n, n0 ≤ n → ∀ Y : Fin n → V, Sep c0 Y → ¬ Sat c0 Y) : ∀ X : Fin n0 → V, ¬ Sep c0 X := by
  intro X hX
  obtain ⟨B, hB⟩ := sep_bounded hc
  have key : ∀ k, ∃ Y : Fin (n0 + k) → V, Sep c0 Y := by
    intro k
    induction k with
    | zero => exact ⟨X, hX⟩
    | succ k ih =>
      obtain ⟨Y, hY⟩ := ih
      by_contra no
      exact h (n0 + k) (by omega) Y hY (sat_of_no_more (fun Z hZ => no ⟨Z, hZ⟩) hY)
  obtain ⟨Y, hY⟩ := key (B + 1)
  have := hB _ Y hY
  omega

/-- **No `n0` points** from a certificate with weights by degrees. -/
theorem DegCert.noPoints {c0 : ℝ} {n0 K : ℕ} {w p : ℕ → ℝ} {q : ℝ → ℝ} {lam mu : ℝ} (D : DegCert c0 n0 K w p q lam mu) (h0 : 0 ≤ c0) (h1 : c0 < 1)
    (hull : ∀ n, HullExists n) : ∀ X : Fin n0 → V, ¬ Sep c0 X :=
  none_of_saturated h1 fun n hn Y s t => by
    obtain ⟨T, R, g, H⟩ := hull n c0 Y h0 s.1 (s.injective h1) t
    exact D.none hn H s

/-! ## Two weights

The degrees are only distinguished as `< K` (low) and `≥ K` (high), and the weight of the convexity is `a (c0 - t)`. Then four bounds for tiles are enough. -/

/-- the function of a tile with the weights `x, y, z` at its corners -/
def tw (c0 a x y z R g0 g1 g2 : ℝ) : ℝ :=
  phi (x + y) (a * (c0 - prd R g0)) 0 R g0 + phi (y + z) (a * (c0 - prd R g1)) 0 R g1 + phi (z + x) (a * (c0 - prd R g2)) 0 R g2

theorem tw_rot (c0 a x y z R g0 g1 g2 : ℝ) : tw c0 a y z x R g1 g2 g0 = tw c0 a x y z R g0 g1 g2 := by unfold tw; ring

structure TwoCert (c0 : ℝ) (n0 K : ℕ) (wl wh pl ph a lam mu : ℝ) : Prop where
  t0 : ∀ R g0 g1 g2 : ℝ, Tile c0 c0 R g0 g1 g2 → tw c0 a wl wl wl R g0 g1 g2 ≤ 3 * pl
  t1 : ∀ R g0 g1 g2 : ℝ, Tile c0 c0 R g0 g1 g2 → tw c0 a wl wl wh R g0 g1 g2 ≤ 2 * pl + ph
  t2 : ∀ R g0 g1 g2 : ℝ, Tile c0 c0 R g0 g1 g2 → tw c0 a wh wh wl R g0 g1 g2 ≤ pl + 2 * ph
  t3 : ∀ R g0 g1 g2 : ℝ, Tile c0 c0 R g0 g1 g2 → tw c0 a wh wh wh R g0 g1 g2 ≤ 3 * ph
  a0 : 0 ≤ a
  low : ∀ k : ℕ, 3 ≤ k → k < K → mu ≤ 2 * Real.pi * wl - k * pl + lam * (6 - k)
  high : mu ≤ 2 * Real.pi * wh - K * ph + lam * (6 - K)
  top : ph ≤ -lam
  K3 : 3 ≤ K
  mu0 : 0 ≤ mu
  sum : 12 * lam < n0 * mu

theorem TwoCert.deg {c0 : ℝ} {n0 K : ℕ} {wl wh pl ph a lam mu : ℝ} (D : TwoCert c0 n0 K wl wh pl ph a lam mu) :
    DegCert c0 n0 K (fun k => if k < K then wl else wh) (fun k => if k < K then pl else ph) (fun t => a * (c0 - t)) lam mu where
  q0 t h := mul_nonneg D.a0 (by linarith)
  tile R g0 g1 g2 t i j k _ _ _ _ _ _ := by
    show tw c0 a _ _ _ R g0 g1 g2 ≤ _
    by_cases hi : i < K <;> by_cases hj : j < K <;> by_cases hk : k < K <;> simp only [hi, hj, hk, if_true, if_false]
    · linarith [D.t0 _ _ _ _ t]
    · linarith [D.t1 _ _ _ _ t]
    · linarith [D.t1 _ _ _ _ t.rot.rot, tw_rot c0 a wl wh wl R g0 g1 g2, tw_rot c0 a wh wl wl R g1 g2 g0]
    · linarith [D.t2 _ _ _ _ t.rot, tw_rot c0 a wl wh wh R g0 g1 g2]
    · linarith [D.t1 _ _ _ _ t.rot, tw_rot c0 a wh wl wl R g0 g1 g2]
    · linarith [D.t2 _ _ _ _ t.rot.rot, tw_rot c0 a wh wl wh R g0 g1 g2, tw_rot c0 a wl wh wh R g1 g2 g0]
    · linarith [D.t2 _ _ _ _ t]
    · linarith [D.t3 _ _ _ _ t]
  star k h3 hK := by
    by_cases h : k < K
    · simp only [if_pos h]; exact D.low k h3 h
    · obtain rfl : k = K := by omega
      simp only [if_neg h]; exact D.high
  top := by simpa using D.top
  K3 := D.K3
  mu0 := D.mu0
  sum := D.sum

theorem TwoCert.noPoints {c0 : ℝ} {n0 K : ℕ} {wl wh pl ph a lam mu : ℝ} (D : TwoCert c0 n0 K wl wh pl ph a lam mu) (h0 : 0 ≤ c0) (h1 : c0 < 1)
    (hull : ∀ n, HullExists n) : ∀ X : Fin n0 → V, ¬ Sep c0 X := D.deg.noPoints h0 h1 hull

end
end Tammes
