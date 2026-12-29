import Tammes.DegCase

/-! # No `n0` points, with a quadratic term

As `SatData` in DegCase.lean, but the convexity of an edge is `n x + q x²`; needed for 24 points at the cutoff of the case of 23 points. -/

noncomputable section
namespace Tammes
open Hull27 CertK
variable {c0 : ℝ}

/-- two weights: degrees less than 6 and at least 6; `n x + q x²` for every edge; prices of a corner; Euler multiplier; surplus of a vertex -/
structure SatQ where
  (wl wh n q pl ph lam mu : ℤ)
def SatQ.sd (S : SatQ) (W : ℤ) : ℤ × ℤ × ℤ × ℤ := (W, S.n, S.q, 0)
def SatQ.rows (S : SatQ) : List Row :=
  [(S.sd (2 * S.wl), S.sd (2 * S.wl), S.sd (2 * S.wl), 3 * S.pl), (S.sd (2 * S.wl), S.sd (S.wl + S.wh), S.sd (S.wl + S.wh), 2 * S.pl + S.ph),
   (S.sd (2 * S.wh), S.sd (S.wl + S.wh), S.sd (S.wl + S.wh), S.pl + 2 * S.ph), (S.sd (2 * S.wh), S.sd (2 * S.wh), S.sd (2 * S.wh), 3 * S.ph)]
/-- the inequalities between integers -/
def SatQ.Num (S : SatQ) (n0 : ℕ) : Prop :=
  S.wl ≤ 0 ∧ S.wh ≤ 0 ∧ 0 ≤ S.n ∧ 0 ≤ S.q ∧ S.ph ≤ -S.lam ∧ 0 ≤ S.mu ∧ 12 * S.lam < n0 * S.mu ∧
    (∀ k : ℕ, k < 6 → 3 ≤ k → S.mu * 10 ^ 6 ≤ S.wl * piHi + (-(k * S.pl) + S.lam * (6 - k)) * 10 ^ 6) ∧
    S.mu * 10 ^ 6 ≤ S.wh * piHi + (-((6 : ℕ) * S.ph) + S.lam * (6 - (6 : ℕ))) * 10 ^ 6
instance (S : SatQ) (n0 : ℕ) : Decidable (S.Num n0) := by unfold SatQ.Num; infer_instance

theorem SatQ.none (S : SatQ) (h0 : 0 ≤ c0) (h1 : c0 < 1) {n0 : ℕ} (h : ∀ r ∈ S.rows, Holds c0 r) (num : S.Num n0) : ∀ X : Fin n0 → V, ¬ Sep c0 X := by
  simp only [SatQ.rows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  obtain ⟨t0, t1, t2, t3⟩ := h
  obtain ⟨hl, hh, hn, hq, top, m0, sm, low, high⟩ := num
  have cv : (0 : ℝ) < 1 - c0 := by linarith
  let Q : ℝ → ℝ := fun t => (S.n * ((c0 - t) / (1 - c0)) + S.q * ((c0 - t) / (1 - c0)) ^ 2) / 2
  -- the function of a tile
  let F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun x y z R g0 g1 g2 =>
    phi (x + y) (Q (prd R g0)) 0 R g0 + phi (y + z) (Q (prd R g1)) 0 R g1 + phi (z + x) (Q (prd R g2)) 0 R g2
  have key (x y z : ℤ) (R g0 g1 g2 : ℝ) : F x y z R g0 g1 g2 =
      side c0 (x + y) S.n S.q 0 R g0 + side c0 (y + z) S.n S.q 0 R g1 + side c0 (z + x) S.n S.q 0 R g2 := by
    simp only [F, Q, side, phi, xs]; push_cast; ring
  have rot (x y z R g0 g1 g2 : ℝ) : F y z x R g1 g2 g0 = F x y z R g0 g1 g2 := by simp only [F]; ring
  have star (w p : ℤ) (hw : w ≤ 0) (k : ℕ) (h : S.mu * 10 ^ 6 ≤ w * piHi + (-(k * p) + S.lam * (6 - k)) * 10 ^ 6) :
      (S.mu : ℝ) / 2 ^ 16 ≤ 2 * Real.pi * w - k * ((p : ℝ) / 2 ^ 16) + (S.lam : ℝ) / 2 ^ 16 * (6 - k) := by
    have a := two_pi_ge hw
    have h' : (S.mu : ℝ) * 10 ^ 6 ≤ w * piHi + (-(k * p) + S.lam * (6 - k)) * 10 ^ 6 := by exact_mod_cast h
    have : (S.mu : ℝ) / 2 ^ 16 ≤ (w : ℝ) * piHi / 10 ^ 6 / 2 ^ 16 - k * ((p : ℝ) / 2 ^ 16) + (S.lam : ℝ) / 2 ^ 16 * (6 - k) := by
      rw [← sub_nonneg]
      have e : (w : ℝ) * piHi / 10 ^ 6 / 2 ^ 16 - k * ((p : ℝ) / 2 ^ 16) + (S.lam : ℝ) / 2 ^ 16 * (6 - k) - S.mu / 2 ^ 16
          = (w * piHi + (-(k * p) + S.lam * (6 - k)) * 10 ^ 6 - S.mu * 10 ^ 6) / 10 ^ 6 / 2 ^ 16 := by ring
      rw [e]
      exact div_nonneg (div_nonneg (by linarith) (by norm_num)) (by norm_num)
    linarith
  have a0 : ∀ R g0 g1 g2, Tile c0 c0 R g0 g1 g2 → F S.wl S.wl S.wl R g0 g1 g2 ≤ 3 * ((S.pl : ℝ) / 2 ^ 16) := fun R g0 g1 g2 t => by
    have a := t0 _ _ _ _ t; rw [key]; simp only [SatQ.sd, two_mul] at a; push_cast at a ⊢; linarith
  have a1 : ∀ R g0 g1 g2, Tile c0 c0 R g0 g1 g2 → F S.wl S.wl S.wh R g0 g1 g2 ≤ 2 * ((S.pl : ℝ) / 2 ^ 16) + (S.ph : ℝ) / 2 ^ 16 := fun R g0 g1 g2 t => by
    have a := t1 _ _ _ _ t; rw [key, add_comm S.wh S.wl]; simp only [SatQ.sd] at a; rw [two_mul S.wl] at a; push_cast at a ⊢; linarith
  have a2 : ∀ R g0 g1 g2, Tile c0 c0 R g0 g1 g2 → F S.wh S.wh S.wl R g0 g1 g2 ≤ (S.pl : ℝ) / 2 ^ 16 + 2 * ((S.ph : ℝ) / 2 ^ 16) := fun R g0 g1 g2 t => by
    have a := t2 _ _ _ _ t; rw [key, add_comm S.wh S.wl]; simp only [SatQ.sd] at a; rw [two_mul S.wh] at a; push_cast at a ⊢; linarith
  have a3 : ∀ R g0 g1 g2, Tile c0 c0 R g0 g1 g2 → F S.wh S.wh S.wh R g0 g1 g2 ≤ 3 * ((S.ph : ℝ) / 2 ^ 16) := fun R g0 g1 g2 t => by
    have a := t3 _ _ _ _ t; rw [key]; simp only [SatQ.sd, two_mul] at a; push_cast at a ⊢; linarith
  refine DegCert.noPoints (K := 6) (w := fun k => if k < 6 then (S.wl : ℝ) else S.wh) (p := fun k => if k < 6 then (S.pl : ℝ) / 2 ^ 16 else (S.ph : ℝ) / 2 ^ 16) (q := Q)
    (lam := (S.lam : ℝ) / 2 ^ 16) (mu := (S.mu : ℝ) / 2 ^ 16) (n0 := n0) ?_ h0 h1 fun _ => exists_hull
  exact
  { q0 := fun t h => by
      have x : 0 ≤ (c0 - t) / (1 - c0) := div_nonneg (by linarith) cv.le
      have b : (0 : ℝ) ≤ S.n := by exact_mod_cast hn
      have c : (0 : ℝ) ≤ S.q := by exact_mod_cast hq
      simp only [Q]; positivity
    tile := fun R g0 g1 g2 t i j k _ _ _ _ _ _ => by
      show F _ _ _ R g0 g1 g2 ≤ _
      by_cases hi : i < 6 <;> by_cases hj : j < 6 <;> by_cases hk : k < 6 <;> simp only [hi, hj, hk, if_true, if_false]
      · linarith [a0 _ _ _ _ t]
      · linarith [a1 _ _ _ _ t]
      · linarith [a1 _ _ _ _ t.rot.rot, rot S.wl S.wh S.wl R g0 g1 g2, rot S.wh S.wl S.wl R g1 g2 g0]
      · linarith [a2 _ _ _ _ t.rot, rot S.wl S.wh S.wh R g0 g1 g2]
      · linarith [a1 _ _ _ _ t.rot, rot S.wh S.wl S.wl R g0 g1 g2]
      · linarith [a2 _ _ _ _ t.rot.rot, rot S.wh S.wl S.wh R g0 g1 g2, rot S.wl S.wh S.wh R g1 g2 g0]
      · linarith [a2 _ _ _ _ t]
      · linarith [a3 _ _ _ _ t]
    star := fun k h3 hK => by
      by_cases h : k < 6
      · simp only [if_pos h]; exact star _ _ hl k (low k h h3)
      · obtain rfl : k = 6 := by omega
        simp only [if_neg h]; exact star _ _ hh 6 high
    top := by
      simp only [lt_irrefl, if_false]; rw [← neg_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast top) (by norm_num)
    K3 := by norm_num
    mu0 := div_nonneg (by exact_mod_cast m0) (by norm_num)
    sum := by
      have : (12 : ℝ) * S.lam < n0 * S.mu := by exact_mod_cast sm
      rw [← mul_div_assoc, ← mul_div_assoc]; exact div_lt_div_of_pos_right this (by norm_num) }

end Tammes
