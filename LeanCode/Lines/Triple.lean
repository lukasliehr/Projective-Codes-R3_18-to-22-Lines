import Lines.TripleRep
import Lines.Model

/-! # No `n` lines with small coherence: the three-point bound

For unit vectors `X i`, `i < n`, and different `i, j, k` let `u, v, t` be the inner products of the pairs `ij, ik, jk`. The projections of the vectors on the plane orthogonal to `X i` are complex numbers
`ζ j` with `Re (ζ j · conj (ζ k)) = t - u v` and `|ζ j|² = 1 - u²`. For a polynomial `p` and a frequency `h`

`0 ≤ ∑ i, |∑ j ≠ i, p (u i j) ζ j ^ h|²`,

and this is a sum over all triples of the polynomial `Ef` (divided by `n - 2`). The squares of polynomials in `u, v, t` are nonnegative as well, also after the multiplication with `A - B u²` (this is
the bound for the inner products) or with the Gram determinant. The certificate gives such a sum whose value is negative: up to permutations of `u, v, t` all coefficients except the constant one nearly
cancel, and the constant one is negative (`no_lines`). -/

noncomputable section
open Finset
namespace Lines.TriK
open Tammes
open Tammes.FaceK (force forceI and2)
open scoped RealInnerProductSpace ComplexConjugate

/-! ### Sums over triples -/
variable {n : ℕ}
/-- the sum over all triples of different indices -/
def Tr (u : Fin n → Fin n → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ := ∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then f (u i j) (u i k) (u j k) else 0

variable {u : Fin n → Fin n → ℝ} {f g : ℝ → ℝ → ℝ → ℝ}
theorem Tr.add (f g : ℝ → ℝ → ℝ → ℝ) : Tr u (fun x y z => f x y z + g x y z) = Tr u f + Tr u g := by
  unfold Tr; simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
theorem Tr.mul (c : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Tr u (fun x y z => c * f x y z) = c * Tr u f := by
  unfold Tr; simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
theorem Tr.zero : Tr u (fun _ _ _ => 0) = 0 := by unfold Tr; simp
theorem Tr.mono (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f (u i j) (u i k) (u j k) ≤ g (u i j) (u i k) (u j k)) : Tr u f ≤ Tr u g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => by
    split_ifs with q
    · exact h i j k q.1 q.2.1 q.2.2
    · exact le_rfl
theorem Tr.nonneg (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 ≤ f (u i j) (u i k) (u j k)) : 0 ≤ Tr u f := by
  rw [← Tr.zero (u := u)]; exact Tr.mono h
/-- exchange of `j` and `k` -/
theorem Tr.swap1 (s : ∀ i j, u i j = u j i) (f : ℝ → ℝ → ℝ → ℝ) : Tr u (fun x y z => f y x z) = Tr u f := by
  unfold Tr
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [s k j]; exact if_congr (by tauto) rfl rfl
/-- exchange of `i` and `j` -/
theorem Tr.swap2 (s : ∀ i j, u i j = u j i) (f : ℝ → ℝ → ℝ → ℝ) : Tr u (fun x y z => f x z y) = Tr u f := by
  unfold Tr
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [s j i]; exact if_congr (by constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a.symm, c, b⟩) rfl rfl

/-- the triples with the first index `i` -/
theorem inner_sum (i : Fin n) (F : Fin n → Fin n → ℝ) : (∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then F j k else 0) = ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, F j k := by
  have a (j : Fin n) : (∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then F j k else 0) = if j ∈ univ.erase i then ∑ k ∈ (univ.erase i).erase j, F j k else 0 := by
    split_ifs with h
    · have h := (mem_erase.mp h).1
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext k; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
      exact ⟨fun q => ⟨q.2.2.symm, q.2.1.symm⟩, fun q => ⟨h.symm, q.2.symm, q.1.symm⟩⟩
    · refine sum_eq_zero fun k _ => if_neg fun q => h (mem_erase.mpr ⟨q.1.symm, mem_univ _⟩)
  rw [sum_congr rfl fun j _ => a j, ← sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => rfl

/-! ### The squares of the first kind -/
/-- `qh` gives the real parts of the powers -/
theorem qh_re (w : ℂ) : ∀ n k : ℕ, qh w.re (Complex.normSq w) n (w ^ k).re (w ^ (k + 1)).re = (w ^ (k + n)).re
  | 0, _ => rfl
  | n + 1, k => by
    have e : 2 * (w.re * (w ^ (k + 1)).re) - Complex.normSq w * (w ^ k).re = (w ^ (k + 1 + 1)).re := by
      rw [pow_succ w (k + 1), pow_succ w k, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.mul_im]; ring
    show qh _ _ n _ _ = _
    rw [e, qh_re w n (k + 1)]; congr 2; omega

/-- coordinates with respect to a unit vector -/
theorem frame (x : V) (hx : ‖x‖ = 1) : ∃ p q : V → ℝ, ∀ y z : V, ⟪y, z⟫ = ⟪x, y⟫ * ⟪x, z⟫ + p y * p z + q y * q z := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => x) := ⟨fun _ => hx, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb : b 0 = x := hb 0 (Set.mem_singleton 0)
  refine ⟨fun y => ⟪b 1, y⟫, fun y => ⟪b 2, y⟫, fun y z => ?_⟩
  have h := b.sum_inner_mul_inner y z
  rw [Fin.sum_univ_three, hb, real_inner_comm x y, real_inner_comm (b 1) y, real_inner_comm (b 2) y] at h
  exact h.symm

variable {X : Fin n → V}
theorem Tr.E (hX : OnSphere X) {m : ℕ} (hn : n = m + 2) (h : ℕ) (cs : List ℤ) : 0 ≤ Tr (fun i j => ⟪X i, X j⟫) (Ef m h cs) := by
  unfold Tr
  refine sum_nonneg fun i _ => ?_
  obtain ⟨p, q, hpq⟩ := frame (X i) (hX i)
  let a : Fin n → ℝ := fun j => uni ⟪X i, X j⟫ (h % 2) cs
  let ζ : Fin n → ℂ := fun j => ⟨p (X j), q (X j)⟩
  have re (j k : Fin n) : (ζ j * conj (ζ k)).re = ⟪X j, X k⟫ - ⟪X i, X j⟫ * ⟪X i, X k⟫ := by
    rw [hpq (X j) (X k)]; simp [ζ]; ring
  have nm (j : Fin n) : Complex.normSq (ζ j) = 1 - ⟪X i, X j⟫ * ⟪X i, X j⟫ := by
    have := hpq (X j) (X j)
    rw [real_inner_self_eq_norm_sq, hX j] at this
    rw [Complex.normSq_apply]; show p (X j) * p (X j) + q (X j) * q (X j) = _; linarith
  let K : Fin n → Fin n → ℝ := fun j k => a j * a k * ((ζ j * conj (ζ k)) ^ h).re
  have ek (j k : Fin n) : Ef m h cs ⟪X i, X j⟫ ⟪X i, X k⟫ ⟪X j, X k⟫ = K j j + m * K j k := by
    have q1 : qh (⟪X j, X k⟫ - ⟪X i, X j⟫ * ⟪X i, X k⟫) ((1 - ⟪X i, X j⟫ * ⟪X i, X j⟫) * (1 - ⟪X i, X k⟫ * ⟪X i, X k⟫)) h 1 (⟪X j, X k⟫ - ⟪X i, X j⟫ * ⟪X i, X k⟫) = ((ζ j * conj (ζ k)) ^ h).re := by
      have := qh_re (ζ j * conj (ζ k)) h 0
      rw [pow_zero, Nat.zero_add, pow_one, Nat.zero_add, re, map_mul, Complex.normSq_conj, nm, nm] at this
      exact this
    have q2 : ((ζ j * conj (ζ j)) ^ h).re = (1 - ⟪X i, X j⟫ * ⟪X i, X j⟫) ^ h := by
      rw [Complex.mul_conj, nm, ← Complex.ofReal_pow, Complex.ofReal_re]
    unfold Ef; rw [q1]; show _ = a j * a j * _ + m * (a j * a k * _); rw [q2]
  have sq : 0 ≤ ∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, K j k := by
    have : ∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, K j k = Complex.normSq (∑ j ∈ univ.erase i, (a j : ℂ) * ζ j ^ h) := by
      have e : ((Complex.normSq (∑ j ∈ univ.erase i, (a j : ℂ) * ζ j ^ h) : ℝ) : ℂ) = ∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, ((a j * a k : ℝ) : ℂ) * (ζ j * conj (ζ k)) ^ h := by
        rw [← Complex.mul_conj, map_sum, sum_mul_sum]
        refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
        rw [map_mul, map_pow, Complex.conj_ofReal, mul_pow]; push_cast; ring
      have := congrArg Complex.re e
      rw [Complex.ofReal_re, Complex.re_sum] at this
      rw [this]
      refine sum_congr rfl fun j _ => ?_
      rw [Complex.re_sum]
      exact sum_congr rfl fun k _ => by rw [Complex.re_ofReal_mul]
    rw [this]; exact Complex.normSq_nonneg _
  rw [inner_sum i fun j k => Ef m h cs ⟪X i, X j⟫ ⟪X i, X k⟫ ⟪X j, X k⟫]
  have : ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, Ef m h cs ⟪X i, X j⟫ ⟪X i, X k⟫ ⟪X j, X k⟫ = m * ∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, K j k := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_congr rfl fun k _ => ek j k, sum_add_distrib, sum_const, ← mul_sum, card_erase_of_mem hj, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, ← add_sum_erase _ _ hj,
      show n - 1 - 1 = m by omega, nsmul_eq_mul]
    ring
  rw [this]; exact mul_nonneg (Nat.cast_nonneg _) sq

/-- the multipliers are nonnegative -/
theorem G_nonneg (hX : OnSphere X) {A B : ℕ} {c : ℝ} (hc : B * c ^ 2 ≤ A) (hs : ∀ i j, i ≠ j → |⟪X i, X j⟫| ≤ c) (g : ℕ) {i j k : Fin n} (ij : i ≠ j) :
    0 ≤ Gf A B g ⟪X i, X j⟫ ⟪X i, X k⟫ ⟪X j, X k⟫ := by
  match g with
  | 0 => exact zero_le_one
  | 1 =>
    have a := abs_le.mp (hs i j ij)
    have : ⟪X i, X j⟫ * ⟪X i, X j⟫ ≤ c ^ 2 := by nlinarith
    show 0 ≤ (A : ℝ) - B * _
    nlinarith [Nat.cast_nonneg (α := ℝ) B]
  | g + 2 =>
    obtain ⟨p, q, hpq⟩ := frame (X i) (hX i)
    have hyy := hpq (X j) (X j)
    have hzz := hpq (X k) (X k)
    have hyz := hpq (X j) (X k)
    rw [real_inner_self_eq_norm_sq, hX j, one_pow] at hyy
    rw [real_inner_self_eq_norm_sq, hX k, one_pow] at hzz
    have e : Gf A B (g + 2) ⟪X i, X j⟫ ⟪X i, X k⟫ ⟪X j, X k⟫ = (p (X j) * q (X k) - q (X j) * p (X k)) ^ 2 := by
      show 1 + 2 * (⟪X i, X j⟫ * (⟪X i, X k⟫ * ⟪X j, X k⟫)) - _ * _ - _ * _ - _ * _ = _
      rw [hyz]
      linear_combination (1 - ⟪X i, X k⟫ ^ 2) * hyy + (p (X j) * p (X j) + q (X j) * q (X j)) * hzz
    rw [e]; positivity

/-! ### The value of a certificate -/
/-- `v` is the value of a list of terms with a nonnegative sum over the triples -/
def Good (X : Fin n → V) (w M N m : ℕ) (v : ℤ) : Prop := ∃ f, Rep w M N m v f ∧ 0 ≤ Tr (fun i j => ⟪X i, X j⟫) f

variable {w M d m A B : ℕ} {c : ℝ}
theorem good_W (hX : OnSphere X) (hn : n = m + 2) : ∀ {l : List (ℕ × List ℤ)} {N : ℕ} {s : ℤ}, degW d l = true → Good X w M N (2 * d) s → Good X w M (nW m l N) (2 * d) (WK m w M l s)
  | [], _, _, _, g => g
  | ⟨h, cs⟩ :: l, N, s, e, ⟨f, r, p⟩ => by
    obtain ⟨e1, e2⟩ := and2_iff.mp e
    have e1 : h + (h % 2 + 2 * cs.length) ≤ d + 2 := Nat.le_of_ble_eq_true e1
    have q1 : nW m (⟨h, cs⟩ :: l) N = nW m l (N + nE m h cs) := force_eq _ _
    have q2 : WK m w M (⟨h, cs⟩ :: l) s = WK m w M l (s + EK m w M h cs) := forceI_eq _ _
    rw [q1, q2]
    refine good_W hX hn e2 ?_
    rcases cs with _ | ⟨c, cs⟩
    · have z1 : nE m h [] = 0 := by show force 0 _ = 0; rw [force_eq]; simp
      have z2 : EK m w M h [] = 0 := by unfold EK; simp only [forceI_eq]; show 0 * 0 * _ + _ * (0 * 0 * _) = (0 : ℤ); simp
      rw [z1, z2, add_zero, add_zero]; exact ⟨f, r, p⟩
    · refine ⟨_, r.add (Rep.E m h (c :: cs) e1 (by rw [List.length_cons] at e1; omega)), ?_⟩
      rw [Tr.add]; exact add_nonneg p (Tr.E hX hn h _)
theorem good_Q (hX : OnSphere X) (hc : B * c ^ 2 ≤ A) (hs : ∀ i j, i ≠ j → |⟪X i, X j⟫| ≤ c) : ∀ {l : List Blk} {N : ℕ} {s : ℤ}, degQ d l = true → Good X w M N (2 * d) s →
    Good X w M (nQ A B l N) (2 * d) (QK A B w M l s)
  | [], _, _, _, g => g
  | b :: l, N, s, e, ⟨f, r, p⟩ => by
    obtain ⟨e1, e2⟩ := and2_iff.mp e
    have q1 : nQ A B (b :: l) N = nQ A B l (N + ng A B b.g * nrows b.rows 0) := force_eq _ _
    have q2 : QK A B w M (b :: l) s = QK A B w M l (s + gK A B w M b.g * rowsK (b.bas.map (polyK w M)) b.rows 0) := by
      show forceI _ _ = _; rw [forceI_eq, forceI_eq, basK_eq]; rfl
    rw [q1, q2]
    refine good_Q hX hc hs e2 ?_
    obtain ⟨k, hk, hd⟩ : ∃ k, degB k b.bas = true ∧ (if b.g = 0 then 0 else 2) + 2 * k ≤ 2 * d := by
      rcases hg : b.g with _ | g
      · rw [hg] at e1; exact ⟨d, e1, by simp⟩
      · rw [hg] at e1
        obtain ⟨a, b⟩ := and2_iff.mp e1
        have : 1 ≤ d := Nat.le_of_ble_eq_true a
        exact ⟨d - 1, b, by simp; omega⟩
    obtain ⟨g, rg, pg⟩ := Rep.rows (w := w) (M := M) hk b.rows (Rep.zero (m := 2 * k)) fun _ _ _ => le_rfl
    refine ⟨_, r.add (((Rep.G A B b.g).mul rg).mono le_rfl hd), ?_⟩
    rw [Tr.add]
    exact add_nonneg p (Tr.nonneg fun i j k ij _ _ => mul_nonneg (G_nonneg hX hc hs b.g ij) (pg _ _ _))

end Lines.TriK
end
