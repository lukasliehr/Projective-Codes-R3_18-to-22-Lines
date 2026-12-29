import Tammes.Model
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# From inner products to angular distances

The proofs of this repository work with inner products: `Sep c X` says that the unit vectors `X 0, …, X (N - 1)` have pairwise inner
products at most `c`. The main theorems are stated with angular distances. This module contains the translation, for every number `N` of
points:

* `le_least_iff`: the inner products are at most `c` if and only if the least distance is at least `arccos c`;
* `least_eq`: if in addition the value `c` occurs, the least distance is equal to `arccos c`;
* `mem_list_of_card`: a list of pairs that contains all pairs with inner product `c`, and has the right length, contains no other pair;
* `inner_moved`, `room_of_table`: a point that is not needed for the least distance can be moved a little;
* `degrees_between`: decimals of the angle `arccos c` in degrees from decimals of `c`.
-/

noncomputable section
namespace Tammes.LeastDistance
open scoped RealInnerProductSpace

variable {N : ℕ}

/-- the angle between two unit vectors, in radians -/
def dist (x y : V) : ℝ := Real.arccos (inner ℝ x y)

/-- the least angle between two different points of `Y` -/
def least (Y : Fin N → V) : ℝ := sInf {d | ∃ i j, i ≠ j ∧ d = dist (Y i) (Y j)}

theorem inner_mem {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : -1 ≤ ⟪x, y⟫ ∧ ⟪x, y⟫ ≤ 1 := by
  have h := abs_real_inner_le_norm x y
  rw [hx, hy, one_mul] at h
  exact abs_le.mp h

theorem dist_comm (x y : V) : dist x y = dist y x := by unfold dist; rw [real_inner_comm]

theorem finite_dist (Y : Fin N → V) : {d | ∃ i j, i ≠ j ∧ d = dist (Y i) (Y j)}.Finite :=
  (Set.finite_range fun p : Fin N × Fin N => dist (Y p.1) (Y p.2)).subset fun _ ⟨i, j, _, h⟩ => ⟨(i, j), h.symm⟩

/-- the least distance is at most every distance -/
theorem least_le (Y : Fin N → V) {i j : Fin N} (h : i ≠ j) : least Y ≤ dist (Y i) (Y j) :=
  csInf_le (finite_dist Y).bddBelow ⟨i, j, h, rfl⟩

/-- the least distance is the distance of some pair -/
theorem least_attained (Y : Fin N → V) {a b : Fin N} (h : a ≠ b) : ∃ i j, i ≠ j ∧ least Y = dist (Y i) (Y j) :=
  Set.Nonempty.csInf_mem (s := {d | ∃ i j, i ≠ j ∧ d = dist (Y i) (Y j)}) ⟨dist (Y a) (Y b), a, b, h, rfl⟩ (finite_dist Y)

/-- `dist x y ≥ arccos c` means that the inner product is at most `c` -/
theorem le_dist_iff {c : ℝ} (h0 : -1 ≤ c) (h1 : c ≤ 1) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : Real.arccos c ≤ dist x y ↔ ⟪x, y⟫ ≤ c := by
  obtain ⟨p, q⟩ := inner_mem hx hy
  constructor
  · intro h
    by_contra k
    exact absurd h (not_le.mpr (Real.strictAntiOn_arccos ⟨h0, h1⟩ ⟨p, q⟩ (not_le.mp k)))
  · exact fun h => Real.arccos_le_arccos h

theorem dist_eq_iff {c : ℝ} (h0 : -1 ≤ c) (h1 : c ≤ 1) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : dist x y = Real.arccos c ↔ ⟪x, y⟫ = c :=
  ⟨fun h => Real.arccos_injOn (inner_mem hx hy) ⟨h0, h1⟩ h, fun h => by unfold dist; rw [h]⟩

/-- The least distance is at least `arccos c` if and only if all inner products are at most `c`. -/
theorem le_least_iff {c : ℝ} (h0 : -1 ≤ c) (h1 : c ≤ 1) {Y : Fin N → V} (hY : OnSphere Y) {a b : Fin N} (hab : a ≠ b) :
    Real.arccos c ≤ least Y ↔ Sep c Y := by
  constructor
  · exact fun h => ⟨hY, fun i j k => (le_dist_iff h0 h1 (hY i) (hY j)).mp (h.trans (least_le Y k))⟩
  · intro h
    obtain ⟨i, j, k, e⟩ := least_attained Y hab
    rw [e]
    exact (le_dist_iff h0 h1 (hY i) (hY j)).mpr (h.2 i j k)

/-- If all inner products are at most `c` and one of them is `c`, the least distance is `arccos c`. -/
theorem least_eq {c : ℝ} {X : Fin N → V} (hX : Sep c X) {a b : Fin N} (hab : a ≠ b) (e : ⟪X a, X b⟫ = c) : least X = Real.arccos c := by
  obtain ⟨h0, h1⟩ := e ▸ inner_mem (hX.1 a) (hX.1 b)
  refine le_antisymm ?_ ((le_least_iff h0 h1 hX.1 hab).mpr hX)
  have := least_le X hab
  rwa [(dist_eq_iff h0 h1 (hX.1 a) (hX.1 b)).mpr e] at this

/-- Congruent configurations have the same least distance. -/
theorem least_congruent {Y Z : Fin N → V} (h : Congruent Y Z) : least Y = least Z := by
  obtain ⟨U, σ, h⟩ := h
  unfold Tammes.LeastDistance.least
  congr 1
  ext d
  constructor
  · rintro ⟨i, j, k, rfl⟩
    exact ⟨σ i, σ j, σ.injective.ne k, by unfold dist; rw [h, h, U.inner_map_map]⟩
  · rintro ⟨i, j, k, rfl⟩
    exact ⟨σ.symm i, σ.symm j, σ.symm.injective.ne k, by unfold dist; rw [h, h, U.inner_map_map, σ.apply_symm_apply, σ.apply_symm_apply]⟩

/-- **The greatest least distance.** Suppose that `arccos c` is the least distance of `X`, and that `Good Y` holds for every configuration `Y`
whose inner products are at most `c`, and only for configurations with the same least distance. Then no configuration has a greater least
distance, and `Good` describes those with the same least distance. -/
theorem greatest {c : ℝ} (h0 : -1 ≤ c) (h1 : c ≤ 1) {X : Fin N → V} (e : least X = Real.arccos c) {Good : (Fin N → V) → Prop}
    (good : ∀ Y, Sep c Y → Good Y) (same : ∀ Y, OnSphere Y → Good Y → least Y = least X) {a b : Fin N} (hab : a ≠ b) {Y : Fin N → V} (hY : OnSphere Y) :
    least Y ≤ least X ∧ (least Y = least X ↔ Good Y) := by
  have key : least X ≤ least Y → Good Y := fun h => good Y ((le_least_iff h0 h1 hY hab).mp (e ▸ h))
  refine ⟨?_, fun h => key h.ge, same Y hY⟩
  by_contra k
  exact k (same Y hY (key (not_le.mp k).le)).le

/-! ## The list of the pairs at the least distance -/

/-- the inner product of two points of the table, unit `10⁻²⁴` -/
def tableInner (T : Fin N → Fin 3 → ℤ) (i j : Fin N) : ℤ := T i 0 * T j 0 + T i 1 * T j 1 + T i 2 * T j 2

theorem inner_near {T : Fin N → Fin 3 → ℤ} {X : Fin N → V} (hX : OnSphere X) (h : ∀ i m, |X i m - (T i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) (i j : Fin N) :
    |⟪X i, X j⟫ - (tableInner T i j : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 10 := by
  have co : ∀ i m, |X i m| ≤ 1 := fun i m => by rw [← hX i]; exact PiLp.norm_apply_le (X i) m
  have e : ⟪X i, X j⟫ = X i 0 * X j 0 + X i 1 * X j 1 + X i 2 * X j 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have one : ∀ m, |X i m * X j m - ((T i m : ℝ) / 10 ^ 12) * ((T j m : ℝ) / 10 ^ 12)| ≤ 3 / 10 ^ 11 := fun m => by
    have a' := h i m; have b' := h j m; have a := abs_lt.mp a'; have b := abs_lt.mp b'; have c := abs_le.mp (co i m); have d := abs_le.mp (co j m)
    generalize (T i m : ℝ) / 10 ^ 12 = s at *; generalize (T j m : ℝ) / 10 ^ 12 = t at *
    have e : X i m * X j m - s * t = (X i m - s) * X j m + s * (X j m - t) := by ring
    have p : |(X i m - s) * X j m| ≤ 1 / 10 ^ 11 * 1 := by
      rw [abs_mul]; exact mul_le_mul a'.le (co j m) (abs_nonneg _) (by norm_num)
    have q : |s * (X j m - t)| ≤ 2 * (1 / 10 ^ 11) := by
      rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) b'.le (abs_nonneg _) (by norm_num)
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith
  have x := abs_le.mp (one 0); have y := abs_le.mp (one 1); have z := abs_le.mp (one 2)
  have r : (tableInner T i j : ℝ) / 10 ^ 24 = (T i 0 : ℝ) / 10 ^ 12 * ((T j 0 : ℝ) / 10 ^ 12) + (T i 1 : ℝ) / 10 ^ 12 * ((T j 1 : ℝ) / 10 ^ 12) +
      (T i 2 : ℝ) / 10 ^ 12 * ((T j 2 : ℝ) / 10 ^ 12) := by unfold tableInner; push_cast; ring
  rw [e, r]
  refine abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The list of the pairs with inner product `c`.** Let `L` be a list of pairs `i < j` whose length is the number of the pairs with inner
product `c`, and let all other pairs have an inner product below `a - 10⁻¹⁰` in the table, `a ≤ c`. Then the pairs of `L` are exactly the
pairs with inner product `c`. -/
theorem mem_list_of_card {T : Fin N → Fin 3 → ℤ} {X : Fin N → V} (hX : OnSphere X) (h : ∀ i m, |X i m - (T i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) {c : ℝ} {a : ℤ}
    (hc : (a : ℝ) / 10 ^ 15 ≤ c) {L : List (Fin N × Fin N)} (card : {p : Fin N × Fin N | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = L.length)
    (far : ∀ i j, i < j → (i, j) ∉ L → tableInner T i j + 10 ^ 14 < a * 10 ^ 9) {i j : Fin N} (hij : i < j) : ⟪X i, X j⟫ = c ↔ (i, j) ∈ L := by
  have sub : {p : Fin N × Fin N | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c} ⊆ (L.toFinset : Set (Fin N × Fin N)) := by
    rintro ⟨i, j⟩ ⟨k, e⟩
    simp only [List.coe_toFinset, Set.mem_ofPred_eq]
    by_contra l
    have f : ((tableInner T i j + 10 ^ 14 : ℤ) : ℝ) < ((a * 10 ^ 9 : ℤ) : ℝ) := Int.cast_lt.mpr (far i j k l)
    push_cast at f
    have g := (abs_le.mp (inner_near hX h i j)).2
    simp only at e
    rw [e] at g
    have : (tableInner T i j : ℝ) / 10 ^ 24 + 1 / 10 ^ 10 < (a : ℝ) / 10 ^ 15 := by
      rw [div_add_div _ _ (by norm_num) (by norm_num), div_lt_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    linarith
  have eq := Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_coe_finset, card]; exact L.toFinset_card_le) (Finset.finite_toSet _)
  have := Set.ext_iff.mp eq (i, j)
  simp only [Set.mem_ofPred_eq, List.coe_toFinset] at this
  exact ⟨fun e => this.mp ⟨hij, e⟩, fun e => (this.mpr e).2⟩

/-! ## Moving one point -/

/-- If a point is moved by at most `ε`, its inner product with a unit vector grows by at most `ε`. -/
theorem inner_moved {x y z : V} (hz : ‖z‖ = 1) {ε : ℝ} (h : ‖y - x‖ ≤ ε) : ⟪y, z⟫ ≤ ⟪x, z⟫ + ε := by
  have k := real_inner_le_norm (y - x) z
  rw [inner_sub_left, hz, mul_one] at k
  linarith

/-- An inner product in the table that is smaller than `a` by more than `m` (unit `10⁻²⁴`) gives an inner product of the points that is
smaller than `c` by at least `m`. -/
theorem room_of_table {T : Fin N → Fin 3 → ℤ} {X : Fin N → V} (hX : OnSphere X) (h : ∀ i m, |X i m - (T i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) {c : ℝ} {a : ℤ}
    (hc : (a : ℝ) / 10 ^ 15 ≤ c) {i j : Fin N} {m : ℤ} (t : tableInner T i j + 10 ^ 14 + m ≤ a * 10 ^ 9) : ⟪X i, X j⟫ + (m : ℝ) / 10 ^ 24 ≤ c := by
  have g := (abs_le.mp (inner_near hX h i j)).2
  have f : ((tableInner T i j + 10 ^ 14 + m : ℤ) : ℝ) ≤ ((a * 10 ^ 9 : ℤ) : ℝ) := Int.cast_le.mpr t
  push_cast at f
  have : (tableInner T i j : ℝ) / 10 ^ 24 + 1 / 10 ^ 10 + (m : ℝ) / 10 ^ 24 ≤ (a : ℝ) / 10 ^ 15 := by
    have e : (tableInner T i j : ℝ) / 10 ^ 24 + 1 / 10 ^ 10 + (m : ℝ) / 10 ^ 24 = ((tableInner T i j : ℝ) + 10 ^ 14 + m) / 10 ^ 24 := by ring
    rw [e, div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
  linarith

theorem congruent_refl (Y : Fin N → V) : Congruent Y Y := ⟨LinearIsometryEquiv.refl ℝ V, 1, fun _ => rfl⟩

/-! ## The angle in degrees -/

/-- the first ten terms of the cosine series -/
def cosSum (x : ℝ) : ℝ := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 +
  x ^ 16 / 20922789888000 - x ^ 18 / 6402373705728000

theorem cos_near {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |Real.cos x - cosSum x| ≤ 1 / 10 ^ 17 := by
  have n : ‖(x * Complex.I : ℂ)‖ ≤ 1 := by simp [abs_of_nonneg h0, h1]
  have b := Complex.exp_bound n (n := 20) (by norm_num)
  have s : (∑ m ∈ Finset.range 20, (x * Complex.I : ℂ) ^ m / m.factorial).re = cosSum x := by
    have I4 : (Complex.I : ℂ) ^ 4 = 1 := Complex.I_pow_four
    have p : ∀ k : ℕ, ((x * Complex.I : ℂ) ^ k) = ((x ^ k : ℝ) : ℂ) * Complex.I ^ (k % 4) := fun k => by
      rw [mul_pow, Complex.ofReal_pow, ← Complex.I_pow_eq_pow_mod]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, p, Complex.add_re, zero_add]
    norm_num [Nat.factorial, pow_succ, Complex.div_re, Complex.normSq]
    unfold cosSum
    ring
  have r : |Real.cos x - cosSum x| ≤ ‖Complex.exp (x * Complex.I) - ∑ m ∈ Finset.range 20, (x * Complex.I : ℂ) ^ m / m.factorial‖ := by
    refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, s, Complex.exp_ofReal_mul_I_re]
  refine (r.trans b).trans ?_
  refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) n)).trans ?_
  norm_num [Nat.factorial]

/-- **Decimals of the angle in degrees.** `d₁ < arccos c < d₂` in degrees, if `d₁` and `d₂` are at most as large and as small as the angles `r₁`,
`r₂` (in radians), and the first terms of the cosine series separate `cos r₁`, `c` and `cos r₂`. -/
theorem degrees_between {c a b d₁ d₂ r₁ r₂ : ℝ} (ha : a ≤ c) (hb : c ≤ b) (hd : 0 ≤ d₁) (h0 : 0 ≤ r₁) (h1 : r₁ ≤ 1) (h0' : 0 ≤ r₂) (h1' : r₂ ≤ 1)
    (e₁ : d₁ * 3.14159265358979323847 / 180 ≤ r₁) (e₂ : r₂ ≤ d₂ * 3.14159265358979323846 / 180)
    (c₁ : b + 1 / 10 ^ 17 < cosSum r₁) (c₂ : cosSum r₂ + 1 / 10 ^ 17 < a) :
    d₁ < Real.arccos c * 180 / Real.pi ∧ Real.arccos c * 180 / Real.pi < d₂ := by
  have p1 := Real.pi_gt_d20; have p2 := Real.pi_lt_d20
  have pp : 0 < Real.pi := Real.pi_pos
  have x := (abs_le.mp (cos_near h0 h1)).1; have y := (abs_le.mp (cos_near h0' h1')).2
  have u : r₁ < Real.arccos c := by
    rw [← Real.arccos_cos h0 (by linarith)]
    exact Real.arccos_lt_arccos (by have := Real.neg_one_le_cos r₂; linarith) (by linarith) (Real.cos_le_one _)
  have v : Real.arccos c < r₂ := by
    rw [← Real.arccos_cos h0' (by linarith)]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) (by linarith) (by have := Real.cos_le_one r₁; linarith)
  have hd' : 0 ≤ d₂ := by
    by_contra k
    have : d₂ * 3.14159265358979323846 / 180 < 0 := by have := not_le.mp k; linarith
    linarith
  constructor
  · rw [lt_div_iff₀ pp]
    have : d₁ * Real.pi ≤ d₁ * 3.14159265358979323847 := mul_le_mul_of_nonneg_left p2.le hd
    linarith
  · rw [div_lt_iff₀ pp]
    have : d₂ * 3.14159265358979323846 ≤ d₂ * Real.pi := mul_le_mul_of_nonneg_left p1.le hd'
    linarith

end Tammes.LeastDistance
end
