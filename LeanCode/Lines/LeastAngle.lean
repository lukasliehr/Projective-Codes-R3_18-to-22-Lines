import Lines.Model
import Tammes.LeastDistance

/-!
# From inner products to the least angle between lines

The proofs of this repository work with inner products: `SepL c X` says that `X 0, …, X (n - 1)` are unit vectors with `|⟪X i, X j⟫| ≤ c` for
`i ≠ j`. The main theorems are stated with the angles `arccos |⟪X i, X j⟫|` between the lines through these vectors. This module contains the
translation, for every number `n` of lines:

* `le_least_iff`: `|⟪X i, X j⟫| ≤ c` for all `i ≠ j` if and only if the least angle is at least `arccos c`;
* `least_eq`: if in addition the value `c` occurs, the least angle is equal to `arccos c`;
* `least_congruent`: congruent families of lines have the same least angle;
* `greatest`: the lines with the greatest least angle;
* `mem_list_of_card`: a list of pairs that contains all pairs with `|⟪X i, X j⟫| = c`, and has the right length, contains no other pair.
-/

noncomputable section
namespace Lines.LeastAngle
open Tammes
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- the angle between the lines through the unit vectors `x` and `y`, in radians -/
def angle (x y : V) : ℝ := Real.arccos |inner ℝ x y|

/-- the least angle between two different lines of `Y` -/
def least (Y : Fin n → V) : ℝ := sInf {d | ∃ i j, i ≠ j ∧ d = angle (Y i) (Y j)}

theorem abs_mem {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : -1 ≤ |⟪x, y⟫| ∧ |⟪x, y⟫| ≤ 1 := by
  have h := abs_real_inner_le_norm x y
  rw [hx, hy, one_mul] at h
  exact ⟨by linarith [abs_nonneg ⟪x, y⟫], h⟩

theorem finite_angle (Y : Fin n → V) : {d | ∃ i j, i ≠ j ∧ d = angle (Y i) (Y j)}.Finite :=
  (Set.finite_range fun p : Fin n × Fin n => angle (Y p.1) (Y p.2)).subset fun _ ⟨i, j, _, h⟩ => ⟨(i, j), h.symm⟩

/-- the least angle is at most every angle -/
theorem least_le (Y : Fin n → V) {i j : Fin n} (h : i ≠ j) : least Y ≤ angle (Y i) (Y j) :=
  csInf_le (finite_angle Y).bddBelow ⟨i, j, h, rfl⟩

/-- the least angle is the angle of some pair -/
theorem least_attained (Y : Fin n → V) {a b : Fin n} (h : a ≠ b) : ∃ i j, i ≠ j ∧ least Y = angle (Y i) (Y j) :=
  Set.Nonempty.csInf_mem (s := {d | ∃ i j, i ≠ j ∧ d = angle (Y i) (Y j)}) ⟨angle (Y a) (Y b), a, b, h, rfl⟩ (finite_angle Y)

/-- `angle x y ≥ arccos c` means `|⟪x, y⟫| ≤ c` -/
theorem le_angle_iff {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : Real.arccos c ≤ angle x y ↔ |⟪x, y⟫| ≤ c := by
  constructor
  · intro h
    by_contra k
    exact absurd h (not_le.mpr (Real.strictAntiOn_arccos ⟨by linarith, h1⟩ (abs_mem hx hy) (not_le.mp k)))
  · exact fun h => Real.arccos_le_arccos h

theorem angle_eq_iff {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : angle x y = Real.arccos c ↔ |⟪x, y⟫| = c :=
  ⟨fun h => Real.arccos_injOn (abs_mem hx hy) ⟨by linarith, h1⟩ h, fun h => by unfold angle; rw [h]⟩

/-- The least angle is at least `arccos c` if and only if `|⟪Y i, Y j⟫| ≤ c` for all `i ≠ j`. -/
theorem le_least_iff {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {Y : Fin n → V} (hY : OnSphere Y) {a b : Fin n} (hab : a ≠ b) :
    Real.arccos c ≤ least Y ↔ SepL c Y := by
  constructor
  · exact fun h => ⟨hY, fun i j k => (le_angle_iff h0 h1 (hY i) (hY j)).mp (h.trans (least_le Y k))⟩
  · intro h
    obtain ⟨i, j, k, e⟩ := least_attained Y hab
    rw [e]
    exact (le_angle_iff h0 h1 (hY i) (hY j)).mpr (h.2 i j k)

/-- If `|⟪X i, X j⟫| ≤ c` for all `i ≠ j`, with equality for some pair, the least angle is `arccos c`. -/
theorem least_eq {c : ℝ} {X : Fin n → V} (hX : SepL c X) {a b : Fin n} (hab : a ≠ b) (e : |⟪X a, X b⟫| = c) : least X = Real.arccos c := by
  have h0 : 0 ≤ c := e ▸ abs_nonneg _
  have h1 : c ≤ 1 := e ▸ (abs_mem (hX.1 a) (hX.1 b)).2
  refine le_antisymm ?_ ((le_least_iff h0 h1 hX.1 hab).mpr hX)
  have := least_le X hab
  rwa [(angle_eq_iff h0 h1 (hX.1 a) (hX.1 b)).mpr e] at this

/-- Congruent families of lines have the same least angle. -/
theorem least_congruent {Y Z : Fin n → V} (h : CongruentL Y Z) : least Y = least Z := by
  obtain ⟨U, σ, ε, u, h⟩ := h
  have one : ∀ i, |ε i| = 1 := fun i => by rcases u i with q | q <;> simp [q]
  have key : ∀ i j, angle (Y i) (Y j) = angle (Z (σ i)) (Z (σ j)) := fun i j => by
    unfold angle
    rw [h, h, real_inner_smul_left, real_inner_smul_right, U.inner_map_map, abs_mul, abs_mul, one, one, one_mul, one_mul]
  unfold least
  congr 1
  ext d
  constructor
  · rintro ⟨i, j, k, rfl⟩
    exact ⟨σ i, σ j, σ.injective.ne k, key i j⟩
  · rintro ⟨i, j, k, rfl⟩
    exact ⟨σ.symm i, σ.symm j, σ.symm.injective.ne k, by rw [key, σ.apply_symm_apply, σ.apply_symm_apply]⟩

/-- **The greatest least angle.** Suppose that `X` has the least angle `arccos c`, and that all `n` lines `Y` with `|⟪Y i, Y j⟫| ≤ c` for `i ≠ j` are
congruent to `X`. Then no `n` lines have a greater least angle, and the lines with the same least angle are exactly those that are congruent to `X`. -/
theorem greatest {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {X : Fin n → V} (e : least X = Real.arccos c) (unique : ∀ Y, SepL c Y → CongruentL Y X)
    {a b : Fin n} (hab : a ≠ b) {Y : Fin n → V} (hY : OnSphere Y) : least Y ≤ least X ∧ (least Y = least X ↔ CongruentL Y X) := by
  have key : least X ≤ least Y → CongruentL Y X := fun h => unique Y ((le_least_iff h0 h1 hY hab).mp (e ▸ h))
  refine ⟨?_, fun h => key h.ge, least_congruent⟩
  by_contra k
  exact k (least_congruent (key (not_le.mp k).le)).le

/-- the inner products from a table of coordinates -/
theorem inner_near {T : Fin N → Fin 3 → ℤ} {X : Fin N → V} (hX : OnSphere X) (h : ∀ i m, |X i m - (T i m : ℝ) / 10 ^ 12| ≤ 1 / 10 ^ 11) (i j : Fin N) :
    |⟪X i, X j⟫ - (Tammes.LeastDistance.tableInner T i j : ℝ) / 10 ^ 24| ≤ 1 / 10 ^ 10 := by
  have co : ∀ i m, |X i m| ≤ 1 := fun i m => by rw [← hX i]; exact PiLp.norm_apply_le (X i) m
  have e : ⟪X i, X j⟫ = X i 0 * X j 0 + X i 1 * X j 1 + X i 2 * X j 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have one : ∀ m, |X i m * X j m - ((T i m : ℝ) / 10 ^ 12) * ((T j m : ℝ) / 10 ^ 12)| ≤ 3 / 10 ^ 11 := fun m => by
    have a' := h i m; have b' := h j m; have a := abs_le.mp a'; have b := abs_le.mp b'; have c := abs_le.mp (co i m); have d := abs_le.mp (co j m)
    generalize (T i m : ℝ) / 10 ^ 12 = s at *; generalize (T j m : ℝ) / 10 ^ 12 = t at *
    have e : X i m * X j m - s * t = (X i m - s) * X j m + s * (X j m - t) := by ring
    have p : |(X i m - s) * X j m| ≤ 1 / 10 ^ 11 * 1 := by
      rw [abs_mul]; exact mul_le_mul a' (co j m) (abs_nonneg _) (by norm_num)
    have q : |s * (X j m - t)| ≤ 2 * (1 / 10 ^ 11) := by
      rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) b' (abs_nonneg _) (by norm_num)
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith
  have x := abs_le.mp (one 0); have y := abs_le.mp (one 1); have z := abs_le.mp (one 2)
  have r : (Tammes.LeastDistance.tableInner T i j : ℝ) / 10 ^ 24 = (T i 0 : ℝ) / 10 ^ 12 * ((T j 0 : ℝ) / 10 ^ 12) + (T i 1 : ℝ) / 10 ^ 12 * ((T j 1 : ℝ) / 10 ^ 12) +
      (T i 2 : ℝ) / 10 ^ 12 * ((T j 2 : ℝ) / 10 ^ 12) := by unfold Tammes.LeastDistance.tableInner; push_cast; ring
  rw [e, r]
  refine abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The list of the pairs at the least angle.** The coordinates of `X` are those of the table `T` (unit `10⁻¹²`) up to `10⁻¹¹`. Let `L` be a list of pairs `i < j` whose
length is the number of the pairs with `|⟪X i, X j⟫| = c`, and let `|⟪X i, X j⟫|` be smaller than `a - 10⁻¹⁰` in the table for all other pairs, `a ≤ c`. Then the pairs of `L`
are exactly the pairs with `|⟪X i, X j⟫| = c`. -/
theorem mem_list_of_card {T : Fin n → Fin 3 → ℤ} {X : Fin n → V} (hX : OnSphere X) (h : ∀ i m, |X i m - (T i m : ℝ) / 10 ^ 12| ≤ 1 / 10 ^ 11) {c : ℝ} {a : ℤ}
    (hc : (a : ℝ) / 10 ^ 15 ≤ c) {L : List (Fin n × Fin n)} (card : {p : Fin n × Fin n | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = L.length)
    (far : ∀ i j, i < j → (i, j) ∉ L → |Tammes.LeastDistance.tableInner T i j| + 10 ^ 14 < a * 10 ^ 9) {i j : Fin n} (hij : i < j) :
    |⟪X i, X j⟫| = c ↔ (i, j) ∈ L := by
  have sub : {p : Fin n × Fin n | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c} ⊆ (L.toFinset : Set (Fin n × Fin n)) := by
    rintro ⟨i, j⟩ ⟨k, e⟩
    simp only [List.coe_toFinset, Set.mem_ofPred_eq]
    by_contra l
    have f : ((|Tammes.LeastDistance.tableInner T i j| + 10 ^ 14 : ℤ) : ℝ) < ((a * 10 ^ 9 : ℤ) : ℝ) := Int.cast_lt.mpr (far i j k l)
    push_cast at f
    have g := (abs_sub_abs_le_abs_sub _ _).trans (inner_near hX h i j)
    simp only at e
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 24)] at g
    have : |(Tammes.LeastDistance.tableInner T i j : ℝ)| / 10 ^ 24 + 1 / 10 ^ 10 < (a : ℝ) / 10 ^ 15 := by
      rw [div_add_div _ _ (by norm_num) (by norm_num), div_lt_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    linarith
  have eq := Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_coe_finset, card]; exact L.toFinset_card_le) (Finset.finite_toSet _)
  have := Set.ext_iff.mp eq (i, j)
  simp only [Set.mem_ofPred_eq, List.coe_toFinset] at this
  exact ⟨fun e => this.mp ⟨hij, e⟩, fun e => (this.mpr e).2⟩

end Lines.LeastAngle
end
