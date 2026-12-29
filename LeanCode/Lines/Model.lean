import Tammes.Main

/-! # Optimal line packings in three dimensions: definitions for every number `n` of lines

A line is given by a unit vector, either sign. `SepL c X`: the `n` lines `X` have pairwise coherence `|⟪X i, X j⟫| ≤ c`, that is, pairwise angles at least `arccos c`.
`lift X` are the `N = 2 n` points `X, -X` of the sphere; `tau` exchanges `k` and `k + n`. Everything behind the hull is stated for `N` points `Y` with a fixed-point-free
involution `τ` with `Y (τ k) = - Y k` (`Anti τ Y`), so that the library `Tammes` (points on the sphere) applies directly. -/

namespace Lines
open Tammes Hull27
open scoped RealInnerProductSpace

variable {n N : ℕ}

def SepL (c : ℝ) (X : Fin n → V) : Prop := OnSphere X ∧ ∀ i j, i ≠ j → |⟪X i, X j⟫| ≤ c

/-- equal up to an orthogonal transformation, a permutation of the lines and the choice of the signs -/
def CongruentL (Y X : Fin n → V) : Prop :=
  ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • R (X (σ i))

theorem SepL.mono {c d : ℝ} {X : Fin n → V} (h : SepL c X) (hcd : c ≤ d) : SepL d X := ⟨h.1, fun i j hij => (h.2 i j hij).trans hcd⟩

/-- the points `X, -X` -/
def lift (h : N = n + n) (X : Fin n → V) (k : Fin N) : V := if q : k.1 < n then X ⟨k, q⟩ else -X ⟨k - n, by omega⟩

/-- the antipode of a label, as a function -/
def flipLabel (h : N = n + n) (k : Fin N) : Fin N := if q : k.1 < n then ⟨k + n, by omega⟩ else ⟨k - n, by omega⟩

theorem flipLabel_val (h : N = n + n) (k : Fin N) : (flipLabel h k).1 = if k.1 < n then k.1 + n else k.1 - n := by
  unfold flipLabel; split <;> rfl

theorem flipLabel_flipLabel (h : N = n + n) (k : Fin N) : flipLabel h (flipLabel h k) = k := by
  apply Fin.ext
  have := k.2
  rw [flipLabel_val, flipLabel_val]
  split_ifs <;> omega

/-- the antipode of a label -/
def tau (h : N = n + n) : Equiv.Perm (Fin N) := ⟨flipLabel h, flipLabel h, flipLabel_flipLabel h, flipLabel_flipLabel h⟩

theorem tau_val (h : N = n + n) (k : Fin N) : (tau h k).1 = if k.1 < n then k.1 + n else k.1 - n := flipLabel_val h k

/-- `Y` is a set of antipodal pairs, `τ` exchanges the points of a pair -/
structure Anti (τ : Equiv.Perm (Fin N)) (Y : Fin N → V) : Prop where
  neg : ∀ k, Y (τ k) = -Y k
  inv : ∀ k, τ (τ k) = k
  ne : ∀ k, τ k ≠ k

theorem lift_anti (h : N = n + n) (X : Fin n → V) : Anti (tau h) (lift h X) where
  neg k := by
    have v := tau_val h k
    have kN := k.2
    by_cases q : k.1 < n
    · rw [if_pos q] at v
      have : ¬ (tau h k).1 < n := by omega
      simp only [lift, q, this, dif_pos, dif_neg, not_false_eq_true]
      congr 2; apply Fin.ext; show (tau h k).1 - n = k.1; omega
    · rw [if_neg q] at v
      have : (tau h k).1 < n := by omega
      simp only [lift, q, this, dif_pos, dif_neg, not_false_eq_true, neg_neg]
      congr 1; apply Fin.ext; exact v
  inv k := flipLabel_flipLabel h k
  ne k e := by
    have v := tau_val h k
    have kN := k.2
    rw [e] at v
    split_ifs at v <;> omega

theorem lift_sphere (h : N = n + n) {X : Fin n → V} (s : OnSphere X) : OnSphere (lift h X) := fun k => by
  unfold lift; split
  · exact s _
  · rw [norm_neg]; exact s _

theorem SepL.lift (h : N = n + n) {c : ℝ} (hc : -1 ≤ c) {X : Fin n → V} (s : SepL c X) : Sep c (lift h X) := by
  refine ⟨lift_sphere h s.1, fun k l ne => ?_⟩
  have key : ∀ i j : Fin n, i ≠ j → ⟪X i, X j⟫ ≤ c ∧ -⟪X i, X j⟫ ≤ c := fun i j e => ⟨(le_abs_self _).trans (s.2 i j e), (neg_le_abs _).trans (s.2 i j e)⟩
  have self : ∀ i : Fin n, -⟪X i, X i⟫ ≤ c := fun i => by rw [real_inner_self_eq_norm_sq, s.1 i]; linarith
  unfold Lines.lift
  split <;> split <;> rename_i a b
  · exact (key _ _ fun e => ne (Fin.ext (by simpa using e))).1
  · rw [inner_neg_right]
    by_cases e : (⟨k, a⟩ : Fin n) = ⟨l - n, by omega⟩
    · rw [e]; exact self _
    · exact (key _ _ e).2
  · rw [inner_neg_left]
    by_cases e : (⟨k - n, by omega⟩ : Fin n) = ⟨l, b⟩
    · rw [e]; exact self _
    · exact (key _ _ e).2
  · rw [inner_neg_neg]
    refine (key _ _ fun e => ne (Fin.ext ?_)).1
    have := congrArg Fin.val e; simp at this; omega

/-- no `n` lines with coherence at most `c0` -/
def SNoneL (n : ℕ) (c0 : ℝ) : Prop := ∀ Z : Fin n → V, ¬ SepL c0 Z

/-- `n + 1` lines do not fit, so the points of `n` lines are saturated. -/
theorem sat_of_no_more_lines (h : N = n + n) {c : ℝ} (no : SNoneL (n + 1) c) {X : Fin n → V} (s : SepL c X) : Sat c (lift h X) := by
  intro w hw
  by_contra q
  push Not at q
  have both : ∀ i : Fin n, |⟪w, X i⟫| ≤ c := fun i => by
    have a := q ⟨i, by omega⟩
    have b := q ⟨i + n, by omega⟩
    simp only [lift, i.2, dif_pos, show ¬ (i.1 + n < n) by omega, dif_neg, not_false_eq_true, Nat.add_sub_cancel, inner_neg_right] at a b
    exact abs_le.mpr ⟨by linarith, a⟩
  refine no (Fin.cons w X) ⟨fun i => ?_, fun i j hij => ?_⟩
  · refine Fin.cases ?_ (fun k => ?_) i
    · simpa using hw
    · simpa using s.1 k
  · revert hij
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
    · intro h0; exact absurd rfl h0
    · intro _; simpa using both l
    · intro _; simpa [real_inner_comm] using both k
    · intro hkl; simpa using s.2 k l fun e => hkl (by rw [e])

/-- the triangulation is invariant under the antipodal map, which reverses the orientation -/
structure AntiMap (τ : Equiv.Perm (Fin N)) (T : Atlas N) : Prop where
  edge : ∀ {x u}, T.edge x u → T.edge (τ x) (τ u)
  turn : ∀ {x u}, T.edge x u → T.turn (τ u) (τ x) = τ (T.turn x u)

/-- **The hull of antipodal points**, with an antipodal choice of the triangles in facets with more than three vertices -/
structure IsHullA (τ : Equiv.Perm (Fin N)) (T : Atlas N) (c0 : ℝ) (Y : Fin N → V) (R g : Fin N → Fin N → ℝ) : Prop extends IsHull T c0 Y R g where
  anti : Anti τ Y
  map : AntiMap τ T
  R_anti : ∀ {x u}, T.edge x u → R (τ u) (τ x) = R x u
  g_anti : ∀ {x u}, T.edge x u → g (τ u) (τ x) = g x u

/-- the theorem about the hull -/
def HullExistsA (N : ℕ) : Prop := ∀ (c0 : ℝ) (Y : Fin N → V) (τ : Equiv.Perm (Fin N)), 0 ≤ c0 → OnSphere Y → Function.Injective Y → Sat c0 Y → Anti τ Y →
  ∃ (T : Atlas N) (R g : Fin N → Fin N → ℝ), IsHullA τ T c0 Y R g

/-- the search over antipodal triangulations; `σ` is any numbering -/
def SSearchA (c0 : ℝ) (L : List (List (Triple N))) : Prop := ∀ (Y : Fin N → V) (τ : Equiv.Perm (Fin N)) (T : Atlas N) (R g : Fin N → Fin N → ℝ),
  Sep c0 Y → IsHullA τ T c0 Y R g → ∃ l ∈ L, ∃ σ, Shows T σ l ∨ Shows T.flip σ l

/-- no antipodal points have the triangulation `l`. `Tammes.SOut` (no points at all) implies it. -/
def SOutA (c0 : ℝ) (l : List (Triple N)) : Prop := ∀ (Y : Fin N → V) (τ : Equiv.Perm (Fin N)) (T : Atlas N) (R g : Fin N → Fin N → ℝ) (σ : Equiv.Perm (Fin N)),
  Sep c0 Y → Anti τ Y → AntiMap τ T → T.Regular → Metric T c0 Y R g → ¬ Shows T σ l

theorem SOutA.of_all {c0 : ℝ} {l : List (Triple N)} (h : SOut c0 l) : SOutA c0 l := fun Y _ T R g σ s _ _ r m => h Y T R g σ s r m

end Lines
