import Tammes.MainEnds
import Tammes.MainTree

/-! # A box inside an excluded box is excluded

Some leaves of a tree of boxes lie inside a larger box that another theorem excludes. `subB n X Z` compares the first `n` fields of the two boxes: every interval of `X` lies in the interval of `Z`. -/

namespace Tammes.CertK
open FaceK (force and2)
/-- the interval `f` lies in the interval `g`; the upper end 3072 stands for "no bound" -/
noncomputable def subF (f g : Nat) : Bool :=
  and2 (Nat.ble (Nat.mod g 4096) (Nat.mod f 4096))
    (Bool.rec (motive := fun _ => Bool) (and2 (Nat.ble (Nat.div f 4096) (Nat.div g 4096)) (Nat.blt (Nat.div f 4096) 3072)) true (Nat.beq (Nat.div g 4096) 3072))
/-- the first `n` fields of `X` lie in those of `Z` -/
noncomputable def subB (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) (fun _ ih X Z =>
    and2 (subF (Nat.mod X 16777216) (Nat.mod Z 16777216)) (force (Nat.shiftRight X 24) fun X => force (Nat.shiftRight Z 24) fun Z => ih X Z)) n

theorem subF_sound {f g : ℕ} (h : subF f g = true) {x : ℝ} (hx : InF f x) : InF g x := by
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  have h1 : g % 4096 ≤ f % 4096 := Nat.le_of_ble_eq_true h1
  refine ⟨le_trans (by exact_mod_cast h1) hx.1, ?_⟩
  cases e : Nat.beq (Nat.div g 4096) 3072 with
  | true => exact Or.inl (Nat.eq_of_beq_eq_true e)
  | false =>
    rw [e] at h2
    obtain ⟨h3, h4⟩ := and2_iff.mp h2
    have h3 : f / 4096 ≤ g / 4096 := Nat.le_of_ble_eq_true h3
    have h4 : f / 4096 < 3072 := Nat.le_of_ble_eq_true h4
    rcases hx.2 with k | k
    · omega
    · exact Or.inr (le_trans k (by exact_mod_cast h3))

theorem subB_fld : ∀ (n X Z : ℕ), subB n X Z = true → ∀ i < n, subF (fld X i) (fld Z i) = true := by
  intro n
  induction n with
  | zero => intro X Z _ i hi; omega
  | succ n ih =>
    intro X Z h i hi
    have h : and2 (subF (Nat.mod X 16777216) (Nat.mod Z 16777216)) (force (Nat.shiftRight X 24) fun X => force (Nat.shiftRight Z 24) fun Z => subB n X Z) = true := h
    simp -implicitDefEqProofs only [force_id] at h
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    cases i with
    | zero => exact h1
    | succ i =>
      have k := ih _ _ h2 i (by omega)
      have e : ∀ W : ℕ, fld (Nat.shiftRight W 24) i = fld W (i + 1) := fun W => by
        show (W >>> 24) >>> (24 * i) % 16777216 = W >>> (24 * (i + 1)) % 16777216
        rw [← Nat.shiftRight_add, show 24 + 24 * i = 24 * (i + 1) by ring]
      rwa [e, e] at k

variable {N : ℕ} {c0 : ℝ}
theorem ix_le {u v : ℕ} (hu : u < N) (hv : v < N) : ix u v < N * (N - 1) / 2 + 1 := by
  have key : ∀ a b : ℕ, b ≤ a → a < N → a * (a - 1) / 2 + b < N * (N - 1) / 2 + 1 := by
    intro a b hb ha
    obtain ⟨M, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    have h1 : a * (a - 1) / 2 + a = (a + 1) * a / 2 := by
      cases a with
      | zero => rfl
      | succ a => rw [Nat.add_sub_cancel, show (a + 1 + 1) * (a + 1) = (a + 1) * a + (a + 1) * 2 by ring, Nat.add_mul_div_right _ _ (by norm_num)]
    have h2 : (a + 1) * a / 2 ≤ (M + 1) * M / 2 := Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    rw [Nat.add_sub_cancel]
    omega
  unfold ix
  cases e : Nat.blt u v with
  | true => exact key v u (le_of_lt (by simpa using e)) hv
  | false => exact key u v (Nat.le_of_not_lt fun h => by rw [show Nat.blt u v = true from Nat.ble_eq_true_of_le h] at e; cases e) hu

/-- a configuration in a box is in every larger box -/
theorem Rz.of_sub {t : List (Triple N)} {X Z n : ℕ} (hn : N * (N - 1) / 2 + 1 ≤ n) (h : subB n X Z = true) {Y : Fin N → V} {σ : Equiv.Perm (Fin N)} (k : Rz c0 t X Y σ) : Rz c0 t Z Y σ := by
  obtain ⟨T, R, g, r, M, S, hX⟩ := k
  refine ⟨T, R, g, r, M, S, inX_iff.mpr fun u v he => ?_⟩
  exact subF_sound (subB_fld n X Z h _ (lt_of_lt_of_le (ix_le u.isLt v.isLt) hn)) (inX_iff.mp hX u v he)
/-- a box inside one of the boxes that are left -/
theorem Into.of_sub {t : List (Triple N)} {X Z n : ℕ} {Xs : List ℕ} (hZ : Z ∈ Xs) (hn : N * (N - 1) / 2 + 1 ≤ n) (h : subB n X Z = true) : Into c0 t X Xs := fun _ σ _ k => ⟨Z, hZ, σ, k.of_sub hn h⟩
end Tammes.CertK
#print axioms Tammes.CertK.Into.of_sub
