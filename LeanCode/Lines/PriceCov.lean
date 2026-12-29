import Lines.PriceDeg

/-! # The check of all lists of degrees, a faster form

`cover_fast` has the same conclusion as `cover_cut`; the check tries the inequalities first and compares lists with `Nat.beq` only when no inequality cuts. The inequalities are given as numerals (`Ts`). -/

noncomputable section
open Finset Tammes Tammes.Hull27 Tammes.Wide Tammes.CertK Lines
namespace Lines.Price
variable {c0 : ℝ}

def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => Bool.rec false (eqL s t) (Nat.beq a b)
  | _, _ => false

theorem eqL_ok : ∀ s t : List ℕ, eqL s t = true → s = t
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqL] at h
  | _ :: _, [], h => by simp [eqL] at h
  | a :: s, b :: t, h => by
    unfold eqL at h
    cases e : Nat.beq a b with
    | false => rw [e] at h; exact absurd h Bool.false_ne_true
    | true => rw [e] at h; rw [Nat.eq_of_beq_eq_true e, eqL_ok s t h]

/-- one inequality as positive and negative parts: `Σ p l > Σ m l` -/
def dotN : List (ℕ × ℕ) → List ℕ → ℕ → ℕ → Bool
  | (p, m) :: s, b :: l, x, y => dotN s l (Nat.add x (Nat.mul p b)) (Nat.add y (Nat.mul m b))
  | _, _, x, y => Nat.blt y x

theorem dotN_ok : ∀ (t : List (ℕ × ℕ)) (l : List ℕ) (x y : ℕ), dotN t l x y = true → (y : ℤ) < x + dot (t.map fun a => (a.1 : ℤ) - a.2) l
  | [], l, x, y, h => by have := Nat.blt_eq.mp (by simpa [dotN] using h); simp only [List.map_nil, dot]; omega
  | _ :: _, [], x, y, h => by have := Nat.blt_eq.mp (by simpa [dotN] using h); simp only [List.map_cons, dot]; omega
  | (p, m) :: s, b :: l, x, y, h => by
    have := dotN_ok s l _ _ (by simpa only [dotN] using h)
    simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at this
    simp only [List.map_cons, dot]; linarith

def listF (L : List (List ℕ)) (Ts : List (List (ℕ × ℕ))) (l : List ℕ) : Bool := Bool.rec (L.any (eqL l)) true (Ts.any fun t => dotN t l 0 0)

theorem cover_fast {n N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {Y : Fin N → Tammes.V} {R g : Fin N → Fin N → ℝ} (h : N = n + n) (M : IsHullA τ T c0 Y R g) {lo k : ℕ}
    (reg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card < lo + k) {L : List (List ℕ)} {Ts : List (List (ℕ × ℕ))} (C : ∀ t ∈ Ts, Cut T lo (t.map fun a => (a.1 : ℤ) - a.2))
    (ok : allQ (listF L Ts) k lo n (6 * n - 6) [] = true) : ∃ l ∈ L, Deg T lo l := by
  obtain ⟨l, a, D⟩ := cover_of h M reg ok
  unfold listF at a
  cases e : Ts.any fun t => dotN t l 0 0 with
  | false =>
    rw [e] at a
    obtain ⟨t, ht, b⟩ := List.any_eq_true.mp a
    exact ⟨t, ht, eqL_ok _ _ b ▸ D⟩
  | true =>
    obtain ⟨t, ht, b⟩ := List.any_eq_true.mp e
    have x := dotN_ok t l 0 0 b
    have y := D.cut (C t ht)
    simp only [Nat.cast_zero, zero_add] at x
    omega

end Lines.Price
end
#print axioms Lines.Price.cover_fast
