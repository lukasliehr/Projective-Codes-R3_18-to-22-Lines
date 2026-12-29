import Lines.PriceCov
import Lines.PriceDegK
import Lines.Price18K
import Lines.Price

/-! # Degree lists for 18 to 24 lines

`Deg.trim`: degrees that do not occur are left out at the end of a list. `lists_of`: `cover_fast` for templates that are checked in modules without Mathlib (`Lines/PriceDegK.lean`), with shorter lists as the result. -/

noncomputable section
open Finset Tammes Tammes.Hull27 Tammes.Wide Tammes.CertK
namespace Lines.Price
variable {c0 : ℝ} {N : ℕ} {T : Atlas N}

theorem Deg.trim {lo : ℕ} {l : List ℕ} (k : ℕ) (D : Deg T lo (l ++ List.replicate k 0)) : Deg T lo l := by
  have len : (l ++ List.replicate k 0).length = l.length + k := by simp
  refine ⟨fun v => ⟨(D.bd v).1, ?_⟩, fun j hj => ?_⟩
  · by_contra h
    have b := D.bd v
    rw [len] at b
    have := D.num ((T.nbr v).card - lo) (by rw [len]; omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_replicate] at this
    have z : (if (T.nbr v).card - lo - l.length < k then some 0 else none : Option ℕ).getD 0 = 0 := by split_ifs <;> rfl
    rw [z, mul_zero, card_eq_zero] at this
    exact absurd (mem_filter.mpr ⟨mem_univ v, by omega⟩) (this ▸ notMem_empty v)
  · have := D.num j (by rw [len]; omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD] at this

theorem lists_of {n : ℕ} {τ : Equiv.Perm (Fin N)} {Y : Fin N → Tammes.V} {R g : Fin N → Fin N → ℝ} (h : N = n + n) (M : IsHullA τ T c0 Y R g) {lo k z : ℕ}
    (reg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card < lo + k) {L : List (List ℕ)} {Ts : List (List (ℕ × ℕ))} (C : ∀ t ∈ Ts, Cut T lo (t.map fun a => (a.1 : ℤ) - a.2))
    (ok : allQ (listF (L.map (· ++ List.replicate z 0)) Ts) k lo n (6 * n - 6) [] = true) : ∃ l ∈ L, Deg T lo l := by
  obtain ⟨l, a, D⟩ := cover_fast h M reg C ok
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp a
  exact ⟨m, hm, D.trim z⟩

theorem allK_eq (f : List ℕ → Bool) : ∀ (k d n s : ℕ) (r : List ℕ), allK f k d n s r = allQ f k d n s r
  | 0, _, _, _, _ => rfl
  | k + 1, d, n, s, r => by simp only [allK, allQ, allK_eq f k]
theorem eqK_eq : ∀ s t : List ℕ, eqK s t = eqL s t
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: s, b :: t => by simp only [eqK, eqL, eqK_eq s t]
theorem dotK_eq : ∀ (t : List (ℕ × ℕ)) (l : List ℕ) (x y : ℕ), dotK t l x y = dotN t l x y
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | (p, m) :: s, b :: l, x, y => by simp only [dotK, dotN, dotK_eq s l]
theorem listK_eq (L : List (List ℕ)) (Ts : List (List (ℕ × ℕ))) : listK L Ts = listF L Ts := by
  funext l; unfold listK listF; simp only [dotK_eq, show eqK l = eqL l from funext fun t => eqK_eq l t]

/-- `lists_of` with the check in a module without Mathlib -/
theorem lists_ofK {n : ℕ} {τ : Equiv.Perm (Fin N)} {Y : Fin N → Tammes.V} {R g : Fin N → Fin N → ℝ} (h : N = n + n) (M : IsHullA τ T c0 Y R g) {lo k z : ℕ}
    (reg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card < lo + k) {L : List (List ℕ)} {Ts : List (List (ℕ × ℕ))} (C : ∀ t ∈ Ts, Cut T lo (t.map fun a => (a.1 : ℤ) - a.2))
    (ok : allK (listK (L.map (· ++ List.replicate z 0)) Ts) k lo n (6 * n - 6) [] = true) : ∃ l ∈ L, Deg T lo l :=
  lists_of h M reg C (by rwa [allK_eq, listK_eq] at ok)

end Lines.Price
end
#print axioms Lines.Price.lists_ofK
