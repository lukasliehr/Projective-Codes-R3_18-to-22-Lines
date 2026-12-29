import Tammes.MainEnds

/-! # Trees of boxes

A chain of boxes (`Chain`) has one last box. With cuts that do not exclude anything (`Rz.cut`, step S) the boxes form a tree. `Into c0 t X Xs`: every configuration in the box
`X` is, with another numbering, in one of the boxes `Xs`. No box left (`Xs = []`): the triangulation is excluded (`out_of_into`); all of them in a neighbourhood of a
reference: `near_of_into`, `nears_of_into`. -/

noncomputable section
namespace Tammes.CertK
open Gen

variable {N : ℕ} {c0 : ℝ} {t : List (Triple N)} {X X' Xa Xb : ℕ} {Xs As Bs : List ℕ}

/-- every configuration in the box `X` is, with another numbering, in one of the boxes `Xs` -/
def Into (c0 : ℝ) (t : List (Triple N)) (X : ℕ) (Xs : List ℕ) : Prop :=
  ∀ (Y : Fin N → V) (σ : Equiv.Perm (Fin N)), Sep c0 Y → Rz c0 t X Y σ → ∃ X' ∈ Xs, ∃ σ', Rz c0 t X' Y σ'

/-- the box itself remains -/
theorem Into.leaf : Into c0 t X [X] := fun _ σ _ h => ⟨X, List.mem_singleton.mpr rfl, σ, h⟩
/-- the box is empty (last certificate of an exclusion) -/
theorem Into.empty (h : ∀ (Y : Fin N → V) (σ : Equiv.Perm (Fin N)), Sep c0 Y → ¬ Rz c0 t X Y σ) : Into c0 t X [] := fun Y σ s k => absurd k (h Y σ s)
/-- first a chain -/
theorem Chain.into (a : Chain c0 t X X') (b : Into c0 t X' Xs) : Into c0 t X Xs := fun Y σ s h => by
  obtain ⟨σ', h'⟩ := a Y σ s h; exact b Y σ' s h'
/-- first a cut into two boxes; every configuration may get another numbering -/
theorem Into.split (h : ∀ (Y : Fin N → V) (σ : Equiv.Perm (Fin N)), Rz c0 t X Y σ → (∃ σ', Rz c0 t Xa Y σ') ∨ ∃ σ', Rz c0 t Xb Y σ')
    (a : Into c0 t Xa As) (b : Into c0 t Xb Bs) : Into c0 t X (As ++ Bs) := fun Y σ s k => by
  rcases h Y σ k with ⟨σ', k⟩ | ⟨σ', k⟩
  · obtain ⟨X', m, r⟩ := a Y σ' s k; exact ⟨X', List.mem_append_left _ m, r⟩
  · obtain ⟨X', m, r⟩ := b Y σ' s k; exact ⟨X', List.mem_append_right _ m, r⟩

/-- **No box is left: the triangulation is excluded.** -/
theorem out_of_into (h1 : c0 < 1) (h : rootOK N X = true) (i : Into c0 t X []) : SOut c0 t := fun Y _ _ _ σ s r m S => by
  obtain ⟨X', m, -⟩ := i Y σ s (start h1 h s r m S)
  simp at m
/-- the same for map number `k` of the list of the search; `F` is its code -/
theorem out_of_into_hull {nv : ℕ} [NeZero nv] (h1 : c0 < 1) (h : rootOK nv X = true) {HH k F : ℕ} (hF : F = conv (fc nv) (hullAt (24 * fc nv) HH k))
    (i : Into c0 (triples nv F) X []) : SOut c0 (mapOf nv (hullAt (24 * fc nv) HH k)) := by
  rw [← triples_conv, ← hF]; exact out_of_into h1 h i

/-- **All boxes that are left lie in a neighbourhood of one of the references** `ps`. -/
theorem nears_of_into {E : List (Fin N × Fin N)} {M : List (Triple N)} {cn cd : ℤ} {dn dd : ℤ} (hc : c0 = (cn : ℝ) / cd) {del : ℝ} (hd : del = (dn : ℝ) / dd)
    (h1 : c0 < 1) (same : Same M t) (h : rootOK N X = true) {ps : List (Fin N → Fin N → ℝ)} (i : Into c0 t X Xs)
    (last : ∀ X' ∈ Xs, ∃ p ∈ ps, ∃ (tp : Fin N → Fin N → ℤ) (ρ : Fin N → Fin N), (∀ i j, p i j = (tp i j : ℝ) / 10 ^ 24) ∧ endOK t E M cn cd tp dn dd ρ X' = true)
    {c : ℝ} (cc : c ≤ c0) : SNears c0 c E M ps del := nears_of_chains hc hd h1 same h i last cc

/-- **All boxes that are left lie in the neighbourhood of the reference**; every box may have a relabelling `ρ` of its own (a symmetry of the triangulation). -/
theorem near_of_into {E : List (Fin N × Fin N)} {M : List (Triple N)} {cn cd : ℤ} {tp : Fin N → Fin N → ℤ} {dn dd : ℤ} (hc : c0 = (cn : ℝ) / cd)
    {del : ℝ} (hd : del = (dn : ℝ) / dd) {p : Fin N → Fin N → ℝ} (hp : ∀ i j, p i j = (tp i j : ℝ) / 10 ^ 24) (h1 : c0 < 1) (same : Same M t) (h : rootOK N X = true)
    (i : Into c0 t X Xs) (last : ∀ X' ∈ Xs, ∃ ρ : Fin N → Fin N, endOK t E M cn cd tp dn dd ρ X' = true) {c : ℝ} (cc : c ≤ c0) :
    SNear c0 c E M p del := fun Y T R g σ s r m S => by
  obtain ⟨τ, q, hq, n⟩ := nears_of_into (ps := [p]) hc hd h1 same h i
    (fun X' hX => by obtain ⟨ρ, l⟩ := last X' hX; exact ⟨p, by simp, tp, ρ, hp, l⟩) cc Y T R g σ s r m S
  obtain rfl := List.mem_singleton.mp hq
  exact ⟨τ, n⟩

end Tammes.CertK
#print axioms Tammes.CertK.near_of_into
#print axioms Tammes.CertK.nears_of_into
#print axioms Tammes.CertK.out_of_into_hull
