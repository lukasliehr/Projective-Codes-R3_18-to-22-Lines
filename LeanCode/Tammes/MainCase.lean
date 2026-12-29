import Tammes.Main

/-! # Optimality from the parts of the proof: a form for the later cases

The same as `Tammes/Main.lean` (`Open`), but
* the reference triangulation may lead to several neighbourhoods, with different tables `p` of inner products (15 points: two optimal configurations with the
  same triangulation);
* the conclusion is an arbitrary property `G` of the configuration (20 points: only the 18 points of the core are determined);
* the facts about degrees and 3-cycles are used by the search. -/

namespace Tammes
open Hull27
open scoped RealInnerProductSpace

variable {N : ℕ}

/-- the triangulation `M` of the reference leads to one of the neighbourhoods -/
def SNears (c0 c : ℝ) (E : List (Fin N × Fin N)) (M : List (Triple N)) (ps : List (Fin N → Fin N → ℝ)) (del : ℝ) : Prop :=
  ∀ (Y : Fin N → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ) (σ : Equiv.Perm (Fin N)),
  Sep c Y → T.Regular → Metric T c0 Y R g → Shows T σ M → ∃ τ : Equiv.Perm (Fin N), ∃ p ∈ ps, Near E M p del (Y ∘ τ)

theorem SNear.nears {c0 c : ℝ} {E : List (Fin N × Fin N)} {M : List (Triple N)} {p : Fin N → Fin N → ℝ} {del : ℝ} (h : SNear c0 c E M p del) :
    SNears c0 c E M [p] del := fun Y T R g σ a b d e => by
  obtain ⟨τ, n⟩ := h Y T R g σ a b d e
  exact ⟨τ, p, by simp, n⟩

/-- What the parts have to prove. `left`: the triangulations that the search leaves, except that of the reference, `M`. -/
structure OpenCase (c0 c : ℝ) (E : List (Fin N × Fin N)) (M : List (Triple N)) (ps : List (Fin N → Fin N → ℝ)) (del : ℝ) (a b : ℕ)
    (left : List (List (Triple N))) (G : (Fin N → V) → Prop) : Prop where
  none : SNone (N + 1) c0
  hull : SHull N c0
  deg : ∀ (Y : Fin N → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ), Sep c0 Y → IsHull T c0 Y R g → ∀ v, a ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ b
  clique : ∀ (Y : Fin N → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ), Sep c0 Y → IsHull T c0 Y R g → Clique T
  search : SSearchD c0 a b (M :: left)
  out : ∀ l ∈ left, SOut c0 l
  near : SNears c0 c E M ps del
  unique : ∀ p ∈ ps, ∀ Y : Fin N → V, Sep c Y → Near E M p del Y → G Y
  /-- the conclusion does not depend on the numbering -/
  comp : ∀ (Y : Fin N → V) (τ : Equiv.Perm (Fin N)), G (Y ∘ τ) → G Y

theorem OpenCase.end {c0 c : ℝ} {E : List (Fin N × Fin N)} {M : List (Triple N)} {ps : List (Fin N → Fin N → ℝ)} {del : ℝ} {a b : ℕ}
    {left : List (List (Triple N))} {G : (Fin N → V) → Prop} (H : OpenCase c0 c E M ps del a b left G) (hc : c ≤ c0) {Y : Fin N → V} (hY : Sep c Y) : G Y := by
  have h0 := hY.mono hc
  obtain ⟨T, R, g, m⟩ := H.hull Y h0 (sat_of_no_more H.none h0)
  obtain ⟨l, hl, σ, hs⟩ := H.search Y T R g h0 m (H.deg Y T R g h0 m) (H.clique Y T R g h0 m)
  have key : ∀ (T' : Atlas N) (R' g' : Fin N → Fin N → ℝ), T'.Regular → Metric T' c0 Y R' g' → Shows T' σ l → G Y := by
    intro T' R' g' r' m' s'
    rcases List.mem_cons.mp hl with rfl | hl
    · obtain ⟨τ, p, hp, n⟩ := H.near Y T' R' g' σ hY r' m' s'
      exact H.comp Y τ (H.unique p hp _ (hY.comp τ) n)
    · exact absurd s' (H.out l hl Y T' R' g' σ h0 r' m')
  rcases hs with s | s
  · exact key T R g m.sphere.toRegular m.toMetric s
  · exact key _ _ _ m.sphere.toRegular.flip (m.toMetric.flip m.sphere.toRegular) s

end Tammes
#print axioms Tammes.OpenCase.end
