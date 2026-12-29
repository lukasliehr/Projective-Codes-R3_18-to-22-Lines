import Tammes.MainHull

/-! # Optimality from the parts of the proof (generic number of points)

`Open` has one field for each part. `Open.congruent`: every configuration with inner products at most `c` is congruent to the reference `X`. -/

namespace Tammes
open Hull27
open scoped RealInnerProductSpace

variable {N : ℕ}

/-- `Y` is close to the reference, with the same numbering: inner products on the edges `E` of the hull, and all triangles `M` have the same orientation. -/
def Near (E : List (Fin N × Fin N)) (M : List (Triple N)) (p : Fin N → Fin N → ℝ) (del : ℝ) (Y : Fin N → V) : Prop :=
  (∀ e ∈ E, |⟪Y e.1, Y e.2⟫ - p e.1 e.2| ≤ del) ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ f ∈ M, 0 < s * det3 (Y f.1) (Y f.2.1) (Y f.2.2)

/-- no `N` points with inner products at most `c0` (used for `N + 1` points) -/
def SNone (N : ℕ) (c0 : ℝ) : Prop := ∀ Z : Fin N → V, ¬ Sep c0 Z

/-- the hull triangulation -/
def SHull (N : ℕ) (c0 : ℝ) : Prop := ∀ Y : Fin N → V, Sep c0 Y → Sat c0 Y →
  ∃ (T : Atlas N) (R g : Fin N → Fin N → ℝ), IsHull T c0 Y R g

theorem HullExists.hull {c0 : ℝ} (h : HullExists N) (h0 : 0 ≤ c0) (h1 : c0 < 1) : SHull N c0 :=
  fun Y s t => h c0 Y h0 s.1 (s.injective h1) t

/-- the search: the triangulation is in the list, up to the numbering and a reflection -/
def SSearch (c0 : ℝ) (L : List (List (Triple N))) : Prop := ∀ (Y : Fin N → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ),
  Sep c0 Y → IsHull T c0 Y R g → ∃ l ∈ L, ∃ σ, Shows T σ l ∨ Shows T.flip σ l

/-- every 3-cycle of edges is a tile (for degrees at least 4) -/
def Clique (T : Atlas N) : Prop := ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x

/-- the search with the facts that are proved before: degrees from `a` to `b`, no separating triangle -/
def SSearchD (c0 : ℝ) (a b : ℕ) (L : List (List (Triple N))) : Prop := ∀ (Y : Fin N → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ),
  Sep c0 Y → IsHull T c0 Y R g → (∀ v, a ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ b) → Clique T → ∃ l ∈ L, ∃ σ, Shows T σ l ∨ Shows T.flip σ l

theorem SSearchD.search {c0 : ℝ} {a b : ℕ} {L : List (List (Triple N))} (h : SSearchD c0 a b L)
    (deg : ∀ (Y : Fin N → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ), Sep c0 Y → IsHull T c0 Y R g → ∀ v, a ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ b)
    (cl : ∀ (Y : Fin N → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ), Sep c0 Y → IsHull T c0 Y R g → Clique T) : SSearch c0 L :=
  fun Y T R g s H => h Y T R g s H (deg Y T R g s H) (cl Y T R g s H)

/-- a triangulation is excluded -/
def SOut (c0 : ℝ) (l : List (Triple N)) : Prop := ∀ (Y : Fin N → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ) (σ : Equiv.Perm (Fin N)),
  Sep c0 Y → T.Regular → Metric T c0 Y R g → ¬ Shows T σ l

/-- the triangulation of the reference leads to its neighbourhood; `τ` contains the symmetries of the triangulation -/
def SNear (c0 c : ℝ) (E : List (Fin N × Fin N)) (M : List (Triple N)) (p : Fin N → Fin N → ℝ) (del : ℝ) : Prop :=
  ∀ (Y : Fin N → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ) (σ : Equiv.Perm (Fin N)),
  Sep c Y → T.Regular → Metric T c0 Y R g → Shows T σ M → ∃ τ : Equiv.Perm (Fin N), Near E M p del (Y ∘ τ)

/-- local uniqueness -/
def SUnique (c : ℝ) (X : Fin N → V) (E : List (Fin N × Fin N)) (M : List (Triple N)) (p : Fin N → Fin N → ℝ) (del : ℝ) : Prop :=
  ∀ Y : Fin N → V, Sep c Y → Near E M p del Y → Congruent Y X

/-- What the parts have to prove. `left`: the triangulations that the search leaves, except that of the reference, `M`. -/
structure Open (c0 c : ℝ) (X : Fin N → V) (E : List (Fin N × Fin N)) (M : List (Triple N)) (p : Fin N → Fin N → ℝ) (del : ℝ)
    (left : List (List (Triple N))) : Prop where
  none : SNone (N + 1) c0
  hull : SHull N c0
  search : SSearch c0 (M :: left)
  out : ∀ l ∈ left, SOut c0 l
  near : SNear c0 c E M p del
  unique : SUnique c X E M p del

theorem Sep.comp {c : ℝ} {Y : Fin N → V} (h : Sep c Y) (τ : Equiv.Perm (Fin N)) : Sep c (Y ∘ τ) :=
  ⟨fun i => h.1 (τ i), fun _ _ e => h.2 _ _ (τ.injective.ne e)⟩

theorem Congruent.of_comp {X Y : Fin N → V} {τ : Equiv.Perm (Fin N)} (h : Congruent (Y ∘ τ) X) : Congruent Y X := by
  obtain ⟨Q, ρ, e⟩ := h
  exact ⟨Q, τ.symm.trans ρ, fun i => by simpa using e (τ.symm i)⟩

theorem Open.congruent {c0 c : ℝ} {X : Fin N → V} {E : List (Fin N × Fin N)} {M : List (Triple N)} {p : Fin N → Fin N → ℝ} {del : ℝ}
    {left : List (List (Triple N))} (H : Open c0 c X E M p del left) (hc : c ≤ c0) {Y : Fin N → V} (hY : Sep c Y) : Congruent Y X := by
  have h0 := hY.mono hc
  obtain ⟨T, R, g, m⟩ := H.hull Y h0 (sat_of_no_more H.none h0)
  obtain ⟨l, hl, σ, hs⟩ := H.search Y T R g h0 m
  have key : ∀ (T' : Atlas N) (R' g' : Fin N → Fin N → ℝ), T'.Regular → Metric T' c0 Y R' g' → Shows T' σ l → Congruent Y X := by
    intro T' R' g' r' m' s'
    rcases List.mem_cons.mp hl with rfl | hl
    · obtain ⟨τ, n⟩ := H.near Y T' R' g' σ hY r' m' s'
      exact (H.unique _ (hY.comp τ) n).of_comp
    · exact absurd s' (H.out l hl Y T' R' g' σ h0 r' m')
  rcases hs with s | s
  · exact key T R g m.sphere.toRegular m.toMetric s
  · exact key _ _ _ m.sphere.toRegular.flip (m.toMetric.flip m.sphere.toRegular) s

end Tammes
