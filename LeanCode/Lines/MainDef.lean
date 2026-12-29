import Lines.Model

/-! # The interfaces between the parts of a proof for `n` lines (definitions only)

Labels: the points of the sphere are `0 .. N - 1`, `N = n + n`, the antipode of `k` is `k + n` or `k - n` (`tau h`). Every numbering `σ` commutes with the antipodes (`Comm h σ`), so a list of
triples also tells which edges, faces and vertices are antipodal, and a renumbered configuration is again `X, -X` for `n` lines (`Comm.lift`). -/

namespace Lines
open Tammes Hull27
open scoped RealInnerProductSpace

variable {n N : ℕ}

/-- the numbering `σ` maps antipodal labels to antipodal labels -/
def Comm (h : N = n + n) (σ : Equiv.Perm (Fin N)) : Prop := ∀ k, σ (tau h k) = tau h (σ k)

/-- the lines in the order (and with the signs) of the numbering `σ` -/
def pull (h : N = n + n) (σ : Equiv.Perm (Fin N)) (X : Fin n → V) (i : Fin n) : V := lift h X (σ ⟨i, by omega⟩)

/-- **What the exclusion of a triangulation and the local part may use** about the points `X, -X` of `n` lines, their triangulation `T` and its numbering `σ`: the metric data `Metric`, and antipodal
edges and faces have equal data. -/
structure Seen (h : N = n + n) (c0 : ℝ) (X : Fin n → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : Prop extends Metric T c0 (lift h X) R g where
  reg : T.Regular
  map : AntiMap (tau h) T
  R_anti : ∀ {x u}, T.edge x u → R (tau h u) (tau h x) = R x u
  g_anti : ∀ {x u}, T.edge x u → g (tau h u) (tau h x) = g x u
  comm : Comm h σ

/-- the theorem about the hull, at the points of `n` lines -/
def SHullL (h : N = n + n) (c0 : ℝ) : Prop := ∀ X : Fin n → V, SepL c0 X → Sat c0 (lift h X) →
  ∃ (T : Atlas N) (R g : Fin N → Fin N → ℝ), IsHullA (tau h) T c0 (lift h X) R g

/-- the facts `P` about the triangulation that are proved before the search (degrees, 3-cycles, ...) -/
def SFactsL (h : N = n + n) (c0 : ℝ) (P : Atlas N → Prop) : Prop := ∀ (X : Fin n → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ),
  SepL c0 X → IsHullA (tau h) T c0 (lift h X) R g → P T

/-- the search; the numbering respects the antipodes -/
def SSearchL (h : N = n + n) (c0 : ℝ) (P : Atlas N → Prop) (L : List (List (Triple N))) : Prop := ∀ (X : Fin n → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ),
  SepL c0 X → IsHullA (tau h) T c0 (lift h X) R g → P T → ∃ l ∈ L, ∃ σ, Comm h σ ∧ (Shows T σ l ∨ Shows T.flip σ l)

/-- no `n` lines have the triangulation `l` -/
def SOutL (h : N = n + n) (c0 : ℝ) (l : List (Triple N)) : Prop := ∀ (X : Fin n → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ) (σ : Equiv.Perm (Fin N)),
  SepL c0 X → Seen h c0 X T R g σ → ¬ Shows T σ l

/-- `n` lines with coherence at most `c` and the triangulation `M` have the property `G` -/
def SEndL (h : N = n + n) (c0 c : ℝ) (M : List (Triple N)) (G : (Fin n → V) → Prop) : Prop := ∀ (X : Fin n → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ) (σ : Equiv.Perm (Fin N)),
  SepL c X → Seen h c0 X T R g σ → Shows T σ M → G X

/-- the triangulation `M` leads to one of the neighbourhoods `ps`, after a further renumbering `ρ` (a symmetry of `M`) -/
def SNearsL (h : N = n + n) (c0 c : ℝ) (E : List (Fin N × Fin N)) (M : List (Triple N)) (ps : List (Fin N → Fin N → ℝ)) (del : ℝ) : Prop :=
  ∀ (X : Fin n → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ) (σ : Equiv.Perm (Fin N)), SepL c X → Seen h c0 X T R g σ → Shows T σ M →
    ∃ ρ : Equiv.Perm (Fin N), Comm h ρ ∧ ∃ p ∈ ps, Near E M p del (lift h X ∘ ρ)

/-- local uniqueness for lines -/
def SUniqueL (h : N = n + n) (c : ℝ) (X : Fin n → V) (E : List (Fin N × Fin N)) (M : List (Triple N)) (p : Fin N → Fin N → ℝ) (del : ℝ) : Prop :=
  ∀ Z : Fin n → V, SepL c Z → Near E M p del (lift h Z) → CongruentL Z X

end Lines
