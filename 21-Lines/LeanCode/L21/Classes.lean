import L21.Cuts

/-! # The degrees of 21 lines, the case split -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L21
open Tammes Tammes.Hull27 Tammes.Wide Tammes.CertK Lines Lines.Price
variable {τ : Equiv.Perm (Fin 42)} {T : Atlas 42} {Y : Fin 42 → Tammes.V} {R g : Fin 42 → Fin 42 → ℝ}
/-- **The degrees of every hull are one of 140 lists** (numbers of the lines of degree 4, ..., 9). -/
theorem classes_of (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 11) : ∃ l ∈ Cl.keep, Deg T 4 l := by
  obtain ⟨l, m, D⟩ := Cl.lists H s deg
  rcases List.mem_append.mp m with m | m
  · exact ⟨l, m, D⟩
  · simp [Cl.none] at m
end L21
end
#print axioms L21.classes_of
