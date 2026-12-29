import L20.Cuts

/-! # The degrees of 20 lines, the case split -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L20
open Tammes Tammes.Hull27 Tammes.Wide Tammes.CertK Lines Lines.Price
variable {τ : Equiv.Perm (Fin 40)} {T : Atlas 40} {Y : Fin 40 → Tammes.V} {R g : Fin 40 → Fin 40 → ℝ}
/-- **The degrees of every hull are one of 207 lists** (numbers of the lines of degree 4, ..., 9). -/
theorem classes_of (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 11) : ∃ l ∈ Cl.keep, Deg T 4 l := by
  obtain ⟨l, m, D⟩ := Cl.lists H s deg
  rcases List.mem_append.mp m with m | m
  · exact ⟨l, m, D⟩
  · simp [Cl.none] at m
end L20
end
#print axioms L20.classes_of
