import L22.Cuts
import L22.Empty3_4_12_2_1
import L22.Empty0_11_7_3_1
import L22.Empty1_10_5_6_0

/-! # The degrees of 22 lines, the case split -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L22
open Tammes Tammes.Hull27 Tammes.Wide Tammes.CertK Lines Lines.Price
variable {τ : Equiv.Perm (Fin 44)} {T : Atlas 44} {Y : Fin 44 → Tammes.V} {R g : Fin 44 → Fin 44 → ℝ}
/-- **The degrees of every hull are one of 42 lists** (numbers of the lines of degree 4, ..., 8). -/
theorem classes_of (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 11) : ∃ l ∈ Cl.keep, Deg T 4 l := by
  obtain ⟨l, m, D⟩ := Cl.lists H s deg
  rcases List.mem_append.mp m with m | m
  · exact ⟨l, m, D⟩
  simp only [Cl.none, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact (P0_11_7_3_1.empty H s (D.isClass (by decide))).elim
  · exact (P1_10_5_6_0.empty H s (D.isClass (by decide))).elim
  · exact (P3_4_12_2_1.empty H s (D.isClass (by decide))).elim
end L22
end
#print axioms L22.classes_of
