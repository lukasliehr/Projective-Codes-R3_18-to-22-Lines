import L18.Cuts
import L18.Empty0_12_3_1_1_1
import L18.Empty1_9_6_0_1_1
import L18.Empty3_7_4_1_3_0
import L18.Empty0_11_5_0_1_1
import L18.Empty0_13_0_4_0_1

/-! # The degrees of 18 lines, the case split -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L18
open Tammes Tammes.Hull27 Tammes.Wide Tammes.CertK Lines Lines.Price
variable {τ : Equiv.Perm (Fin 36)} {T : Atlas 36} {Y : Fin 36 → Tammes.V} {R g : Fin 36 → Fin 36 → ℝ}
/-- **The degrees of every hull are one of 146 lists** (numbers of the lines of degree 4, ..., 9). -/
theorem classes_of (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 11) : ∃ l ∈ Cl.keep, Deg T 4 l := by
  obtain ⟨l, m, D⟩ := Cl.lists H s deg
  rcases List.mem_append.mp m with m | m
  · exact ⟨l, m, D⟩
  simp only [Cl.none, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  · exact (P0_11_5_0_1_1.empty H s (D.isClass (by decide))).elim
  · exact (P1_9_6_0_1_1.empty H s (D.isClass (by decide))).elim
  · exact (P0_12_3_1_1_1.empty H s (D.isClass (by decide))).elim
  · exact (P0_13_0_4_0_1.empty H s (D.isClass (by decide))).elim
  · exact (P3_7_4_1_3_0.empty H s (D.isClass (by decide))).elim
end L18
end
#print axioms L18.classes_of
