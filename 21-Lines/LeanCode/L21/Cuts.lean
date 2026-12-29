import L21.Cut0
import L21.Cut1
import L21.Cut2
import L21.PT32
import L21.CutsK
import Lines.Price18

/-! # The degrees of 21 lines are one of 140 lists -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L21
open Tammes Tammes.Hull27 Tammes.Wide Tammes.CertK Lines Lines.Price
variable {τ : Equiv.Perm (Fin 42)} {T : Atlas 42} {Y : Fin 42 → Tammes.V} {R g : Fin 42 → Fin 42 → ℝ}
namespace Cl
theorem cut (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 11) : ∀ t ∈ cuts, Cut T 4 (t.map fun a => (a.1 : ℤ) - a.2) := by
  have C {A E H' : ℕ} {t : List (ℕ × ℕ)} (ok : tilesOK PT32.T 8 A E H' = true) (e : gains 4 A H' 8 = t.map fun a => (a.1 : ℤ) - a.2) : Cut T 4 (t.map fun a => (a.1 : ℤ) - a.2) :=
    e ▸ gains_cut H.toIsHull s c0_lt_one PT32.grid PT32.sm PT32.ok (fun v => by have := deg v; omega) ok
  intro t h
  simp only [cuts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C t0 (by decide +kernel)
  · exact C t1 (by decide +kernel)
  · exact C t2 (by decide +kernel)
  · exact C t3 (by decide +kernel)
  · exact C t4 (by decide +kernel)
  · exact C t5 (by decide +kernel)
  · exact C t6 (by decide +kernel)
  · exact C t7 (by decide +kernel)
  · exact C t8 (by decide +kernel)
/-- **The degrees of every hull are one of 140 lists.** -/
theorem lists (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 11) : ∃ l ∈ keep ++ none, Deg T 4 l :=
  lists_ofK (n := 21) (lo := 4) (k := 8) (z := 2) rfl H (fun v => by have := deg v; omega) (cut H s deg) lists_ok
end Cl
end L21
end
#print axioms L21.Cl.lists
