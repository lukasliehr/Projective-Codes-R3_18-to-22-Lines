import L18.CTab
import Lines.CertPairEnd
import L18.CV0

/-! # 18 lines: 1 triangulations that the search leaves are excluded

The certificates are in the modules CV0 to CV0. `I..` are the renumberings from the labels of the certificates to those of the search: number of the certificate in its module, triangulation, renumbering and its
inverse. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L18.COut5V
open Tammes Lines Lines.Pair
def I0 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 9175457475387685592172816449895744302054495300110860602471155503951931602361778698212081566891715188424123787774843897061960946935028759099917369554286804758380720503233918286923059264, 1486373390087377480898359138695240273232128, 1486373390087377480898359138695240273232128)]
/-- the maps -/
def left : List ℕ := I0.map (fun d => d.2.1)
theorem iso0 : isosQ 18 (CV0.certs.map fun c => c.c.M.F) I0 = true := by decide +kernel
theorem out0 : ∀ F ∈ I0.map (fun d => d.2.1), SOutL hN c0 (full hN (triQ 36 18 F)) :=
  isos_out hN (fun F hF => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hF; exact cert_out hN c) iso0
/-- **No 18 lines with coherence at most `c0` have one of these triangulations.** -/
theorem all : ∀ F ∈ left, SOutL hN c0 (full hN (triQ 36 18 F)) := fun F hF => by
  unfold left at hF
  exact out0 F hF
end L18.COut5V
#print axioms L18.COut5V.all
