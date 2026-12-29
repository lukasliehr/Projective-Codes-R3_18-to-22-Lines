import L18.CTab5
import Lines.CertPairEnd
import L18.CC0

/-! # 18 lines: 2 triangulations that the search leaves are excluded

The certificates are in the modules CC0 to CC0. `I..` are the renumberings from the labels of the certificates to those of the search: number of the certificate in its module, triangulation, renumbering and its
inverse. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L18.COut4C
open Tammes Lines Lines.Pair
def I0 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 9349671611955801084385144401784429579013391679085231082112207602903577680987351097680792471329938906894498513664252982998787205770456678044390000508735828303592381962953022254794948672, 1486373390087377480898359138695240273232128, 1486373390087377480898359138695240273232128), (1, 9349671611949400459088631320659432135254039435738488068826663725239271251316450353953032107195509490041289341503677421966559403622682205896829378298835327052325056524429193791217352768, 1486373390087377480898359138695240273232128, 1486373390087377480898359138695240273232128)]
/-- the maps -/
def left : List ℕ := I0.map (fun d => d.2.1)
theorem iso0 : isosQ 18 (CC0.certs.map fun c => c.c.M.F) I0 = true := by decide +kernel
theorem out0 : ∀ F ∈ I0.map (fun d => d.2.1), SOutL hN c0 (full hN (triQ 36 18 F)) :=
  isos_out hN (fun F hF => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hF; exact c.out hN CQ_eq (by unfold c0; norm_num) c0_lt_one (by unfold c0; norm_num) tabs5_good) iso0
/-- **No 18 lines with coherence at most `c0` have one of these triangulations.** -/
theorem all : ∀ F ∈ left, SOutL hN c0 (full hN (triQ 36 18 F)) := fun F hF => by
  unfold left at hF
  exact out0 F hF
end L18.COut4C
#print axioms L18.COut4C.all
