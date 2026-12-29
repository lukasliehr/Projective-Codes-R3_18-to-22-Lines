import L21.Low22K
import L22.GenL
import L22.Base
import L21.CTab
import Lines.CertPairEnd

/-! # 22 lines at the threshold of 21 lines: the maps of the best configuration of 22 lines are excluded

With the search of 22 lines this gives: no 22 lines have coherence at most `L21.c0`, which the proof for 21 lines uses (the holes of a triangulation of 21 lines). -/

set_option maxRecDepth 100000
noncomputable section
namespace L22.CLow
open Tammes Lines Lines.Pair
theorem lt : L21.c0 < c0 := by unfold L21.c0 c0; norm_num
theorem cert_low (c : CertP CQ L21.tabs 846043766 1000000000 []) : SOutL hN L21.c0 (full hN (triQ 44 22 c.c.M.F)) :=
  c.out hN CQ_eq (by unfold L21.c0; norm_num) L21.c0_lt_one (by unfold L21.c0; norm_num) L21.tabs_good
noncomputable def I : List (ℕ × ℕ × ℕ × ℕ) := [(0, 122168936168504037208787675693784937263905260760617685938984417012946134195718149795787380933607297372268156747954240947640136642110075251589788143377750820173549967921879232321623396068224434278887576020280742749412447494350272, 1885537729756685075140468334813039896157009876097323, 8282541750483938101843541917287068061980837567467778)]
theorem iso : isosQ 22 (CLowK.certs.map fun c => c.c.M.F) I = true := by decide +kernel
theorem codes : GenL.win.all (fun F => I.any fun d => Nat.beq d.2.1 F) = true := by decide +kernel
/-- the maps `GenL.win` have no realization by 22 lines with coherence at most `L21.c0` -/
theorem all : ∀ F ∈ GenL.win, SOutL hN L21.c0 (full hN (triQ 44 22 F)) := fun F hF => by
  obtain ⟨d, k, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp codes F hF)
  rw [← Nat.eq_of_beq_eq_true e]
  exact isos_out hN (fun F hF => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hF; exact cert_low c) iso _ (List.mem_map_of_mem k)
end L22.CLow
#print axioms L22.CLow.all
