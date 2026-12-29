import L20.D4fM
import Lines.FamCut

/-! # 20 lines, family 4f: the result of the search, if the small maps of the batches do not occur -/

namespace L20.D4f
open Tammes Tammes.Hull27 Lines Lines.Gen
/-- a small map that does not occur in the family -/
def No : ℕ → Prop := NoF (F := F) Is hN
/-- the hypotheses for each triangulation of the family are enough -/
theorem tabs (k : ∀ T, Is T → Tabs fun w => ∀ ψ, ¬ Lines.Forbid.Embeds T (tau hN) (Lines.Forbid.patK w) ψ) : Tabs No := ⟨fun j a T I => (k T I).t0 j a, fun j a T I => (k T I).t1 j a, fun j a T I => (k T I).t2 j a, fun j a T I => (k T I).t3 j a, fun j a T I => (k T I).t4 j a, fun j a T I => (k T I).t5 j a, fun j a T I => (k T I).t6 j a, fun j a T I => (k T I).t7 j a, fun j a T I => (k T I).t8 j a, fun j a T I => (k T I).tt j a⟩
/-- the stars of the order that are not finished -/
def rest : List (List ℕ) := [[4, 5, 6, 7], [4, 5, 7, 6], [4, 5, 7, 7], [4, 6, 5, 7], [4, 6, 6, 7], [4, 6, 7, 6], [4, 6, 7, 7], [4, 7, 5, 7], [4, 7, 6, 7], [4, 7, 7, 7], [5, 5, 5, 7], [5, 5, 6, 7], [5, 5, 7, 7], [5, 6, 5, 7], [5, 6, 6, 7], [5, 6, 7, 6], [5, 6, 7, 7], [5, 7, 5, 7], [5, 7, 6, 7], [5, 7, 7, 7], [6, 6, 6, 7], [6, 6, 7, 7], [6, 7, 6, 7], [6, 7, 7, 7], [7, 7, 7, 7]]
theorem parts : partOK Ws part rest = true := by decide +kernel
/-- the order contains a star for every possible choice of neighbours -/
theorem start : startWords F.D F.ds Ws F.d F.Z F.G = true := by decide +kernel
/-- **Every triangulation of the family is one of the maps `reg`, or one of the stars `rest` occurs in it.** -/
theorem result (t : Tabs No) {T : Atlas 40} (I : Is T) : OneOf (F := F) hN reg T ∨ Some1 rest T := DvR.searchPart ok dis parts (all t maps) I (some_start ok (by decide) full5 start I)
end L20.D4f
#print axioms L20.D4f.result
