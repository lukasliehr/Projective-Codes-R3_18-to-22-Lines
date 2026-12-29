import L20.Main
import L20.Low
import L20.Fours
import L20.Diamond
import L20.Classes

/-! # 20 lines: the facts before the search

`known`: the property `Known` holds for the hull of any 20 lines with coherence at most `c0` (degrees, 3-cycles, paths to the antipode, neighbours of degree 4, two faces with a common edge). `lists`: the degrees are one of the lists `Cl.keep`. -/

namespace L20
open Tammes Hull27 Lines Lines.Price

theorem known : SFactsL hN c0 Known := known_of degrees clique (fun H s => no_path3 H s) Fours.neighbours Diamond.sum19

theorem lists {X : Fin 20 → V} {T : Atlas 40} {R g : Fin 40 → Fin 40 → ℝ} (hX : SepL c0 X) (H : IsHullA (tau hN) T c0 (lift hN X) R g) : ∃ l ∈ Cl.keep, Deg T 4 l :=
  have K := known X T R g hX H
  classes_of H (hX.lift hN (by linarith [c0_nonneg])) fun v => ⟨K.lo v, K.hi v⟩

end L20
#print axioms L20.known
#print axioms L20.lists
