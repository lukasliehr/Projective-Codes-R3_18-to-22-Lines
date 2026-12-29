import L21.Main
import L21.Low
import L21.Fours
import L21.Diamond
import L21.Classes

/-! # 21 lines: the facts before the search

`known`: the property `Known` holds for the hull of any 21 lines with coherence at most `c0` (degrees, 3-cycles, paths to the antipode, neighbours of degree 4, two faces with a common edge). `lists`: the degrees are one of the lists `Cl.keep`. -/

namespace L21
open Tammes Hull27 Lines Lines.Price

theorem known : SFactsL hN c0 Known := known_of degrees clique (fun H s => no_path3 H s) Fours.neighbours Diamond.sum19

theorem lists {X : Fin 21 → V} {T : Atlas 42} {R g : Fin 42 → Fin 42 → ℝ} (hX : SepL c0 X) (H : IsHullA (tau hN) T c0 (lift hN X) R g) : ∃ l ∈ Cl.keep, Deg T 4 l :=
  have K := known X T R g hX H
  classes_of H (hX.lift hN (by linarith [c0_nonneg])) fun v => ⟨K.lo v, K.hi v⟩

end L21
#print axioms L21.known
#print axioms L21.lists
