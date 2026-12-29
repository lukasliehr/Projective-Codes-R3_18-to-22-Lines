import L20.RegFunnel00
import L20.RegEnds20
import L20.RegUniformBox
import L20.Loc

/-! 20 lines: end region of the best configurations -/

namespace L20
open Tammes Lines Lines.LocK
/-- The uniform .02 end region on triangulation 00. -/
theorem IsX.region00Wide {c : ℝ} {X : Fin 20 → V} (r : IsX c X) :
    ∀ Z, SepL c Z → NearR (Zone.uniformBox V00.edges 1) 50 V00.faces prod (lift V00.h40 Z) → CongruentL Z X := by
  have small : SUniqueL V00.h40 c X V00.edges V00.faces prod (21/2000) := by
    intro Z hZ h
    apply Zone.Cover20.largest r Z hZ
    exact ⟨fun e he => (h.1 e he).trans (by norm_num [Zone.Cover20.band]), h.2⟩
  exact Zone.Funnel00.region r small
#print axioms IsX.region00Wide
end L20
