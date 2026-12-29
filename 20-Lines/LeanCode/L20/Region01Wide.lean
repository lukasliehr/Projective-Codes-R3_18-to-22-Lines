import L20.RegFunnel01
import L20.RegEnds01
import L20.RegUniformBox
import L20.Loc

/-! 20 lines: end region of the best configurations -/

namespace L20
open Tammes Lines Lines.LocK
/-- The uniform .02 end region on triangulation 01. -/
theorem IsX.region01Wide {c : ℝ} {X : Fin 20 → V} (r : IsX c X) :
    ∀ Z, SepL c Z → NearR (Zone.uniformBox V01.edges 1) 50 V01.faces prod (lift V01.h40 Z) → CongruentL Z X := by
  have small : SUniqueL V01.h40 c X V01.edges V01.faces prod (21/2000) := by
    intro Z hZ h
    apply Zone.Cover01.largest r Z hZ
    exact ⟨fun e he => (h.1 e he).trans (by norm_num [Zone.Cover01.band]), h.2⟩
  exact Zone.Funnel01.region r small
#print axioms IsX.region01Wide
end L20
