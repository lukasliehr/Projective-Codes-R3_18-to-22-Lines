import Lines.CertRegion

/-! 20 lines: end region of the best configurations -/

namespace Zone
open Tammes Lines Lines.LocK
open scoped RealInnerProductSpace
def uniformBox {N : ℕ} (E : List (Fin N × Fin N)) (w : ℕ) : List (Rg N) :=
  E.map fun e => ⟨e.1,e.2,w,true,w⟩

theorem near_of_box {N : ℕ} {Y : Fin N → V} {p : Fin N → Fin N → ℝ} {M : List (Triple N)}
    {E : List (Fin N × Fin N)} {w q : ℕ} (h : NearR (uniformBox E w) q M p Y) :
    Near E M p ((w : ℝ)/q) Y := by
  refine ⟨fun e he => ?_,h.2⟩
  have t := h.1 (⟨e.1,e.2,w,true,w⟩ : Rg N) (List.mem_map.mpr ⟨e,he,rfl⟩)
  exact abs_le.mpr ⟨by simpa using t.1,t.2 rfl⟩
end Zone
