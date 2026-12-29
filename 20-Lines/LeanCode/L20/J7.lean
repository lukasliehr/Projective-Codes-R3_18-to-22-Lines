import L20.D4fE
import L20.D4gE
import Lines.FamCut

/-! # 20 lines: the stars that are open in the family 4f are finished in the family 4g -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace L20.J7
open Tammes Tammes.Hull27 Lines Lines.Gen
theorem lists : (D4f.qs.all fun q => D4g.qs.contains q) = true := by decide +kernel
theorem open_ : (D4f.rest.all fun W => D4g.Ws.contains W) = true := by decide +kernel
theorem other {T : Atlas 40} (I : D4f.Is T) : D4g.Is T := by
  obtain ⟨Y, R, g, H, s, K, q, hq, D⟩ := I
  exact ⟨Y, R, g, H, s, K, q, List.contains_iff_mem.mp (List.all_eq_true.mp lists q hq), D⟩
/-- **Every triangulation of these lists is one of the maps of the two registers.** -/
theorem result (t1 : D4f.Tabs D4f.No) (t2 : D4g.Tabs D4g.No) {T : Atlas 40} (I : D4f.Is T) : OneOf (F := L20.D4f.F) hN L20.D4f.reg T ∨ OneOf (F := L20.D4g.F) hN L20.D4g.reg T :=
  (D4f.result t1 I).imp id fun x => D4g.result t2 (other I) (Some1.mono open_ x)
end L20.J7
#print axioms L20.J7.result
