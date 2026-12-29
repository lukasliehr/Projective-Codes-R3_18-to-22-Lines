import L20.Fam4fR
import L20.Fam4fTK
import Lines.Forbid18T

/-! # The family `Fam4f`: rows with rim layer, the cheaper test -/

set_option maxRecDepth 100000
noncomputable section
namespace L20.Fam4f
open Lines Lines.Forbid Lines.Forbid.G Tammes Hull27
theorem tT_ok {B : List ℕ} (ok : tT B = true) : tR B = true := Lines.Forbid.G.Rt.blkT_ok ok
/-- a block of rows with `m` small maps -/
theorem blkT {τ : Equiv.Perm (Fin 40)} {T : Atlas 40} {Y : Fin 40 → V} {R g : Fin 40 → Fin 40 → ℝ} (H : IsHullA τ T (841442768 / 1000000000) Y R g) (s : Sep (841442768 / 1000000000) Y) (F : In T) {m : ℕ} {B : List ℕ} (ok : tT B = true) (hm : B.length = m + 3) : Part T τ (blkPT B) 0 m := blkR H s F (tT_ok ok) hm
end L20.Fam4f
end
#print axioms L20.Fam4f.blkT
