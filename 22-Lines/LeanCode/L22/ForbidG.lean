import Lines.ForbidG9
import L22.ForbidGK
import L22.ForbidFast

/-! # Small forbidden maps for 22 lines: the cheaper test -/

noncomputable section
namespace L22.Gb
open Lines Lines.Forbid Lines.Forbid.G Tammes Hull27
/-- a block of rows excludes its small maps -/
theorem blkG_ok {τ : Equiv.Perm (Fin 44)} {T : Atlas 44} {Y : Fin 44 → V} {R g : Fin 44 → Fin 44 → ℝ} (H : IsHullA τ T (848923830 / 1000000000) Y R g) (s : Sep (848923830 / 1000000000) Y) {I k : ℕ} {ds : List Dg} {tq : Tq} {mnF : Vr} {bs : ℕ} (VV : Vrs mnF bs ds) (F : famOK I k ds = true) (ht : Tqs tq ds)
    {j : ℕ} (hj : j < k) (C : Cls T (dsF ds j)) {b : ℕ} {B : List ℕ} (ok : Gb.blkG tq mnF bs I ds b B = true) : Part T τ (blkPT B) 0 (B.length - 3) :=
  blkG_sound (tpOK_ok tp) Fb.caseN (by decide) (by norm_num) VV F ht H s hj C ok
end L22.Gb
end
#print axioms L22.Gb.blkG_ok
