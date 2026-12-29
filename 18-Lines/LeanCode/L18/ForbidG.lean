import Lines.ForbidG9
import L18.ForbidGK
import L18.ForbidFast

/-! # Small forbidden maps for 18 lines: the cheaper test -/

noncomputable section
namespace L18.Gb
open Lines Lines.Forbid Lines.Forbid.G Tammes Hull27
/-- a block of rows excludes its small maps -/
theorem blkG_ok {τ : Equiv.Perm (Fin 36)} {T : Atlas 36} {Y : Fin 36 → V} {R g : Fin 36 → Fin 36 → ℝ} (H : IsHullA τ T (825026957 / 1000000000) Y R g) (s : Sep (825026957 / 1000000000) Y) {I k : ℕ} {ds : List Dg} {tq : Tq} {mnF : Vr} {bs : ℕ} (VV : Vrs mnF bs ds) (F : famOK I k ds = true) (ht : Tqs tq ds)
    {j : ℕ} (hj : j < k) (C : Cls T (dsF ds j)) {b : ℕ} {B : List ℕ} (ok : Gb.blkG tq mnF bs I ds b B = true) : Part T τ (blkPT B) 0 (B.length - 3) :=
  blkG_sound (tpOK_ok tp) Fb.caseN (by decide) (by norm_num) VV F ht H s hj C ok
end L18.Gb
end
#print axioms L18.Gb.blkG_ok
