import Lines.Forbid18B
import L21.ForbidVK
import L21.ForbidFast

/-! # Small forbidden maps for 21 lines: the vertices in lanes -/

noncomputable section
namespace L21.Gb
open Lines Lines.Forbid Lines.Forbid.G Tammes Hull27
/-- a block of rows excludes its small maps -/
theorem blkV_ok {τ : Equiv.Perm (Fin 42)} {T : Atlas 42} {Y : Fin 42 → V} {R g : Fin 42 → Fin 42 → ℝ} (H : IsHullA τ T (846043766 / 1000000000) Y R g) (s : Sep (846043766 / 1000000000) Y) {I k : ℕ} {ds : List Dg} {tq : Tq} {fd : V18.Vl} (VV : V18.Vls fd ds) (F : famOK I k ds = true) (ht : Tqs tq ds)
    {j : ℕ} (hj : j < k) (C : Cls T (dsF ds j)) {b : ℕ} {B : List ℕ} (ok : Gb.blkV tq fd I ds b B = true) : Part T τ (blkPT B) 0 (B.length - 3) :=
  blkGv_sound (tpOK_ok tp) Fb.caseN (by decide) (by norm_num) (by norm_num) VV F ht H s hj C ok
end L21.Gb
end
#print axioms L21.Gb.blkV_ok
