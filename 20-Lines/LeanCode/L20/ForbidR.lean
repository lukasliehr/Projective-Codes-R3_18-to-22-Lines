import Lines.RimBlk
import L20.ForbidRK
import L20.ForbidFast

/-! # Small forbidden maps for 20 lines: rows with and without rim layer -/

noncomputable section
namespace L20.Gb
open Lines Lines.Forbid Lines.Forbid.G Tammes Hull27
/-- a block of rows excludes its small maps -/
theorem blkR_ok {τ : Equiv.Perm (Fin 40)} {T : Atlas 40} {Y : Fin 40 → V} {R g : Fin 40 → Fin 40 → ℝ} (H : IsHullA τ T (841442768 / 1000000000) Y R g) (s : Sep (841442768 / 1000000000) Y) {I k : ℕ} {ds : List Dg} {tq : Tq} {fd : V18.Vl} (VV : V18.Vls fd ds) (d16 : ∀ e ∈ ds, e.d < 16) (F : famOK I k ds = true) (ht : Tqs tq ds)
    {j : ℕ} (hj : j < k) (C : Cls T (dsF ds j)) {b : ℕ} {B : List ℕ} (ok : Gb.blkR tq fd I ds b B = true) : Part T τ (blkPT B) 0 (B.length - 3) :=
  Rr.blkR_sound (tpOK_ok tp) Fb.caseN (by decide) (by norm_num) (by norm_num) VV d16 F ht H s hj C ok
end L20.Gb
end
#print axioms L20.Gb.blkR_ok
