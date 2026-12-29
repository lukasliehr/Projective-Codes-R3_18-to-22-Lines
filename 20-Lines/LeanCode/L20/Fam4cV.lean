import L20.Fam4cG
import L20.Fam4cVK
import L20.ForbidV

/-! # The family `Fam4c`: the vertices in lanes -/

set_option maxRecDepth 100000
noncomputable section
namespace L20.Fam4c
open Lines Lines.Forbid Lines.Forbid.G Tammes Hull27
theorem vls : V18.Vls fd ds := ⟨fun _ _ => rfl, by decide +kernel⟩
/-- a block of rows with `m` small maps -/
theorem blkV {τ : Equiv.Perm (Fin 40)} {T : Atlas 40} {Y : Fin 40 → V} {R g : Fin 40 → Fin 40 → ℝ} (H : IsHullA τ T (841442768 / 1000000000) Y R g) (s : Sep (841442768 / 1000000000) Y) (F : In T) {m : ℕ} {B : List ℕ} (ok : tV B = true) (hm : B.length = m + 3) : Part T τ (blkPT B) 0 m := by
  obtain ⟨j, hj, C⟩ := F.cls
  have := Gb.blkV_ok H s vls L20.Fam4c.ok tqs hj C ok
  rwa [hm, Nat.add_sub_cancel] at this
end L20.Fam4c
end
#print axioms L20.Fam4c.blkV
