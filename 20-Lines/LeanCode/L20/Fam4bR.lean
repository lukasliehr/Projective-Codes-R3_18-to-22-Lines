import L20.Fam4bG
import L20.Fam4bRK
import L20.ForbidR

/-! # The family `Fam4b`: rows with and without rim layer -/

set_option maxRecDepth 100000
noncomputable section
namespace L20.Fam4b
open Lines Lines.Forbid Lines.Forbid.G Tammes Hull27
theorem vlsR : V18.Vls fdR ds := ⟨fun _ _ => rfl, by decide +kernel⟩
/-- a block of rows with `m` small maps -/
theorem blkR {τ : Equiv.Perm (Fin 40)} {T : Atlas 40} {Y : Fin 40 → V} {R g : Fin 40 → Fin 40 → ℝ} (H : IsHullA τ T (841442768 / 1000000000) Y R g) (s : Sep (841442768 / 1000000000) Y) (F : In T) {m : ℕ} {B : List ℕ} (ok : tR B = true) (hm : B.length = m + 3) : Part T τ (blkPT B) 0 m := by
  obtain ⟨j, hj, C⟩ := F.cls
  have := Gb.blkR_ok H s vlsR (by decide +kernel) L20.Fam4b.ok tqs hj C ok
  rwa [hm, Nat.add_sub_cancel] at this
end L20.Fam4b
end
#print axioms L20.Fam4b.blkR
