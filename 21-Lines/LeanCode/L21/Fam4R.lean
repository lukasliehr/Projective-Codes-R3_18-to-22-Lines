import L21.Fam4G
import L21.Fam4RK
import L21.ForbidR

/-! # The family `Fam4`: rows with and without rim layer -/

set_option maxRecDepth 100000
noncomputable section
namespace L21.Fam4
open Lines Lines.Forbid Lines.Forbid.G Tammes Hull27
theorem vlsR : V18.Vls fdR ds := ⟨fun _ _ => rfl, by decide +kernel⟩
/-- a block of rows with `m` small maps -/
theorem blkR {τ : Equiv.Perm (Fin 42)} {T : Atlas 42} {Y : Fin 42 → V} {R g : Fin 42 → Fin 42 → ℝ} (H : IsHullA τ T (846043766 / 1000000000) Y R g) (s : Sep (846043766 / 1000000000) Y) (F : In T) {m : ℕ} {B : List ℕ} (ok : tR B = true) (hm : B.length = m + 3) : Part T τ (blkPT B) 0 m := by
  obtain ⟨j, hj, C⟩ := F.cls
  have := Gb.blkR_ok H s vlsR (by decide +kernel) L21.Fam4.ok tqs hj C ok
  rwa [hm, Nat.add_sub_cancel] at this
end L21.Fam4
end
#print axioms L21.Fam4.blkR
