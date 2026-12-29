import L22.Fam5
import L22.Fam5GK
import L22.ForbidG

/-! # The family `Fam5` for the cheaper test -/

set_option maxRecDepth 100000
noncomputable section
namespace L22.Fam5
open Lines Lines.Forbid Lines.Forbid.G Tammes Hull27
theorem tqs : Tqs tq ds := ⟨TL, trs_ok, fun _ _ _ => rfl⟩
theorem vrs : Vrs mnF 5 ds := ⟨fun _ => rfl, by decide +kernel⟩
/-- a block of rows with `m` small maps -/
theorem blkG {τ : Equiv.Perm (Fin 44)} {T : Atlas 44} {Y : Fin 44 → V} {R g : Fin 44 → Fin 44 → ℝ} (H : IsHullA τ T (848923830 / 1000000000) Y R g) (s : Sep (848923830 / 1000000000) Y) (F : In T) {m : ℕ} {B : List ℕ} (ok : tG B = true) (hm : B.length = m + 3) : Part T τ (blkPT B) 0 m := by
  obtain ⟨j, hj, C⟩ := F.cls
  have := Gb.blkG_ok H s vrs L22.Fam5.ok tqs hj C ok
  rwa [hm, Nat.add_sub_cancel] at this
end L22.Fam5
end
#print axioms L22.Fam5.blkG
