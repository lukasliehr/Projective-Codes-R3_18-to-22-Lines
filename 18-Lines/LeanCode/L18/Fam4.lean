import L18.Fam4K
import L18.ForbidFast

/-! # The family `Fam4` of 124 classes for 18 lines

`In T`: the numbers of the degrees of `T` are one of the 124 classes. `part`: fast rows exclude their small maps in every such map. -/

noncomputable section
namespace L18.Fam4
open Lines Lines.Forbid Tammes Hull27
theorem trs : Trs tr ds := ⟨TL, trs_ok, fun _ => rfl⟩
/-- `T` belongs to a class of the family -/
def In (T : Atlas 36) : Prop := ∃ q ∈ qs, Price.IsClass T 6 dg q
theorem In.cls {T : Atlas 36} (h : In T) : ∃ j < k, Cls T (dsF ds j) := by
  obtain ⟨q, hq, C⟩ := h
  have C := Cls.ofClass C dgOK
  have m : dsOf 6 dg q ∈ (List.range k).map (dsF ds) := by rw [same]; exact List.mem_map_of_mem hq
  obtain ⟨j, hj, e⟩ := List.mem_map.mp m
  exact ⟨j, List.mem_range.mp hj, e ▸ C⟩
theorem part {τ : Equiv.Perm (Fin 36)} {T : Atlas 36} {Y : Fin 36 → V} {R g : Fin 36 → Fin 36 → ℝ} (H : IsHullA τ T (825026957 / 1000000000) Y R g) (s : Sep (825026957 / 1000000000) Y) (F : In T) {b E m PT a : ℕ} {Ws : List ℕ}
    (co : Fb.comsF tr b E m = true) (ok : Fb.rowsF I ds b E m PT a Ws = true) : Part T τ PT a (a + Ws.length) := by
  obtain ⟨j, hj, C⟩ := F.cls
  exact Fb.partF H s L18.Fam4.ok trs hj C co ok
end L18.Fam4
end
#print axioms L18.Fam4.part
