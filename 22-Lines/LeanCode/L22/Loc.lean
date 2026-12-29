import Lines.LocRef
import L22.Map
import L22.LocK

/-! # 22 lines: local uniqueness

`IsX c X`: the lines `X` agree with the table up to `10⁻¹¹` and have exactly the 42 contacts with the inner product `± c`. Then all other coherences are smaller (`IsX.sepc`) and every set of
22 lines with coherence at most `c` near `X` is congruent to `X` (`IsX.local_unique`): the inner products on the edges of the hull may differ by `7/10000`. -/

noncomputable section
namespace L22
open Tammes Lines Tammes.Loc.K
open scoped RealInnerProductSpace

/-- the coordinates of the points and their antipodes, unit `10⁻¹²` -/
def tab : List (List Int) := LocData.inst.T
/-- the contacts -/
def cont : List (ℕ × ℕ) := LocData.inst.C
/-- the inner products of the table -/
def prod (i j : Fin 44) : ℝ := prodT tab i j

/-- `c`, `X` is the best configuration -/
abbrev IsX (c : ℝ) (X : Fin 22 → V) : Prop := RefL (N := 44) rfl tab cont 848923829346722 848923829346723 c X

theorem sep_ok : sepOk 22 tab cont 848923829346722 42 = true := by decide +kernel
theorem IsX.sepc {c : ℝ} {X : Fin 22 → V} (r : IsX c X) : SepL c X := r.sep sep_ok
theorem IsX.card {c : ℝ} {X : Fin 22 → V} (r : IsX c X) : {p : Fin 22 × Fin 22 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = 42 := r.contacts sep_ok

theorem IsX.local_unique {c : ℝ} {X : Fin 22 → V} (r : IsX c X) : SUniqueL h44 c X edges faces prod (7/10000) :=
  RefL.unique (D := LocData.inst) r loc1 loc2 loc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData.inst])

end L22
#print axioms L22.IsX.local_unique
