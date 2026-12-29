import Lines.LocRef
import L21.Map
import L21.LocK

/-! # 21 lines: local uniqueness

`IsX c X`: the lines `X` agree with the table up to `10⁻¹¹` and have exactly the 40 contacts with the inner product `± c`. Then all other coherences are smaller (`IsX.sepc`) and every set of
21 lines with coherence at most `c` near `X` is congruent to `X` (`IsX.local_unique`): the inner products on the edges of the hull may differ by `3/1000`. -/

noncomputable section
namespace L21
open Tammes Lines Tammes.Loc.K
open scoped RealInnerProductSpace

/-- the coordinates of the points and their antipodes, unit `10⁻¹²` -/
def tab : List (List Int) := LocData.inst.T
/-- the contacts -/
def cont : List (ℕ × ℕ) := LocData.inst.C
/-- the inner products of the table -/
def prod (i j : Fin 42) : ℝ := prodT tab i j

/-- `c`, `X` is the best configuration -/
abbrev IsX (c : ℝ) (X : Fin 21 → V) : Prop := RefL (N := 42) rfl tab cont 846043765503558 846043765503559 c X

theorem sep_ok : sepOk 21 tab cont 846043765503558 40 = true := by decide +kernel
theorem IsX.sepc {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : SepL c X := r.sep sep_ok
theorem IsX.card {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : {p : Fin 21 × Fin 21 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = 40 := r.contacts sep_ok

theorem IsX.local_unique {c : ℝ} {X : Fin 21 → V} (r : IsX c X) : SUniqueL h42 c X edges faces prod (3/1000) :=
  RefL.unique (D := LocData.inst) r loc1 loc2 loc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData.inst])

end L21
#print axioms L21.IsX.local_unique
