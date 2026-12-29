import Lines.LocRef
import L18.Map
import L18.LocK

/-! # 18 lines: local uniqueness

`IsX c X`: the lines `X` agree with the table up to `10⁻¹¹` and have exactly the 36 contacts with the inner product `± c`. Then all other coherences are smaller (`IsX.sepc`) and every set of
18 lines with coherence at most `c` near `X` is congruent to `X` (`IsX.local_unique`): the inner products on the edges of the hull may differ by `2/125`. -/

noncomputable section
namespace L18
open Tammes Lines Tammes.Loc.K
open scoped RealInnerProductSpace

/-- the coordinates of the points and their antipodes, unit `10⁻¹²` -/
def tab : List (List Int) := LocData.inst.T
/-- the contacts -/
def cont : List (ℕ × ℕ) := LocData.inst.C
/-- the inner products of the table -/
def prod (i j : Fin 36) : ℝ := prodT tab i j

/-- `c`, `X` is the best configuration -/
abbrev IsX (c : ℝ) (X : Fin 18 → V) : Prop := RefL (N := 36) rfl tab cont 825026956421288 825026956421289 c X

theorem sep_ok : sepOk 18 tab cont 825026956421288 36 = true := by decide +kernel
theorem IsX.sepc {c : ℝ} {X : Fin 18 → V} (r : IsX c X) : SepL c X := r.sep sep_ok
theorem IsX.card {c : ℝ} {X : Fin 18 → V} (r : IsX c X) : {p : Fin 18 × Fin 18 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = 36 := r.contacts sep_ok

theorem IsX.local_unique {c : ℝ} {X : Fin 18 → V} (r : IsX c X) : SUniqueL h36 c X edges faces prod (2/125) :=
  RefL.unique (D := LocData.inst) r loc1 loc2 loc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData.inst])

end L18
#print axioms L18.IsX.local_unique
