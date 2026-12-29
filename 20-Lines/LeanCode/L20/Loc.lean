import Lines.LocRef
import L20.Map00
import L20.LocK00
import L20.Map01
import L20.LocK01
import Lines.Model
import Lines.LocK
import Tammes.LocParts
import Tammes.LocInst

/-! # 20 lines: local uniqueness

`IsX c X`: the lines `X` agree with the table up to `10⁻¹¹` and have exactly the 39 contacts with the inner product `± c`. Then all other coherences are smaller (`IsX.sepc`) and every set of
20 lines with coherence at most `c` near `X` is congruent to `X` (`IsX.local_unique`): the inner products on the edges of the hull may differ by `1/4000`. -/

noncomputable section
namespace L20
open Tammes Lines Tammes.Loc.K
open scoped RealInnerProductSpace

/-- the coordinates of the points and their antipodes, unit `10⁻¹²` -/
def tab : List (List Int) := LocData00.inst.T
/-- the contacts -/
def cont : List (ℕ × ℕ) := LocData00.inst.C
/-- the inner products of the table -/
def prod (i j : Fin 40) : ℝ := prodT tab i j

/-- `c`, `X` is the best configuration -/
abbrev IsX (c : ℝ) (X : Fin 20 → V) : Prop := RefL (N := 40) rfl tab cont 841442767737342 841442767737343 c X

theorem sep_ok : sepOk 20 tab cont 841442767737342 39 = true := by decide +kernel
theorem IsX.sepc {c : ℝ} {X : Fin 20 → V} (r : IsX c X) : SepL c X := r.sep sep_ok
theorem IsX.card {c : ℝ} {X : Fin 20 → V} (r : IsX c X) : {p : Fin 20 × Fin 20 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = 39 := r.contacts sep_ok

theorem IsX.local_unique00 {c : ℝ} {X : Fin 20 → V} (r : IsX c X) : SUniqueL V00.h40 c X V00.edges V00.faces prod (1/4000) :=
  RefL.unique (D := LocData00.inst) r V00.loc1 V00.loc2 V00.loc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData00.inst])

theorem IsX.local_unique01 {c : ℝ} {X : Fin 20 → V} (r : IsX c X) : SUniqueL V01.h40 c X V01.edges V01.faces prod (1/4000) :=
  RefL.unique (D := LocData01.inst) r V01.loc1 V01.loc2 V01.loc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData01.inst])

end L20
#print axioms L20.IsX.local_unique00
#print axioms L20.IsX.local_unique01
