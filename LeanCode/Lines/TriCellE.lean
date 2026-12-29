import Lines.TriCell
import Lines.TriCellF

/-! # Trees of states with cells, for the fast evaluator `walkCF` -/

namespace Lines.TriS
open Tammes Tammes.Loc Real Set
variable {N n : ℕ} {h : N = n + n} {c : ℝ} {M : List (Triple N)} {G : Geo} {Eh : List (Fin N × Fin N)} {C : (Fin n → V) → Prop}

/-- `shut_treeC` for `walkCF` -/
theorem shut_treeCF [NeZero N] {j0 : ℕ} {tab : List Rf} {W : List (ℕ × ℕ × ℕ × ℕ)} {qs : List Quad} {regs : List (List Iv)} {t : Nd} {B : List Iv} (geo : geoOk G = true) (tb : Cell.tabOk j0 rfOk tab = true)
    (qm : quadOk G.E qs = true) (low : lowQ n (fun e => (lb Eh).getD e (0, 0)) M W qs = true) (known : ∀ A ∈ regs, Shut h c (QC h M) M G Eh A C) (len : Nat.beq B.length G.E = true)
    (ok : walkCF G tab qs regs t B = true) : Shut h c (QC h M) M G Eh B C := shut_treeC geo tb qm low known len (by rw [← walkCF_eq]; exact ok)

/-- `shut_treeC0` for `walkCF` -/
theorem shut_treeCF0 {j0 : ℕ} {tab : List Rf} {regs : List (List Iv)} {t : Nd} {B : List Iv} (geo : geoOk G = true) (tb : Cell.tabOk j0 rfOk tab = true) (known : ∀ A ∈ regs, Shut h c (fun _ => True) M G Eh A C)
    (len : Nat.beq B.length G.E = true) (ok : walkCF G tab [] regs t B = true) : Shut h c (fun _ => True) M G Eh B C := shut_treeC0 geo tb known len (by rw [← walkCF_eq]; exact ok)
end Lines.TriS
#print axioms Lines.TriS.shut_treeCF
#print axioms Lines.TriS.shut_treeCF0
