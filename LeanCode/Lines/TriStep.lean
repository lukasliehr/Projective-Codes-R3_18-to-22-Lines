import Lines.TriStS
import Lines.TriLane
import Lines.TriNone

/-! # The step of `Lines/TriStK.lean` in the walk, without hypotheses

`step_ok`: `step_of_face` with the numbers of one triangle from `TriNum.face`. `shut_tree`: a tree of states with convexity cuts; `shut_tree0`: without cuts, for the form `Goes`. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Set Real
open scoped RealInnerProductSpace

/-- **one step is sound** -/
theorem step_ok {G : Geo} (geo : geoOk G = true) {tab : List Rf} (tb : tabOk tab = true) {x : ℕ → ℝ} (sys : SysG G x) : StepOk G.E (Stp.run G tab) x :=
  step_of_face (fun t => t.face) geo tb sys

variable {N n : ℕ} {h : N = n + n} {c : ℝ} {M : List (Triple N)} {G : Geo} {Eh : List (Fin N × Fin N)} {C : (Fin n → V) → Prop}

/-- **A tree of states with convexity cuts.** `regs`: the boxes at the leaves, each with its own `Shut` -/
theorem shut_tree [NeZero N] {tab : List Rf} {W : List (ℕ × ℕ × ℕ × ℕ)} {qs : List Quad} {regs : List (List Iv)} {t : Nd} {B : List Iv} (geo : geoOk G = true) (tb : tabOk tab = true)
    (qm : quadOk G.E qs = true) (low : lowQ n (fun e => (lb Eh).getD e (0, 0)) M W qs = true) (known : ∀ A ∈ regs, Shut h c (QC h M) M G Eh A C) (len : Nat.beq B.length G.E = true)
    (ok : walk G tab qs regs t B = true) : Shut h c (QC h M) M G Eh B C :=
  shut_walk (fun _ y => step_ok geo tb y) qm (fun _ _ cv _ => cuts_of low cv) known len ok

/-- **A tree of states without cuts** -/
theorem shut_tree0 {tab : List Rf} {regs : List (List Iv)} {t : Nd} {B : List Iv} (geo : geoOk G = true) (tb : tabOk tab = true) (known : ∀ A ∈ regs, Shut h c (fun _ => True) M G Eh A C)
    (len : Nat.beq B.length G.E = true) (ok : walk G tab [] regs t B = true) : Shut h c (fun _ => True) M G Eh B C :=
  shut_walk (fun _ y => step_ok geo tb y) rfl (fun _ _ _ _ q hq => by cases hq) known len ok

end Lines.TriS
#print axioms Lines.TriS.shut_tree
#print axioms Lines.TriS.shut_tree0
