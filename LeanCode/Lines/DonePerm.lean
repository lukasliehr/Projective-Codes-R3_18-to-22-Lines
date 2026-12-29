import Lines.OutCover18

/-! # A set of excluded maps in another order than the register

`Done.perm`: as `Done.pick`, but the certificates `A` stand in another order; `p` tells for every number of the mask `m` where its map stands in `A`. -/

noncomputable section
namespace Lines
open Tammes Hull27 Lines.Pair
variable {n N : ℕ} [NeZero N] {h : N = n + n} {c0 : ℝ} {L A : List ℕ} {m : ℕ}

theorem Done.perm (k : ∀ F ∈ A, SOutL h c0 (mapL h F)) (p : List ℕ) (e : eqQ (Lines.pick m L) (p.filterMap fun i => A[i]?) = true) : Done h c0 L m :=
  Done.pick (A := p.filterMap fun i => A[i]?) (fun F hF => by
    obtain ⟨i, _, q⟩ := List.mem_filterMap.mp hF
    exact k F (List.mem_of_getElem? q)) e
end Lines
end
#print axioms Lines.Done.perm
