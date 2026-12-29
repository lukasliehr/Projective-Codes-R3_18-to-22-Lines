import L20.D4nM

/-! # 20 lines, family 4n: the result of the search, if the small maps of the batches do not occur -/

namespace L20.D4n
open Tammes Tammes.Hull27 Lines Lines.Gen
/-- a small map that does not occur in the family -/
def No : ℕ → Prop := NoF (F := F) Is hN
/-- the hypotheses for each triangulation of the family are enough -/
theorem tabs (k : ∀ T, Is T → Tabs fun w => ∀ ψ, ¬ Lines.Forbid.Embeds T (tau hN) (Lines.Forbid.patK w) ψ) : Tabs No := ⟨fun j a T I => (k T I).t0 j a, fun j a T I => (k T I).t1 j a, fun j a T I => (k T I).t2 j a, fun j a T I => (k T I).t3 j a, fun j a T I => (k T I).t4 j a, fun j a T I => (k T I).t5 j a, fun j a T I => (k T I).t6 j a, fun j a T I => (k T I).t7 j a, fun j a T I => (k T I).t8 j a, fun j a T I => (k T I).t9 j a, fun j a T I => (k T I).t10 j a, fun j a T I => (k T I).t11 j a, fun j a T I => (k T I).t12 j a, fun j a T I => (k T I).t13 j a, fun j a T I => (k T I).t14 j a, fun j a T I => (k T I).t15 j a, fun j a T I => (k T I).t16 j a, fun j a T I => (k T I).t17 j a, fun j a T I => (k T I).t18 j a, fun j a T I => (k T I).t19 j a, fun j a T I => (k T I).t20 j a, fun j a T I => (k T I).t21 j a, fun j a T I => (k T I).t22 j a, fun j a T I => (k T I).t23 j a, fun j a T I => (k T I).t24 j a, fun j a T I => (k T I).t25 j a, fun j a T I => (k T I).t26 j a, fun j a T I => (k T I).t27 j a, fun j a T I => (k T I).t28 j a, fun j a T I => (k T I).t29 j a, fun j a T I => (k T I).t30 j a, fun j a T I => (k T I).t31 j a, fun j a T I => (k T I).t32 j a, fun j a T I => (k T I).t33 j a, fun j a T I => (k T I).t34 j a, fun j a T I => (k T I).t35 j a, fun j a T I => (k T I).t36 j a, fun j a T I => (k T I).t37 j a, fun j a T I => (k T I).t38 j a, fun j a T I => (k T I).t39 j a, fun j a T I => (k T I).t40 j a, fun j a T I => (k T I).t41 j a, fun j a T I => (k T I).t42 j a, fun j a T I => (k T I).t43 j a, fun j a T I => (k T I).t44 j a, fun j a T I => (k T I).t45 j a, fun j a T I => (k T I).t46 j a, fun j a T I => (k T I).t47 j a, fun j a T I => (k T I).t48 j a, fun j a T I => (k T I).t49 j a, fun j a T I => (k T I).t50 j a, fun j a T I => (k T I).t51 j a⟩
/-- **Every triangulation of the family is one of the maps `reg`, or one of the stars `Ws` occurs in it.** Premise: one of the rims `Rs` or one of these stars occurs. -/
theorem result (t : Tabs No) {T : Atlas 40} (I : Is T) (c : (∃ W ∈ Rs, Occ T W) ∨ Some1 Ws T) : OneOf (F := F) hN reg T ∨ Some1 Ws T := DvR.searchLev ok dis (all t maps) I c
end L20.D4n
#print axioms L20.D4n.result
