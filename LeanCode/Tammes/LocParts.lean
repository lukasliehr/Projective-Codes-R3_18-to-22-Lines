import Tammes.LocInst

/-! # The first check of a local certificate in several parts

`ok1` is a conjunction over the edges. For many edges and many pieces it is evaluated in several modules. -/

namespace Tammes.Loc.K

theorem all_append {α : Type} {f : α → Bool} {a b : List α} (h : all f a = true) (k : all f b = true) : all f (a ++ b) = true := by
  induction a with
  | nil => exact k
  | cons x a ih =>
    simp only [all, List.cons_append, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩

/-- the part of the edges `i, ..., i + k - 1` -/
def Inst.part (D : Inst) (i k : Nat) : Bool := all (edgeOk D.m D.n D.rows) ((D.corners.drop i).take k)
def Inst.rest (D : Inst) (i : Nat) : Bool := all (edgeOk D.m D.n D.rows) (D.corners.drop i)

theorem Inst.rest_step {D : Inst} {i k : Nat} (h : D.part i k = true) (r : D.rest (i + k) = true) : D.rest i = true := by
  unfold Inst.part at h
  unfold Inst.rest at r ⊢
  rw [← List.take_append_drop k (D.corners.drop i), List.drop_drop]
  exact all_append h r

theorem Inst.ok1_of_rest {D : Inst} (h : D.rest 0 = true) : D.ok1 = true := h

end Tammes.Loc.K
