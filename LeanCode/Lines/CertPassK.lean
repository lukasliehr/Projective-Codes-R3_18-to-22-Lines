import Lines.LocPassK
import Tammes.LocQuickK

/-! # Contraction passes for lines with the quick checker: checks (Init only)

`stepQ`: one pass as `stepOk` of `Lines/LocPassK.lean`, evaluated by `Tammes/LocQuickK.lean`, which is much faster in the kernel. -/

noncomputable section
namespace Lines.LocK
open Tammes.Loc.K

/-- one pass from the state `a` to the state `b` -/
def stepQ (n m : Nat) (es : List (Tm × Tm)) (a b : List Iv) (p : Ps.Pass) : Bool := (Ps.stC a fun a => p.runQ (n + n) m es a (subs b)) && all (symR n m) p.rows

/-- the interval number `x` is cut at `v`; `true`: the lower part -/
def cutAt (s : Bool) (v : Int) : Nat → List Iv → List Iv
  | _, [] => []
  | 0, d :: l => (match s with | true => ⟨d.lo, v⟩ | false => ⟨v, d.hi⟩) :: l
  | x + 1, d :: l => d :: cutAt s v x l

end Lines.LocK
