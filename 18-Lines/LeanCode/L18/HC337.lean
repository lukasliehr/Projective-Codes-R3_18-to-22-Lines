import L18.HN0
import L18.HN1
import L18.HN2
import L18.HN3
import L18.HN4
import L18.HN5
import L18.HN6
import L18.HN7
import L18.HN8
import L18.HN9
import L18.HN10
import L18.HN11
import L18.HN12
import L18.HN13
import L18.HN14
import L18.HN15
import L18.HN16
import L18.HN17
import L18.HN18
import L18.HN19
import L18.HN20
import L18.HN21
import L18.HN22
import L18.HN23
import L18.HN24
import L18.HN25
import L18.HN26
import L18.HN27
import L18.HN28
import L18.HN29
import L18.HN30
import L18.HN31
import L18.HN32
import L18.HN33
import L18.HN34
import L18.HN35

/-! # 18 lines: the end boxes of map 337 of the register hold no 18 lines

The tree of map 337 leaves 36 boxes. `HN<i>` divides box `i` into cells and closes them. The labels are the labels of the register. -/

noncomputable section
namespace L18.HC337
open Tammes Lines Lines.LocK Lines.Pair

def F : ℕ := HNS.num
/-- the end boxes: minus the lower bound and the upper bound of each inner product, unit `10 ^ (-6)` -/
def cells : List (List (Rg 36)) := [mkReg HNS.edg HN0.C0.bnd, mkReg HNS.edg HN1.C0.bnd, mkReg HNS.edg HN2.C0.bnd, mkReg HNS.edg HN3.C0.bnd, mkReg HNS.edg HN4.C0.bnd, mkReg HNS.edg HN5.C0.bnd, mkReg HNS.edg HN6.C0.bnd, mkReg HNS.edg HN7.C0.bnd, mkReg HNS.edg HN8.C0.bnd, mkReg HNS.edg HN9.C0.bnd, mkReg HNS.edg HN10.C0.bnd, mkReg HNS.edg HN11.C0.bnd, mkReg HNS.edg HN12.C0.bnd, mkReg HNS.edg HN13.C0.bnd, mkReg HNS.edg HN14.C0.bnd, mkReg HNS.edg HN15.C0.bnd, mkReg HNS.edg HN16.C0.bnd, mkReg HNS.edg HN17.C0.bnd, mkReg HNS.edg HN18.C0.bnd, mkReg HNS.edg HN19.C0.bnd, mkReg HNS.edg HN20.C0.bnd, mkReg HNS.edg HN21.C0.bnd, mkReg HNS.edg HN22.C0.bnd, mkReg HNS.edg HN23.C0.bnd, mkReg HNS.edg HN24.C0.bnd, mkReg HNS.edg HN25.C0.bnd, mkReg HNS.edg HN26.C0.bnd, mkReg HNS.edg HN27.C0.bnd, mkReg HNS.edg HN28.C0.bnd, mkReg HNS.edg HN29.C0.bnd, mkReg HNS.edg HN30.C0.bnd, mkReg HNS.edg HN31.C0.bnd, mkReg HNS.edg HN32.C0.bnd, mkReg HNS.edg HN33.C0.bnd, mkReg HNS.edg HN34.C0.bnd, mkReg HNS.edg HN35.C0.bnd]
theorem none : ∀ B ∈ cells, NoneIn hN c0 1000000 (full hN (triQ 36 18 F)) B :=
  List.forall_mem_cons.2 ⟨HN0.none, List.forall_mem_cons.2 ⟨HN1.none, List.forall_mem_cons.2 ⟨HN2.none, List.forall_mem_cons.2 ⟨HN3.none, List.forall_mem_cons.2 ⟨HN4.none, List.forall_mem_cons.2 ⟨HN5.none, List.forall_mem_cons.2 ⟨HN6.none, List.forall_mem_cons.2 ⟨HN7.none, List.forall_mem_cons.2 ⟨HN8.none, List.forall_mem_cons.2 ⟨HN9.none, List.forall_mem_cons.2 ⟨HN10.none, List.forall_mem_cons.2 ⟨HN11.none, List.forall_mem_cons.2 ⟨HN12.none, List.forall_mem_cons.2 ⟨HN13.none, List.forall_mem_cons.2 ⟨HN14.none, List.forall_mem_cons.2 ⟨HN15.none, List.forall_mem_cons.2 ⟨HN16.none, List.forall_mem_cons.2 ⟨HN17.none, List.forall_mem_cons.2 ⟨HN18.none, List.forall_mem_cons.2 ⟨HN19.none, List.forall_mem_cons.2 ⟨HN20.none, List.forall_mem_cons.2 ⟨HN21.none, List.forall_mem_cons.2 ⟨HN22.none, List.forall_mem_cons.2 ⟨HN23.none, List.forall_mem_cons.2 ⟨HN24.none, List.forall_mem_cons.2 ⟨HN25.none, List.forall_mem_cons.2 ⟨HN26.none, List.forall_mem_cons.2 ⟨HN27.none, List.forall_mem_cons.2 ⟨HN28.none, List.forall_mem_cons.2 ⟨HN29.none, List.forall_mem_cons.2 ⟨HN30.none, List.forall_mem_cons.2 ⟨HN31.none, List.forall_mem_cons.2 ⟨HN32.none, List.forall_mem_cons.2 ⟨HN33.none, List.forall_mem_cons.2 ⟨HN34.none, List.forall_mem_cons.2 ⟨HN35.none, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end L18.HC337
#print axioms L18.HC337.none
