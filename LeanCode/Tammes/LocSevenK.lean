import Tammes.LocHoleK
import Tammes.LocSumK

/-! # The checks of a local certificate with corners below 90 degrees (Init only)

`ok27`, `ok37` replace `ok2`, `ok3` of `Tammes/LocInst.lean`; `A`: the corners below 90 degrees (vertices of degree 7). -/

namespace Tammes.Loc.K
namespace Inst
variable (D : Inst) (A : List N3)

def corOk7 (k : Cor) : Bool := D.side k.b k.c k.x k.dx k.kx && D.side k.a k.b k.y k.dy k.ky && D.side k.a k.c k.z k.dz k.kz && cornerOk k && clsOk A D.loose k
def ok27 : Bool := Nat.blt 0 D.n && Nat.blt 0 D.q && all (fun e => D.corOk7 A e.c1 && D.corOk7 A e.c2) D.corners && ownOk 0 D.corners && all twin D.corners
def ok37 : Bool :=
  (D.corners.flatMap trs).isPerm (D.M.flatMap rot) && (D.chains.flatMap fun c => (arc c.2.1 c.2.1 c.2.2).map fun p => (c.1, p)).isPerm (D.M.flatMap rot)
    && all (shortOk A D.loose) D.chains && all (fun f => lt gap (dt D.T f.1 f.2.1 f.2.2)) D.M
    && D.M.elem D.f0 && (let S := place (D.M.flatMap rot) D.order [D.f0.1, D.f0.2.1, D.f0.2.2]; all (fun i => S.elem i) (List.range D.N))
end Inst
end Tammes.Loc.K
