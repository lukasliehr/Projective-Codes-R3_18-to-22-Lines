import Tammes.LocBoxK
import Tammes.LocSumK

/-! # Frames with corners below 90 degrees (Init only)

`Frame.ok7 F A` is `Frame.ok F` with the three classes of corners of `Tammes/LocSumK.lean`; `A`: the corners below 90 degrees. Needed for vertices of degree 7. -/

namespace Tammes.Loc.K
namespace Frame
variable (F : Frame) (A : List N3)

def tmOk7 (t : Tm) : Bool :=
  F.side t.k.b t.k.c t.ix t.k.x t.k.dx t.k.kx && F.side t.k.a t.k.b t.iy t.k.y t.k.dy t.k.ky && F.side t.k.a t.k.c t.iz t.k.z t.k.dz t.k.kz && cornerOk t.k &&
    clsOk A F.loose t.k
def ok7 : Bool :=
  all (fun e => F.tmOk7 A e.1 && F.tmOk7 A e.2 && Nat.beq e.2.k.b e.1.k.c && Nat.beq e.2.k.c e.1.k.b) F.es
    && (F.es.flatMap fun e => [(e.1.k.a, e.1.k.b, e.1.k.c), (e.2.k.a, e.2.k.b, e.2.k.c)]).isPerm (F.M.flatMap Inst.rot)
    && (F.chains.flatMap fun c => (Inst.arc c.2.1 c.2.1 c.2.2).map fun p => (c.1, p)).isPerm (F.M.flatMap Inst.rot)
    && all (shortOk A F.loose) F.chains
    && all (fun f => lt gap (dt F.T f.1 f.2.1 f.2.2)) F.M
    && decide (F.es.map (fun e => e.1.ix) = List.range F.E.length) && Nat.beq F.big.length F.E.length
end Frame
end Tammes.Loc.K
