import Tammes.LocInst

/-! # Three classes of corners (Init only)

A corner has the weight 3, 4 or 6 if its angle is below 90, 120 or 180 degrees on the whole box. If the weights around a vertex add up to at most 24, the angles add up to
less than 720 degrees, hence to 360 degrees. Vertices of degree 7 need corners of weight 3. -/

namespace Tammes.Loc.K

/-- the angle at `a` is below 90 degrees on the whole box -/
def acuteOk (k : Cor) : Bool := lt (far (full k.y k.dy) * far (full k.z k.dz)) (sc * (full k.x k.dx).lo)
/-- the weight of a corner; `A`: corners of weight 3, `L`: corners of weight 6 -/
def cls (A L : List N3) (f : N3) : Nat := match A.elem f with
  | true => 3
  | false => match L.elem f with
    | true => 6
    | false => 4
def clsOk (A L : List N3) (k : Cor) : Bool := match A.elem (k.a, k.b, k.c) with
  | true => acuteOk k
  | false => wideOk k || L.elem (k.a, k.b, k.c)
def shortOk (A L : List N3) (c : Nat × Nat × List Nat) : Bool := Nat.ble ((Inst.arc c.2.1 c.2.1 c.2.2).map fun p => cls A L (c.1, p)).sum 24

end Tammes.Loc.K
