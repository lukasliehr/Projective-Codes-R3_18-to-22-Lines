import L22.Fam5K
import L22.ForbidGK

/-! # The family `Fam5` for the cheaper test, Init only -/

set_option maxRecDepth 100000
noncomputable section
namespace L22.Fam5
open Lines.Forbid.G
open Tammes.FaceK (and2 force)
open Lines.Forbid (mn big)
/-- the smallest value over the degrees -/
def mnF : Vr := fun f => mn (f 0 5 12) (mn (f 1 6 16) (mn (f 2 7 6) (mn (f 3 8 1) (big))))
/-- the test of all triples of degrees that fit into a class -/
def tq : Tq := fun w p t => force (w 0) fun w0 => force (p 0) fun p0 => force (w 1) fun w1 => force (p 1) fun p1 => force (w 2) fun w2 => force (p 2) fun p2 => force (w 3) fun w3 => force (p 3) fun p3 => and2 (t w0 w0 w0 p0 p0 p0) (and2 (t w0 w0 w1 p0 p0 p1) (and2 (t w0 w0 w2 p0 p0 p2) (and2 (t w0 w0 w3 p0 p0 p3) (and2 (t w0 w1 w1 p0 p1 p1) (and2 (t w0 w1 w2 p0 p1 p2) (and2 (t w0 w1 w3 p0 p1 p3) (and2 (t w0 w2 w2 p0 p2 p2) (and2 (t w0 w2 w3 p0 p2 p3) (and2 (t w1 w1 w1 p1 p1 p1) (and2 (t w1 w1 w2 p1 p1 p2) (and2 (t w1 w1 w3 p1 p1 p3) (and2 (t w1 w2 w2 p1 p2 p2) (and2 (t w1 w2 w3 p1 p2 p3) (and2 (t w2 w2 w2 p2 p2 p2) (and2 (t w2 w2 w3 p2 p2 p3) (true))))))))))))))))
/-- the tests of a block of rows -/
def tG (B : List Nat) : Bool := Gb.blkG tq mnF 5 I ds 282 B
end L22.Fam5
