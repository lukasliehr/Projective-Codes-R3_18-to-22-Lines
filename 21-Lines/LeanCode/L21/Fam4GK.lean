import L21.Fam4K
import L21.ForbidGK

/-! # The family `Fam4` for the cheaper test, Init only -/

set_option maxRecDepth 100000
noncomputable section
namespace L21.Fam4
open Lines.Forbid.G
open Tammes.FaceK (and2 force)
open Lines.Forbid (mn big)
/-- the smallest value over the degrees -/
def mnF : Vr := fun f => mn (f 0 4 7) (mn (f 1 5 12) (mn (f 2 6 18) (mn (f 3 7 9) (mn (f 4 8 3) (mn (f 5 9 1) (big))))))
/-- the test of all triples of degrees that fit into a class -/
def tq : Tq := fun w p t => force (w 0) fun w0 => force (p 0) fun p0 => force (w 1) fun w1 => force (p 1) fun p1 => force (w 2) fun w2 => force (p 2) fun p2 => force (w 3) fun w3 => force (p 3) fun p3 => force (w 4) fun w4 => force (p 4) fun p4 => force (w 5) fun w5 => force (p 5) fun p5 => and2 (t w0 w0 w0 p0 p0 p0) (and2 (t w0 w0 w1 p0 p0 p1) (and2 (t w0 w0 w2 p0 p0 p2) (and2 (t w0 w0 w3 p0 p0 p3) (and2 (t w0 w0 w4 p0 p0 p4) (and2 (t w0 w0 w5 p0 p0 p5) (and2 (t w0 w1 w1 p0 p1 p1) (and2 (t w0 w1 w2 p0 p1 p2) (and2 (t w0 w1 w3 p0 p1 p3) (and2 (t w0 w1 w4 p0 p1 p4) (and2 (t w0 w1 w5 p0 p1 p5) (and2 (t w0 w2 w2 p0 p2 p2) (and2 (t w0 w2 w3 p0 p2 p3) (and2 (t w0 w2 w4 p0 p2 p4) (and2 (t w0 w2 w5 p0 p2 p5) (and2 (t w0 w3 w3 p0 p3 p3) (and2 (t w0 w3 w4 p0 p3 p4) (and2 (t w0 w3 w5 p0 p3 p5) (and2 (t w0 w4 w4 p0 p4 p4) (and2 (t w0 w4 w5 p0 p4 p5) (and2 (t w1 w1 w1 p1 p1 p1) (and2 (t w1 w1 w2 p1 p1 p2) (and2 (t w1 w1 w3 p1 p1 p3) (and2 (t w1 w1 w4 p1 p1 p4) (and2 (t w1 w1 w5 p1 p1 p5) (and2 (t w1 w2 w2 p1 p2 p2) (and2 (t w1 w2 w3 p1 p2 p3) (and2 (t w1 w2 w4 p1 p2 p4) (and2 (t w1 w2 w5 p1 p2 p5) (and2 (t w1 w3 w3 p1 p3 p3) (and2 (t w1 w3 w4 p1 p3 p4) (and2 (t w1 w3 w5 p1 p3 p5) (and2 (t w1 w4 w4 p1 p4 p4) (and2 (t w1 w4 w5 p1 p4 p5) (and2 (t w2 w2 w2 p2 p2 p2) (and2 (t w2 w2 w3 p2 p2 p3) (and2 (t w2 w2 w4 p2 p2 p4) (and2 (t w2 w2 w5 p2 p2 p5) (and2 (t w2 w3 w3 p2 p3 p3) (and2 (t w2 w3 w4 p2 p3 p4) (and2 (t w2 w3 w5 p2 p3 p5) (and2 (t w2 w4 w4 p2 p4 p4) (and2 (t w2 w4 w5 p2 p4 p5) (and2 (t w3 w3 w3 p3 p3 p3) (and2 (t w3 w3 w4 p3 p3 p4) (and2 (t w3 w3 w5 p3 p3 p5) (and2 (t w3 w4 w4 p3 p4 p4) (and2 (t w3 w4 w5 p3 p4 p5) (and2 (t w4 w4 w4 p4 p4 p4) (and2 (t w4 w4 w5 p4 p4 p5) (true))))))))))))))))))))))))))))))))))))))))))))))))))
/-- the tests of a block of rows -/
def tG (B : List Nat) : Bool := Gb.blkG tq mnF 4 I ds 394 B
end L21.Fam4
