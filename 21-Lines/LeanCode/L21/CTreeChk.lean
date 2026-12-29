import Lines.CtfCutF
import L21.GT16x16u
import L21.GT32x32u
import L21.BT128x128
import L21.GT128x16u
import L21.GT128x32u
import L21.CTree

/-! # The kernel check of the tree of tests with the finest table 128x128, in 8 parts -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L21.CTree
open Tammes Tammes.CertK Lines.Ctf
def g0 : Gd := ⟨16, 16, T16x16u.rows, BT16x16u.dl⟩
def g1 : Gd := ⟨32, 32, T32x32u.rows, BT32x32u.dl⟩
def g2 : Gd := ⟨128, 128, T128x128.rows, BT128x128.dl⟩
def g3 : Gd := ⟨128, 16, T128x16u.rows, BT128x16u.dl⟩
def g4 : Gd := ⟨128, 32, T128x32u.rows, BT128x32u.dl⟩
/-- the nested tables -/
def Gs : List Gd := [g0, g1, g2, g3, g4]
theorem nst : nest 128 128 Gs = true := by decide +kernel
/-- the block of the first test -/
def B0 : Bs := ⟨0, 0, 0, 16, 16, 16⟩
theorem p0 : wf 128 128 Gs LS0 LT0 g0 B0 ⟨0, 16, 0, 128, 0, 128⟩ = true := by decide +kernel
theorem p1 : wf 128 128 Gs LS1 LT1 g0 B0 ⟨16, 32, 0, 128, 0, 128⟩ = true := by decide +kernel
theorem p2 : wf 128 128 Gs LS2 LT2 g0 B0 ⟨32, 48, 0, 128, 0, 128⟩ = true := by decide +kernel
theorem p3 : wf 128 128 Gs LS3 LT3 g0 B0 ⟨48, 64, 0, 128, 0, 128⟩ = true := by decide +kernel
theorem p4 : wf 128 128 Gs LS4 LT4 g0 B0 ⟨64, 80, 0, 128, 0, 128⟩ = true := by decide +kernel
theorem p5 : wf 128 128 Gs LS5 LT5 g0 B0 ⟨80, 96, 0, 128, 0, 128⟩ = true := by decide +kernel
theorem p6 : wf 128 128 Gs LS6 LT6 g0 B0 ⟨96, 112, 0, 128, 0, 128⟩ = true := by decide +kernel
theorem p7 : wf 128 128 Gs LS7 LT7 g0 B0 ⟨112, 128, 0, 128, 0, 128⟩ = true := by decide +kernel
theorem chk : wf 128 128 Gs S T g0 ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, 128, 0, 128, 0, 128⟩ = true :=
  wf_st (G' := g0) (fun _ => rfl) (by decide +kernel) (wf_nd (by decide +kernel) (wf_nd (by decide +kernel) (wf_nd (by decide +kernel) p0 p1) (wf_nd (by decide +kernel) p2 p3)) (wf_nd (by decide +kernel) (wf_nd (by decide +kernel) p4 p5) (wf_nd (by decide +kernel) p6 p7)))
end L21.CTree
end
