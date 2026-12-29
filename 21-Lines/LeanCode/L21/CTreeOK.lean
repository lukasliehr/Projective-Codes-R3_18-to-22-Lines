import L21.CTreeChk

/-! # The tree of tests with the finest table 128x128 is correct -/

set_option maxRecDepth 100000
noncomputable section
namespace L21.CTree
open Tammes Tammes.CertK Lines.Ctf
/-- the common value of `K m u` -/
def U : ℝ := 128 * 128 * (33543748 / 2 ^ 40)
theorem k0 : GOk (846043766 / 1000000000) U g0 := gok_of T16x16u.tab (by unfold T16x16u.par; norm_num) (by unfold U T16x16u.par FaceK.ur; norm_num) (small_sound (smallF_sound BT16x16u.s1)) (dilOK_sound (dilF_sound BT16x16u.s5))
theorem k1 : GOk (846043766 / 1000000000) U g1 := gok_of T32x32u.tab (by unfold T32x32u.par; norm_num) (by unfold U T32x32u.par FaceK.ur; norm_num) (small_sound (smallF_sound BT32x32u.s1)) (dilOK_sound (dilF_sound BT32x32u.s5))
theorem k2 : GOk (846043766 / 1000000000) U g2 := gok_of T128x128.tab (by unfold T128x128.par; norm_num) (by unfold U T128x128.par FaceK.ur; norm_num) (small_sound (smallF_sound BT128x128.s1)) (dilOK_sound (dilF_sound BT128x128.s5))
theorem k3 : GOk (846043766 / 1000000000) U g3 := gok_of T128x16u.tab (by unfold T128x16u.par; norm_num) (by unfold U T128x16u.par FaceK.ur; norm_num) (small_sound (smallF_sound BT128x16u.s1)) (dilOK_sound (dilF_sound BT128x16u.s5))
theorem k4 : GOk (846043766 / 1000000000) U g4 := gok_of T128x32u.tab (by unfold T128x32u.par; norm_num) (by unfold U T128x32u.par FaceK.ur; norm_num) (small_sound (smallF_sound BT128x32u.s1)) (dilOK_sound (dilF_sound BT128x32u.s5))
/-- **The tree is correct.** -/
theorem good : TrGood (846043766 / 1000000000) T :=
  good_of_wf (U := U) (by norm_num) (by norm_num) (by unfold U; norm_num) (T128x128.tab.lastU (by unfold T128x128.par; norm_num) (by unfold U T128x128.par FaceK.ur; norm_num))
    (by unfold Gs; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨k0, k1, k2, k3, k4⟩) nst chk (List.mem_cons_self ..)
end L21.CTree
#print axioms L21.CTree.good
end
