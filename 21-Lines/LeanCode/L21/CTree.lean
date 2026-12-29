import Lines.CtfGenF
import L21.T16x16uD
import L21.T32x32uD
import L21.T128x128D
import L21.T128x16uD
import L21.T128x32uD

/-! The tree of tests with the finest table 128x128, few imports. -/

set_option maxRecDepth 100000
noncomputable section
namespace L21.CTree
ctf_tree "16x16/2x4 32x32/2x4 128x128 -x 0:2 128x16 -x 0:2 128x32" [L21.T16x16u.rows, L21.T32x32u.rows, L21.T128x128.rows, L21.T128x16u.rows, L21.T128x32u.rows]
end L21.CTree
end
