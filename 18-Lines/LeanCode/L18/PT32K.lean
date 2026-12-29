import L18.T32x32D
import Tammes.CertPack

/-! # The packed table with 32 levels and 32 parts for all prices of stars, without Mathlib -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L18.PT32
open Tammes.CertK
pack_table 33 L18.T32x32.rows
end L18.PT32
end
