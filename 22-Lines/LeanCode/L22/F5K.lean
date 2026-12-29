import Lines.GenText
import Lines.Fam18K

/-! # 22 lines, family 5: 10 classes, the root has the degree 5, Init only

Degrees 5, 6, 7, 8, largest numbers 12, 16, 6, 1; 84 root stars `Ws` in the order of the search, 122 stars that do not occur. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L22.F5
open Lines.Gen
gen_data "VT9yqRNUccc8fp2OxroiggXQBvhgIq78GqIoVFNmFdSG0qEtt5ERRCSnciuyVTw3AfE0nC9RwF+A4jgrcVp1o57fBHchVKomhhPz//nz/zlkJnog786AtGdtya8VUw0DWtrhlbrb8v6Ttfbb5lt/eJyFNxMX+V9WZdsyXluMuE+Z89oMnQ/Tf9bvvDGT9z+O8i4JwtibasbLBj5f79/XwPix4l+P755f6+/NRTO/jmbxPEW77/93jbGm2Jx1EX7TIfCxd573vrfDwEsGTxCM/H9rbcSSoeMj2d4w4OLJ2b1T+YqLFrxRYB2Ytz8OIl6sxxixC0j1Yjln68MuV260ixeYOGS9ObcXg5DzZccYodfBdWM1PVO3/wcGHvNukPGTxaMJj1J9PEzQHWiNU3IbedMfEXQcMmiOsGrwGMELtxziT6+f2ILPrXfBtn298Ml8pkPbo9/XmfyXUR/Kpea3b9n2bwYePoAzZfWSs30GPqzjZ0uj2dkPn1bFWy4Wh9Y/mZ33yT45J6S4+EvPiNY0EP7xvN4bnbNpmS9UoWv2g2Y7BybWbp945tptrdodqdpdr9o9q9p9rDoDqDpDrjojqjpj3eY+J1p0p1Z0Z15051FaPm/K6qaadNdddDdTdLFpbrYNj6rB6uaWdPdf9A9QNnmXLocVononqF1QVJvq1z1L+Vf+KAAA"
def F : FamD := ⟨22, 8, 70368744177660, 17592186044416, 1, 1, [5, 6, 7, 8], 5, Z, G, 64, 5, 4, TB, 1023, 6826409329146190777231020557630664536649235352991601271235125380817343745649875153790623938925722665464819674586539682670561942898339637456842625926807463172182574816750083655620390086116631791330687414303798159322710925828423680, 8889000, 2697848, dict, rk⟩
def Ws : List (List Nat) := [[5, 7, 7, 7, 8], [5, 7, 7, 8, 7], [6, 7, 7, 7, 8], [6, 7, 7, 8, 7], [7, 7, 7, 7, 8], [5, 5, 5, 5, 5], [5, 5, 5, 5, 8], [5, 5, 5, 5, 6], [5, 5, 5, 7, 8], [5, 5, 5, 5, 7], [5, 5, 5, 6, 8], [5, 5, 5, 6, 6], [5, 5, 6, 5, 6], [5, 5, 6, 5, 8], [5, 5, 5, 6, 7], [5, 5, 5, 7, 7], [5, 5, 6, 5, 7], [5, 5, 6, 7, 8], [5, 5, 6, 8, 6], [5, 5, 6, 6, 8], [5, 5, 6, 8, 7], [5, 5, 7, 5, 8], [5, 5, 7, 5, 7], [5, 5, 7, 6, 8], [5, 5, 7, 7, 7], [5, 5, 7, 7, 8], [5, 5, 7, 8, 7], [5, 5, 6, 7, 7], [5, 5, 6, 7, 6], [5, 5, 6, 6, 6], [5, 5, 7, 6, 7], [5, 6, 5, 7, 8], [5, 6, 5, 6, 8], [5, 5, 6, 6, 7], [5, 6, 6, 5, 8], [5, 6, 5, 6, 6], [5, 6, 5, 7, 7], [5, 6, 6, 6, 8], [5, 6, 6, 5, 7], [5, 6, 6, 7, 8], [5, 6, 5, 6, 7], [5, 6, 6, 8, 7], [5, 6, 6, 8, 6], [5, 6, 7, 5, 8], [5, 6, 6, 7, 7], [5, 6, 7, 6, 8], [5, 6, 7, 5, 7], [5, 6, 7, 6, 7], [5, 6, 7, 7, 8], [5, 6, 7, 7, 6], [5, 6, 7, 8, 7], [5, 6, 7, 7, 7], [5, 6, 7, 8, 6], [5, 6, 8, 7, 7], [5, 6, 8, 5, 7], [5, 7, 5, 7, 8], [5, 6, 8, 6, 7], [5, 7, 6, 6, 8], [5, 7, 5, 7, 7], [5, 7, 6, 7, 8], [5, 7, 6, 8, 7], [5, 7, 7, 5, 8], [5, 7, 7, 6, 8], [5, 6, 6, 6, 6], [5, 7, 7, 7, 7], [5, 7, 6, 7, 7], [5, 7, 6, 6, 7], [5, 6, 6, 7, 6], [6, 6, 6, 7, 8], [6, 6, 6, 6, 8], [6, 6, 7, 6, 8], [6, 6, 7, 7, 7], [6, 6, 7, 7, 8], [6, 6, 7, 8, 7], [5, 6, 6, 6, 7], [6, 7, 6, 7, 8], [6, 7, 7, 6, 8], [6, 7, 7, 7, 7], [7, 7, 7, 7, 7], [6, 7, 6, 7, 7], [6, 6, 6, 7, 7], [6, 6, 7, 6, 7], [6, 6, 6, 6, 6], [6, 6, 6, 6, 7]]
end L22.F5
end
