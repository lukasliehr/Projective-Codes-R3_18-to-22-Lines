import Tammes.FaceCovP
import Tammes.FaceNat

/-! # A table from the fast checks

`nodesP`, `levelsN`, `stripsN` (`Tammes/FaceTabN.lean`) in parts, put together with `Rows.app`, `levels_app`, `strips_app`. -/
noncomputable section
namespace Tammes.FaceK
open Tammes.Face Real

theorem nodesP_sound {G : Par} (H : POK G) {eu : Z} (hu : ZOK (ur G) eu) {l : List ℕ} {k0 : ℕ} (hl : k0 + l.length ≤ G.K + 1) (h : nodesP G eu l k0 = true) : Rows G l k0 := by
  unfold nodesP at h
  obtain ⟨e3, a, h⟩ := cpow_sound hu 3 zok_one h
  obtain ⟨em, b, h⟩ := cpow_sound hu.neg G.m zok_one h
  obtain ⟨z, c, h⟩ := cpow_sound b k0 zok_third h
  obtain ⟨d, e, h⟩ := cpow_sound a k0 zok_one h
  intro j hj
  have := rows_sound H.hd H.hG (by convert b using 1; ring) (by convert a using 1; push_cast; ring) l (k := k0) hl (by convert c using 1; ring) (by convert e using 1; push_cast; ring) (rowsN_ok l h) j hj
  rwa [List.getD_eq_getElem _ _ hj]
end Tammes.FaceK
