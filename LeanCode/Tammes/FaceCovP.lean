import Tammes.FaceCov
import Tammes.FaceTabK

/-! # Large tables: the nodes in parts -/
noncomputable section
namespace Tammes.FaceK
open Tammes.Face Real

/-- the rows `l` are the levels `k0, k0 + 1, ...` -/
def Rows (G : Par) (l : List ℕ) (k0 : ℕ) : Prop := ∀ j < l.length, RowOK G (l.getD j 0) (k0 + j)

theorem Rows.app {G : Par} {l1 l2 : List ℕ} {k0 : ℕ} (h1 : Rows G l1 k0) (h2 : Rows G l2 (k0 + l1.length)) : Rows G (l1 ++ l2) k0 := by
  intro j hj
  by_cases c : j < l1.length
  · rw [List.getD_append _ _ _ _ c]; exact h1 j c
  · rw [List.getD_append_right _ _ _ _ (not_lt.mp c)]
    have := h2 (j - l1.length) (by rw [List.length_append] at hj; omega)
    rwa [show k0 + l1.length + (j - l1.length) = k0 + j by omega] at this

/-- A table from its kernel checks, the nodes in parts too -/
theorem Tab.ofP {G : Par} {r0 : ℕ} {l : List ℕ} (par : POK G) (m0 : 0 < G.m) (K0 : 0 < G.K) (cn : G.cn < G.cd) (len : l.length = G.K)
    (hn : Rows G (r0 :: l) 0) (hl : levelsOK G (r0 :: l) 0 = true) (hs : strips G l r0 = true) (last : lastOK G ((r0 :: l).getD G.K 0) = true) : Tab G (r0 :: l) :=
  have len' : (r0 :: l).length = G.K + 1 := by rw [List.length_cons, len]
  ⟨par, m0, K0, cn, len', fun k hk => by have := hn k (by omega); rwa [zero_add] at this, fun k hk => by have := levelsOK_sound _ hl k (by omega); rwa [zero_add] at this,
    fun k hk => by have := strips_sound _ hs k (by omega); simpa using this, last⟩
end Tammes.FaceK
