import Tammes.GeoMain

/-! # Numbers of vertices, edges and faces of the hull -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Tammes.IsHull
open Hull27 Hull27.Atlas
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} (H : IsHull T c0 Y R g)
include H

theorem reg : T.Regular := H.sphere.toRegular

/-- A hull has at least four vertices. -/
theorem four_le (h0 : 0 < N) : 4 ≤ N := by
  have h := H.reg.degree ⟨0, h0⟩
  have sub : T.nbr ⟨0, h0⟩ ⊆ univ.erase ⟨0, h0⟩ := fun u hu => mem_erase.mpr ⟨(H.reg.ne (mem_nbr.mp hu)).symm, mem_univ _⟩
  have k := card_le_card sub
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at k
  omega

/-- `6 N - 12` darts, `3 N - 6` edges `(x, u)` with `x < u`, `2 N - 4` faces -/
theorem card_darts : Fintype.card (Ends T) + 12 = 6 * N := by rw [← Regular.total_nbr]; exact H.degsum
theorem edges : Fintype.card (Seg T) + 6 = 3 * N := by have := H.card_darts; have := H.reg.edge_count; omega
theorem faces : T.surface.card + 4 = 2 * N := by
  have := H.card_darts
  have := H.reg.face_count H.reg.pure
  rw [Fintype.card_coe] at this
  omega

/-- Three times a sum over the faces is a sum over the darts: rotating the darts of all faces does not change a sum over the darts. -/
theorem sum_face {M : Type*} [AddCommMonoid M] (f : Fin N → Fin N → M) :
    ∑ e : Ends T, f e.val.2 (T.turn e.val.1 e.val.2) = ∑ e : Ends T, f e.val.1 e.val.2 :=
  Equiv.sum_comp (H.reg.step H.reg.pure) fun e : Ends T => f e.val.1 e.val.2

/-- Hull edges are not longer than the diameter of a cap and, for separated points, not shorter than the radius. -/
theorem prod_mem (h0 : 0 ≤ c0) {c : ℝ} (S : Sep c Y) {x u : Fin N} (e : T.edge x u) : ⟪Y x, Y u⟫ ∈ Set.Ioc (2 * c0 ^ 2 - 1) c :=
  ⟨H.prod_lo h0 e, S.2 x u (H.reg.ne e)⟩

end Tammes.IsHull
#print axioms Tammes.IsHull.faces
