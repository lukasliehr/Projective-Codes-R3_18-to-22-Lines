import Tammes.GeoSphere
import Tammes.GeoHalf

/-! # The hull of a saturated configuration: the theorem `exists_hull` of `Tammes/GeoInterface.lean` -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Tammes
open Hull27 Geo
variable {N : ℕ}

namespace Geo.Faceted
variable {Y : Fin N → V} (A : Faceted Y)

/-- The facts about the face on the left of a dart -/
theorem half_face (hy : admissible Y) {h : ℝ} (hh : 0 ≤ h) (cap : Sat h Y) {x u : Fin N} (e : A.adj x u) :
    Half.Face (Y x) (Y u) (Y (A.nextLabel x u)) ∧ ∃ n : V, ‖n‖ = 1 ∧ h < Half.cosR (Y x) (Y u) (Y (A.nextLabel x u)) ∧
      ⟪n, Y x⟫ = Half.cosR (Y x) (Y u) (Y (A.nextLabel x u)) ∧ ⟪n, Y u⟫ = Half.cosR (Y x) (Y u) (Y (A.nextLabel x u)) ∧
      ⟪n, Y (A.nextLabel x u)⟫ = Half.cosR (Y x) (Y u) (Y (A.nextLabel x u)) ∧
      ∀ k, ⟪n, Y k⟫ ≤ Half.cosR (Y x) (Y u) (Y (A.nextLabel x u)) := by
  have p := A.next_spec (A.positive_exists hy hh cap e)
  generalize A.nextLabel x u = y at p ⊢
  have F : Half.Face (Y x) (Y u) (Y y) :=
    ⟨hy.2 _, hy.2 _, hy.2 _, exposed_by_label hy p.1.1, exposed_by_label hy p.1.2.1, exposed_by_label hy p.1.2.2.1.symm, p.2⟩
  obtain ⟨n, d, hn, hd, on, up⟩ := A.tile_plane cap (tri_tile p.1)
  have a := on x (by simp)
  have b := on u (by simp)
  have c := on y (by simp)
  obtain rfl := F.height hn (hh.trans_lt hd) a b c
  exact ⟨F, n, hn, hd, a, b, c, up⟩

end Geo.Faceted

/-- Every sum over the neighbours can be shifted by one step around the vertex. -/
theorem Hull27.Atlas.Regular.sum_turn {T : Atlas N} (r : T.Regular) {M : Type*} [AddCommMonoid M] (x : Fin N) (f : Fin N → M) :
    ∑ u ∈ T.nbr x, f (T.turn u x) = ∑ u ∈ T.nbr x, f u := by
  refine sum_nbij (fun u => T.turn u x) (fun u hu => ?_) (fun u hu v hv e => ?_) (fun u hu => ?_) fun _ _ => rfl
  · exact Atlas.mem_nbr.mpr (r.post (r.rev (Atlas.mem_nbr.mp hu)))
  · exact r.inj (r.rev (Atlas.mem_nbr.mp hu)) (r.rev (Atlas.mem_nbr.mp hv)) e
  · obtain ⟨y, a⟩ := r.pre (Atlas.mem_nbr.mp hu)
    exact ⟨y, Atlas.mem_nbr.mpr (r.rev a.edge), a.next⟩

theorem exists_hull : HullExists N := by
  intro c0 Y hh sph inj cap
  have hy : admissible Y := ⟨inj, sph⟩
  let A := chooseFacets hy hh cap
  let T := A.atlas
  let R (x u : Fin N) := Half.rad (Y x) (Y u) (Y (T.turn x u))
  let g (x u : Fin N) := Half.gam (Y x) (Y u) (Y (T.turn x u))
  have r : T.Regular := A.regular hy hh cap
  have F {x u} (e : T.edge x u) := A.half_face hy hh cap e
  obtain ⟨sphere, deg⟩ := A.sphere_counts hy hh cap
  have turn {x u} (e : T.edge x u) : T.turn u (T.turn x u) = x := (r.corner e).b.next
  have turn2 {x u} (e : T.edge x u) : T.turn (T.turn x u) x = u := (r.corner e).c.next
  have corner : ∀ x u, T.edge x u → angle ⟪Y x, Y (T.turn x u)⟫ ⟪Y u, Y x⟫ ⟪Y u, Y (T.turn x u)⟫ =
      om (R x u) (g x u) + om (R u (T.turn x u)) (g u (T.turn x u)) := fun x u e => by
    change _ = _ + om (Half.rad _ _ (Y (T.turn u (T.turn x u)))) (Half.gam _ _ (Y (T.turn u (T.turn x u))))
    rw [turn e]
    exact (F e).1.corner
  refine ⟨T, R, g, ⟨⟨fun x u e => ?_, fun x u e => (F e).1.rad_pos, fun x u e => (F e).1.rad_lt, fun x u e => ?_, fun x u e => (F e).1.gam_pos,
    fun x u e => (F e).1.gam_lt, fun x u e => ?_, fun x u e => (F e).1.prod, fun x u e => ?_, fun x => ?_,
    ⟨1, Or.inl rfl, fun x u e => by rw [one_mul]; exact (F e).1.pos⟩, corner, fun x u e => ?_⟩, sphere, ?_, deg⟩⟩
  · change Half.rad _ _ (Y (T.turn u (T.turn x u))) = _
    rw [turn e]
    exact Half.rad_rot _ _ _
  · obtain ⟨f, n, -, hd, -⟩ := F e
    exact hd.trans_eq f.cos_rad.symm
  · change _ + Half.gam _ _ (Y (T.turn u (T.turn x u))) + Half.gam _ _ (Y (T.turn (T.turn x u) x)) = _
    rw [turn e, turn2 e]
    exact (F e).1.gam_sum
  · obtain ⟨f, n, -, hd, a, b, c, up⟩ := F e
    exact Half.conv f (F (r.rev e)).1 (hh.trans_lt hd) a b c (up _)
  · have s := A.angle_darts hy hh cap x
    rw [← A.nbr_eq] at s
    rw [sum_add_distrib, ← r.sum_turn x (fun u => om (R x u) (g x u)), ← sum_add_distrib, ← s]
    refine sum_congr rfl fun u hu => ?_
    rw [add_comm]
    exact (corner u x (r.rev (Atlas.mem_nbr.mp hu))).symm
  · obtain ⟨f, n, hn, -, a, b, c, up⟩ := F e
    have k : Real.cos (R x u) = _ := f.cos_rad
    rw [k]
    exact ⟨n, hn, a, b, c, up⟩
  · exact A.connected_graph hy hh cap

end Tammes
#print axioms Tammes.exists_hull
