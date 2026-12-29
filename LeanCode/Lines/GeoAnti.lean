import Lines.Model
import Tammes.GeoMain

/-! # The hull of antipodal points with an antipodal choice of the triangles: `Lines.exists_hullA`

A facet with more than three vertices is cut by a fan of diagonals; `Tammes.exists_hull` chooses the fans freely. Here one facet of each antipodal pair (the first in a
well-order) gets its fan, the other one the reflected fan. All theorems of `Tammes/Geo*` hold for every choice `A : Faceted Y`. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Lines
open Tammes Hull27 Geo PlanarFan
variable {N : ℕ}

/-! ## The hull for any choice of the fans (the proof of `Tammes.exists_hull`) -/
section any
variable {Y : Fin N → V} (A : Faceted Y)

def radA (x u : Fin N) : ℝ := Half.rad (Y x) (Y u) (Y (A.nextLabel x u))
def gamA (x u : Fin N) : ℝ := Half.gam (Y x) (Y u) (Y (A.nextLabel x u))

theorem isHull_of_faceted {c0 : ℝ} (hh : 0 ≤ c0) (sph : OnSphere Y) (inj : Function.Injective Y) (cap : Sat c0 Y) :
    IsHull A.atlas c0 Y (radA A) (gamA A) := by
  have hy : admissible Y := ⟨inj, sph⟩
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
  show IsHull T c0 Y R g
  refine ⟨⟨fun x u e => ?_, fun x u e => (F e).1.rad_pos, fun x u e => (F e).1.rad_lt, fun x u e => ?_, fun x u e => (F e).1.gam_pos,
    fun x u e => (F e).1.gam_lt, fun x u e => ?_, fun x u e => (F e).1.prod, fun x u e => ?_, fun x => ?_,
    ⟨1, Or.inl rfl, fun x u e => by rw [one_mul]; exact (F e).1.pos⟩, corner, fun x u e => ?_⟩, sphere, ?_, deg⟩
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

end any

/-! ## Reflection of facets and fans -/
section reflect
variable {Y : Fin N → V} {τ : Equiv.Perm (Fin N)}

theorem Anti.neg' (an : Anti τ Y) (k : Fin N) : Y k = -Y (τ k) := by rw [an.neg, neg_neg]

/-- the antipodal label set -/
def opp (τ : Equiv.Perm (Fin N)) (S : Finset (Fin N)) : Finset (Fin N) := S.image τ

theorem mem_opp (an : Anti τ Y) {S : Finset (Fin N)} {k : Fin N} : k ∈ opp τ S ↔ τ k ∈ S :=
  ⟨fun h => by obtain ⟨j, hj, rfl⟩ := mem_image.mp h; rwa [an.inv], fun h => mem_image.mpr ⟨τ k, h, an.inv k⟩⟩

theorem opp_opp (an : Anti τ Y) (S : Finset (Fin N)) : opp τ (opp τ S) = S := by
  ext k; rw [mem_opp an, mem_opp an, an.inv]

theorem opp_card (S : Finset (Fin N)) : (opp τ S).card = S.card := card_image_of_injective _ τ.injective

theorem opp_triple (i j k : Fin N) : opp τ {i, j, k} = {τ i, τ j, τ k} := by simp [opp, image_insert]

def oppPlane (an : Anti τ Y) (Q : SupportingPlane Y) : SupportingPlane Y where
  n := -Q.n
  d := Q.d
  unit := by rw [norm_neg]; exact Q.unit
  upper i := by rw [an.neg' i, inner_neg_neg]; exact Q.upper _
  attained := by
    obtain ⟨i, hi⟩ := Q.attained
    exact ⟨τ i, by rw [an.neg, inner_neg_neg]; exact hi⟩

theorem oppPlane_labels (an : Anti τ Y) (Q : SupportingPlane Y) : (oppPlane an Q).labels = opp τ Q.labels := by
  ext k
  rw [mem_opp an, SupportingPlane.mem_labels, SupportingPlane.mem_labels]
  show ⟪-Q.n, Y k⟫ = Q.d ↔ _
  rw [an.neg' k, inner_neg_neg]

theorem opp_facet (an : Anti τ Y) {S : Finset (Fin N)} (hS : S ∈ facetSets Y) : opp τ S ∈ facetSets Y := by
  obtain ⟨c, Q, q⟩ := (mem_facets Y S).mp hS
  exact (mem_facets Y _).mpr ⟨by rw [opp_card]; exact c, oppPlane an Q, by rw [oppPlane_labels, q]⟩

/-- a facet is not its own antipode, because the origin is inside -/
theorem opp_ne (an : Anti τ Y) {h : ℝ} (hh : 0 ≤ h) (cap : Sat h Y) {S : Finset (Fin N)} (hS : S ∈ facetSets Y) : opp τ S ≠ S := fun e => by
  obtain ⟨c, Q, q⟩ := (mem_facets Y S).mp hS
  obtain ⟨i, hi⟩ := cap Q.n Q.unit
  have d0 : 0 < Q.d := hh.trans_lt (hi.trans_le (Q.upper i))
  obtain ⟨k, hk⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) c)
  have a : ⟪Q.n, Y k⟫ = Q.d := (Q.mem_labels k).mp (by rw [q]; exact hk)
  have b : ⟪Q.n, Y (τ k)⟫ = Q.d := (Q.mem_labels _).mp (by rw [q]; exact (mem_opp an).mp (by rw [e]; exact hk))
  rw [an.neg, inner_neg_right, a] at b
  linarith

/-- the reflected fan -/
def oppFan (an : Anti τ Y) {S S' : Finset (Fin N)} (e : S = opp τ S') (F : FanCoordinates Y S') : FanCoordinates Y S where
  anchor := τ F.anchor
  member := by rw [e, mem_opp an, an.inv]; exact F.member
  slope k := F.slope (τ k)
  a := F.a
  b := F.b
  c := F.c
  map := -F.map
  origin := by rw [an.neg, ← F.origin]; rfl
  injective x y q := F.injective (neg_injective q)
  positive i hi := F.positive _ (by
    rw [mem_erase, e, mem_opp an] at hi
    exact mem_erase.mpr ⟨fun q => hi.1 (by rw [← q, an.inv]), hi.2⟩)
  curvature := F.curvature
  separate i hi j hj q := τ.injective (F.separate (by
    rw [mem_coe, mem_erase, e, mem_opp an] at hi
    exact mem_coe.mpr (mem_erase.mpr ⟨fun q => hi.1 (by rw [← q, an.inv]), hi.2⟩)) (by
    rw [mem_coe, mem_erase, e, mem_opp an] at hj
    exact mem_coe.mpr (mem_erase.mpr ⟨fun q => hj.1 (by rw [← q, an.inv]), hj.2⟩)) q)
  point i hi := by
    rw [mem_erase, e, mem_opp an] at hi
    have p := F.point (τ i) (mem_erase.mpr ⟨fun q => hi.1 (by rw [← q, an.inv]), hi.2⟩)
    rw [an.neg' i, ← p]; rfl

theorem oppFan_erase (an : Anti τ Y) {S S' : Finset (Fin N)} (e : S = opp τ S') (F : FanCoordinates Y S') {k : Fin N} :
    k ∈ S.erase (oppFan an e F).anchor ↔ τ k ∈ S'.erase F.anchor := by
  subst e
  rw [mem_erase, mem_erase, mem_opp an]
  exact and_congr_left fun _ => not_congr ⟨fun q => by rw [q]; exact an.inv _, fun q => by show k = τ F.anchor; rw [← q, an.inv]⟩

theorem oppFan_slopes (an : Anti τ Y) {S S' : Finset (Fin N)} (e : S = opp τ S') (F : FanCoordinates Y S') : (oppFan an e F).slopes = F.slopes := by
  ext t
  simp only [FanCoordinates.slopes, mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨τ k, (oppFan_erase an e F).mp hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨τ k, (oppFan_erase an e F).mpr (by rw [an.inv]; exact hk), by show F.slope (τ (τ k)) = _; rw [an.inv]⟩

theorem oppFan_tiles (an : Anti τ Y) {S S' : Finset (Fin N)} (e : S = opp τ S') (F : FanCoordinates Y S') {t : Finset (Fin N)} (ht : t ∈ F.tiles) :
    opp τ t ∈ (oppFan an e F).tiles := by
  obtain ⟨⟨i, j⟩, p, rfl⟩ := mem_image.mp ht
  obtain ⟨co, gap⟩ := mem_filter.mp p
  obtain ⟨hi, hj⟩ := mem_product.mp co
  refine mem_image.mpr ⟨(τ i, τ j), mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩, (opp_triple _ _ _).symm⟩
  · exact (oppFan_erase an e F).mpr (by rw [an.inv]; exact hi)
  · exact (oppFan_erase an e F).mpr (by rw [an.inv]; exact hj)
  · rw [oppFan_slopes]
    show Consecutive F.slopes (F.slope (τ (τ i))) (F.slope (τ (τ j)))
    rw [an.inv, an.inv]; exact gap

theorem oppFan_back (an : Anti τ Y) {S S' : Finset (Fin N)} (e : S = opp τ S') (F : FanCoordinates Y S') {t : Finset (Fin N)}
    (ht : t ∈ (oppFan an e F).tiles) : opp τ t ∈ F.tiles := by
  obtain ⟨⟨i, j⟩, p, rfl⟩ := mem_image.mp ht
  obtain ⟨co, gap⟩ := mem_filter.mp p
  obtain ⟨hi, hj⟩ := mem_product.mp co
  rw [oppFan_slopes] at gap
  refine mem_image.mpr ⟨(τ i, τ j), mem_filter.mpr ⟨mem_product.mpr ⟨(oppFan_erase an e F).mp hi, (oppFan_erase an e F).mp hj⟩, gap⟩, ?_⟩
  rw [opp_triple]
  show ({F.anchor, τ i, τ j} : Finset (Fin N)) = {τ (τ F.anchor), τ i, τ j}
  rw [an.inv]

/-- fans of the facets such that opposite facets have opposite fans -/
theorem exists_faceted (an : Anti τ Y) (hy : admissible Y) {h : ℝ} (hh : 0 ≤ h) (cap : Sat h Y) :
    ∃ A : Faceted Y, ∀ t ∈ A.tiles, opp τ t ∈ A.tiles := by
  let A := chooseFacets hy hh cap
  let W : Finset (Fin N) → Finset (Fin N) → Prop := WellOrderingRel
  let C (S : Finset (Fin N)) (hS : S ∈ facetSets Y) : FanCoordinates Y S :=
    if W S (opp τ S) then A.coordinates S hS else oppFan an (opp_opp an S).symm (A.coordinates (opp τ S) (opp_facet an hS))
  have pos (S hS) (w : W S (opp τ S)) : C S hS = A.coordinates S hS := if_pos w
  have neg (S hS) (w : ¬ W S (opp τ S)) : C S hS = oppFan an (opp_opp an S).symm (A.coordinates (opp τ S) (opp_facet an hS)) := if_neg w
  refine ⟨⟨A.normal, A.labels, C⟩, fun t ht => ?_⟩
  obtain ⟨S, hS, ht⟩ := (Faceted.mem_tiles _ _).mp ht
  refine (Faceted.mem_tiles _ _).mpr ⟨opp τ S, opp_facet an hS, ?_⟩
  change t ∈ (C S hS).tiles at ht
  change opp τ t ∈ (C (opp τ S) (opp_facet an hS)).tiles
  have same : ∀ S1 S2 (e : S1 = S2) h1 h2, (A.coordinates S1 h1).tiles = (A.coordinates S2 h2).tiles := by rintro S1 _ rfl _ _; rfl
  by_cases w : W S (opp τ S)
  · have w' : ¬ W (opp τ S) (opp τ (opp τ S)) := by rw [opp_opp an]; exact asymm_of WellOrderingRel w
    rw [pos S hS w] at ht
    rw [neg _ _ w']
    exact oppFan_tiles an _ _ (by rw [same _ S (opp_opp an S)]; exact ht)
  · have w' : W (opp τ S) (opp τ (opp τ S)) := by
      rw [opp_opp an]
      exact ((trichotomous_of WellOrderingRel (opp τ S) S).resolve_right (not_or.mpr ⟨opp_ne an hh cap hS, w⟩))
    rw [neg S hS w] at ht
    rw [pos _ _ w']
    exact oppFan_back an _ _ ht

/-- **The hull of antipodal points has a triangulation that is invariant under the antipodal map.** -/
theorem exists_hullA : HullExistsA N := by
  intro c0 Y τ hh sph inj cap an
  have hy : admissible Y := ⟨inj, sph⟩
  obtain ⟨A, op⟩ := exists_faceted an hy hh cap
  have adj {x u} (e : A.adj x u) : A.adj (τ x) (τ u) := by
    obtain ⟨ne, t, ht, hx, hu⟩ := e
    exact ⟨fun q => ne (τ.injective q), opp τ t, op t ht, mem_image_of_mem _ hx, mem_image_of_mem _ hu⟩
  have face {x u y} (p : A.positiveFace x u y) : A.positiveFace (τ u) (τ x) (τ y) := by
    obtain ⟨⟨a, b, c, d, e, f, t⟩, s⟩ := p
    refine ⟨⟨fun q => a (τ.injective q).symm, fun q => c (τ.injective q).symm, fun q => b (τ.injective q).symm, adj (A.adj_symm d), adj (A.adj_symm f), adj (A.adj_symm e), ?_⟩, ?_⟩
    · have := op _ t
      rwa [opp_triple, Finset.insert_comm] at this
    · rw [an.neg, an.neg, an.neg]
      refine s.trans_eq ?_
      show PhysicalFace.oriented _ _ _ = PhysicalFace.oriented _ _ _
      simp only [PhysicalFace.oriented, PiLp.neg_apply]; ring
  have turn {x u} (e : A.adj x u) : A.nextLabel (τ u) (τ x) = τ (A.nextLabel x u) :=
    A.unique_next (A.positive_exists hy hh cap (adj (A.adj_symm e))) (face (A.next_spec (A.positive_exists hy hh cap e)))
  refine ⟨A.atlas, radA A, gamA A, { isHull_of_faceted A hh sph inj cap with anti := an, map := ⟨adj, turn⟩, R_anti := fun {x u} e => ?_, g_anti := fun {x u} e => ?_ }⟩
  · unfold radA
    rw [turn e, an.neg, an.neg, an.neg]
    have d : det3 (-Y u) (-Y x) (-Y (A.nextLabel x u)) = det3 (Y x) (Y u) (Y (A.nextLabel x u)) := by
      simp only [det3, PiLp.neg_apply]; ring
    have p : Half.P (-Y u) (-Y x) (-Y (A.nextLabel x u)) = Half.P (Y x) (Y u) (Y (A.nextLabel x u)) := by
      simp only [Half.P, inner_neg_neg]; rw [real_inner_comm (Y x) (Y u)]; ring
    unfold Half.rad Half.cosR Half.G
    rw [d, p]
  · unfold gamA Half.gam
    rw [turn e, an.neg, an.neg, an.neg, InnerProductGeometry.angle_comm, ← InnerProductGeometry.angle_neg_neg]
    congr 1 <;> abel

end reflect
end Lines
#print axioms Lines.exists_hullA
