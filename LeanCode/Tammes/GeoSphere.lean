import Tammes.GeoLink
import Tammes.GeoDarts

open scoped Classical



/-! # The hull is a triangulation of the sphere

The graph of the triangulated hull is connected (`Faceted.connected_graph`), and `V - E + F = 2` (`sphere_counts`).

### The graph of the hull is connected -/

namespace Tammes.Geo
variable {N : ℕ}
open Set Finset Metric
open scoped RealInnerProductSpace
noncomputable section

theorem boundary_connected {Y : (Fin N → V)} (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) :
    IsConnected (frontier (convexHull ℝ (range Y))) := by
  obtain ⟨F,im,_⟩ := radial_boundary hy hh cap
  have high : 1<Module.rank ℝ V := by rw [←Module.finrank_eq_rank];simp
  have conn := isConnected_sphere high (0:V) (by norm_num : (0:ℝ)≤1)
  have back : F.symm '' (_root_.Metric.sphere (0:V) 1)=frontier (convexHull ℝ (range Y)) := by
    rw [←im];ext p
    simp
  exact back ▸ conn.image _ F.symm.continuous.continuousOn

theorem Faceted.connected_graph {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) :
    Hull27.Linked ((Hull27.relation A.atlas)) (Hull27.support ((Hull27.relation A.atlas))) := by
  classical
  let G := (Hull27.relation A.atlas)
  have covered (j : Fin N) : j∈Hull27.support G := by
    obtain ⟨i,hi⟩ := A.neighbors_nonempty hy hh cap j
    exact Hull27.mem_support.mpr ⟨i,Hull27.relation_edge.mpr ((A.neighbor_iff ..).mp hi)⟩
  intro P cl x _ xP y _
  by_contra yP
  let H := frontier (convexHull ℝ (range Y))
  let T (p : Fin N → Prop) := A.tiles.filter (fun s => ∀ i∈s,p i)
  let U (p : Fin N → Prop) := ⋃ t∈T p,geomCell Y t
  have faith {t : Finset (Fin N)} (ht : t∈A.tiles) {a} (ha : a∈t) (pa : P a) : ∀ b∈t,P b := by
    intro b hb
    by_cases eq : a=b
    · exact eq ▸ pa
    · exact cl a b (covered _) (covered _) (Hull27.relation_edge.mpr (show A.adj a b from ⟨eq,t,ht,ha,hb⟩)) pa
  have closed (p) : IsClosed (U p) := (T p).finite_toSet.isClosed_biUnion (fun s _ =>
    ((s.finite_toSet.image Y).isCompact_convexHull ℝ).isClosed)
  have member {p} {v : V} : v∈U p ↔ ∃ s∈A.tiles,(∀ b∈s,p b) ∧ v∈geomCell Y s := by
    simp only [U,T,mem_iUnion,exists_prop,mem_filter]; grind
  let notP := fun i => ¬P i
  have cover : H⊆U P ∪ U notP := by
    intro z hz
    change z∈frontier _ at hz
    rw [A.boundary_tiles hy hh cap] at hz
    simp only [mem_iUnion,exists_prop] at hz
    obtain ⟨t,ht,inside⟩ := hz
    by_cases one : ∃ i∈t,P i
    · obtain ⟨i,hi,pi⟩ := one
      exact Or.inl (member.mpr ⟨t,ht,faith ht hi pi,inside⟩)
    · exact Or.inr (member.mpr ⟨t,ht,fun i hi pi => one ⟨i,hi,pi⟩,inside⟩)
  have point {j t} (ht : t∈A.tiles) (hj : j∈t) : Y j∈H ∩ geomCell Y t := by
    have inside : Y j∈geomCell Y t := subset_convexHull ℝ _ ⟨j,hj,rfl⟩
    exact ⟨A.tile_boundary hy hh cap ht inside,inside⟩
  obtain ⟨a,ha,xa⟩ := A.vertex_tile hy hh cap x
  obtain ⟨b,hb,yb⟩ := A.vertex_tile hy hh cap y
  have xhits : (H∩U P).Nonempty := ⟨Y x,(point ha xa).1,member.mpr ⟨a,ha,faith ha xa xP,(point ha xa).2⟩⟩
  have yhits : (H∩U notP).Nonempty := ⟨Y y,(point hb yb).1,member.mpr
    ⟨b,hb,fun j hj yes => yP (faith hb hj yes _ yb),(point hb yb).2⟩⟩
  have conn := (boundary_connected hy hh cap).isPreconnected
  obtain ⟨z,_,left,right⟩ := isPreconnected_closed_iff.mp conn _ _ (closed P) (closed notP) cover xhits yhits
  obtain ⟨a,ha,pa,za⟩ := member.mp left
  obtain ⟨b,hb,pb,zb⟩ := member.mp right
  have hit : z∈geomCell Y a ∩ geomCell Y b := ⟨za,zb⟩
  rw [A.tile_intersection hy hh cap ha hb] at hit
  have dis : a∩b=∅ := by
    ext i; simp only [Finset.mem_inter,Finset.notMem_empty,iff_false]
    exact fun v => pb i v.2 (pa i v.1)
  simp [dis,geomCell] at hit

end
end Tammes.Geo

/-! ### A generic direction meets one triangle -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset
open scoped RealInnerProductSpace
noncomputable section

private theorem avoid_planes {ι : Type} (g : ι → V →ₗ[ℝ] ℝ) (nz : ∀ i,∃ p,g i p≠0) (s : Finset ι) :
    ∃ v : V,∀ i∈s,g i v≠0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s fresh ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := nz i
    let bad := (insert i s).image (fun j => -g j p/g j q)
    obtain ⟨t,good⟩ := Infinite.exists_notMem_finset bad
    refine ⟨p+t • q,fun j hj => ?_⟩
    rw [map_add,map_smul,smul_eq_mul]
    intro e
    by_cases zero : g j q=0
    · rw [zero,mul_zero,add_zero] at e
      rcases mem_insert.mp hj with rfl|inside
      · exact hq zero
      · exact hp j inside e
    · apply good
      exact mem_image.mpr ⟨j,hj,(div_eq_iff zero).mpr (by linarith only [e])⟩

namespace Faceted
variable {Y : (Fin N → V)} (A : Faceted Y)

def Generic (v : V) := ∀ i j, A.adj i j → sideMap (Y i) (Y j) v≠0

theorem generic_dir (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) :
    ∃ v : V,v≠0 ∧ A.Generic v := by
  classical
  let E := Hull27.Ends A.atlas
  let g (e : E) := sideMap (Y e.val.1) (Y e.val.2)
  obtain ⟨i0,_⟩ := cap (EuclideanSpace.single 0 1) (by simp)
  have nz (e : E) : ∃ p,g e p≠0 := by
    obtain ⟨ne,f,hf,i,j⟩ := (A.edge ..).mp e.2
    obtain ⟨k,a,b,rfl⟩ := third_of_tile (A.tile_card hf) ne i j
    exact ⟨Y k,A.side_nonzero hy hh cap hf ne a b⟩
  obtain ⟨v,ok⟩ := avoid_planes g nz univ
  have good : A.Generic v := fun i j e => ok ⟨(i,j),e⟩ (mem_univ _)
  obtain ⟨j,hj⟩ := A.neighbors_nonempty hy hh cap i0
  have test := good _ _ ((A.neighbor_iff ..).mp hj)
  exact ⟨v,fun e => test (by rw [e,map_zero]),good⟩

theorem strict_tile {i j k : Fin N} {t : Finset (Fin N)} {a b c u : ℝ}
    (nz : sideMap (Y i) (Y j) (Y k)≠0) (up : 0<u) (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (inside : u • (a • Y i+b • Y j+c • Y k)∈geomCell Y t)
    (sub : t⊆{i,j,k}) : {i,j,k}⊆t := by
  have hi : i∈t := by
    by_contra miss
    have incl : t⊆{j,k} := by intro l hl; have := sub hl; simp at this ⊢;grind
    have e : sideMap (Y j) (Y k) (u • (a • Y i+b • Y j+c • Y k))=0 :=
      span_pair_side Y j k (cell_mono Y incl inside)
    rw [map_smul,map_add,map_add,map_smul,map_smul,map_smul,side_first,side_second,side_cyclic] at e
    simp [up.ne',ap.ne',nz] at e
  have hj : j∈t := by
    by_contra miss
    have incl : t⊆{k,i} := by intro l hl; have := sub hl; simp at this ⊢;grind
    have e : sideMap (Y k) (Y i) (u • (a • Y i+b • Y j+c • Y k))=0 :=
      span_pair_side Y k i (cell_mono Y incl inside)
    rw [map_smul,map_add,map_add,map_smul,map_smul,map_smul,side_first,side_second,side_cyclic,side_cyclic] at e
    simp [up.ne',bp.ne',nz] at e
  have hk : k∈t := by
    by_contra miss
    have incl : t⊆{i,j} := by intro l hl; have := sub hl; simp at this ⊢;grind
    have e : sideMap (Y i) (Y j) (u • (a • Y i+b • Y j+c • Y k))=0 :=
      span_pair_side Y i j (cell_mono Y incl inside)
    rw [map_smul,map_add,map_add,map_smul,map_smul,map_smul,side_first,side_second] at e
    simp [up.ne',cp.ne',nz] at e
  exact insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))

def hitSector (v : V) (i j k : Fin N) := 0<sideMap (Y i) (Y j) v ∧ 0<sideMap (Y k) (Y i) v

theorem sector_coeff {v : V} {i j k : Fin N} (p : A.positiveFace i j k) (hit : hitSector (Y:=Y) v i j k) :
    ∃ a b c : ℝ, 0<b ∧ 0<c ∧ v=a • Y i+b • Y j+c • Y k := by
  have e := basis_expand (Y i) (Y j) (Y k) v p.2.ne'
  exact ⟨_,_,_,div_pos ((side_cyclic (Y k) (Y i) v).symm ▸ hit.2) p.2,div_pos hit.1 p.2,e⟩

theorem unique_sector (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {v : V} {i j k l m : Fin N}
    (p : A.positiveFace i j k) (q : A.positiveFace i l m)
    (one : hitSector (Y:=Y) v i j k) (two : hitSector (Y:=Y) v i l m) :
    ({i,j,k}:Finset (Fin N))={i,l,m} := by
  obtain ⟨a,b,c,hb,hc,ex⟩ := A.sector_coeff p one
  obtain ⟨d,e,f,he,hf,ey⟩ := A.sector_coeff q two
  let z := max (-a) (-d) + 1
  have ha : 0<z+a := by dsimp [z];linarith only [le_max_left (-a) (-d)]
  have hd : 0<z+d := by dsimp [z];linarith only [le_max_right (-a) (-d)]
  let w := z • Y i+v
  have hv : w=(z+a) • Y i+b • Y j+c • Y k := by unfold w;rw [ex,add_smul z a];abel
  have hw : w=(z+d) • Y i+e • Y l+f • Y m := by unfold w;rw [ey,add_smul z d];abel
  have h1 := add_pos (add_pos ha hb) hc
  have h2 := add_pos (add_pos hd he) hf
  have a1 : (z+a+b+c)⁻¹ • w∈geomCell Y {i,j,k} :=
    hv.symm ▸ normalized_triple Y i j k ha.le hb.le hc.le h1
  have a2 : (z+d+e+f)⁻¹ • w∈geomCell Y {i,l,m} :=
    hw.symm ▸ normalized_triple Y i l m hd.le he.le hf.le h2
  have left := (tri_tile p.1)
  have right := (tri_tile q.1)
  have eq := boundary_same_ray hy hh cap (inv_pos.mpr h1) (inv_pos.mpr h2) w
    (A.tile_boundary hy hh cap left a1) (A.tile_boundary hy hh cap right a2)
  have inside : (z+a+b+c)⁻¹ • w∈geomCell Y {i,j,k} ∩ geomCell Y {i,l,m} := ⟨a1,eq.symm ▸ a2⟩
  rw [A.tile_intersection hy hh cap left right,hv] at inside
  have sub := strict_tile p.2.ne' (inv_pos.mpr h1) ha hb hc inside (inter_subset_left ..)
  exact Finset.eq_of_subset_of_card_le (sub.trans (inter_subset_right ..)) (by rw [A.tile_card left,A.tile_card right])

end Faceted
end
end Tammes.Geo

/-! ### Colourings by a half space, and Euler's formula for the hull -/

namespace Tammes.Geo.Faceted
variable {N : ℕ}
open Finset
open scoped Classical
noncomputable section

variable {Y : (Fin N → V)} (A : Faceted Y)
abbrev Half := Hull27.Ends A.atlas
def color (v : V) (d : A.Half) : Bool := decide (0<sideMap (Y d.val.1) (Y d.val.2) v)
theorem as_positive (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i))
    (d : A.Half) : A.positiveFace d.val.1 d.val.2 (A.atlas.turn d.val.1 d.val.2) :=
  A.next_spec (A.positive_exists hy hh cap d.property)

theorem runs_positive (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i))
    (r : A.atlas.Regular) (v : V) (d e : A.Half)
    (src : d.val.1=e.val.1)
    (hd : r.runs (A.color v) true d=1) (he : r.runs (A.color v) true e=1) : d=e := by
  have hp := A.pure_atlas hy hh cap
  have one (f : A.Half) (ok : r.runs (A.color v) true f=1) :
      hitSector (Y:=Y) v f.val.1 f.val.2 (A.atlas.turn f.val.1 f.val.2) := by
    simpa only [Hull27.Atlas.Regular.runs,color,hitSector,r.advance_twice hp,decide_eq_true_iff,
      ite_eq_left_iff,zero_ne_one,imp_false,not_not] using ok
  have p := A.as_positive hy hh cap d
  have q := A.as_positive hy hh cap e
  have a := one d hd; have b := one e he
  refine r.tile_source_unique hp d e ?_ src
  unfold Hull27.Atlas.tile
  rw [←src] at q b ⊢
  exact A.unique_sector hy hh cap p q a b

theorem complete_positive (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i))
    (r : A.atlas.Regular) (v : V) (vn : v≠0) (gen : A.Generic v) :
    ∃ d, r.complete (A.color v) true d=1 := by
  have hp := A.pure_atlas hy hh cap
  obtain ⟨x,⟨hx,ray⟩,_⟩ := radial_unique hy hh cap (norm_smul_inv_norm (𝕜:=ℝ) vn)
  rw [A.boundary_tiles hy hh cap] at hx
  simp only [Set.mem_iUnion,exists_prop] at hx
  obtain ⟨s,hs,inside⟩ := hx
  have existsD : ∃ d : A.Half, A.atlas.tile d=s := by
    obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp (A.tile_card hs)
    rcases A.face_or_reverse hy hh cap (A.tile_triangle ij ik jk hs) with f|g
    · refine ⟨⟨(i,j),f.1.2.2.2.1⟩,?_⟩
      change ({i,j,A.nextLabel i j}:Finset (Fin N))=_
      rw [A.unique_next (A.positive_exists hy hh cap f.1.2.2.2.1) f]
    · refine ⟨⟨(k,j),g.1.2.2.2.1⟩,?_⟩
      change ({k,j,A.nextLabel k j}:Finset (Fin N))=_
      rw [A.unique_next (A.positive_exists hy hh cap g.1.2.2.2.1) g]
      ext t;simp only [mem_insert,mem_singleton];tauto
  obtain ⟨d,ds⟩ := existsD
  have pos (e : A.Half) (eq : A.atlas.tile e=s) : A.color v e=true := by
    have member : x∈geomCell Y {e.val.1,e.val.2,A.atlas.turn e.val.1 e.val.2} := by
      change x ∈ geomCell Y (A.atlas.tile e);rwa [eq]
    have p := A.as_positive hy hh cap e
    have positive := nonneg_of_mul_nonneg_right (side_product Y _ _ _ member) p.2
    let g := sideMap (Y e.val.1) (Y e.val.2)
    have rayEq : ‖x‖⁻¹*g x=‖v‖⁻¹*g v := by
      have ev := congrArg g ray
      simp only [map_smul,smul_eq_mul] at ev
      exact ev
    have vz : 0≤g v := nonneg_of_mul_nonneg_right
      (rayEq ▸ (mul_nonneg (inv_nonneg.mpr (norm_nonneg x)) positive)) (inv_pos.mpr (norm_pos_iff.mpr vn))
    exact decide_eq_true (lt_of_le_of_ne vz (Ne.symm (gen _ _ e.2)))
  refine ⟨d,if_pos ⟨pos d ds,pos _ ((r.advances_face hp d).trans ds),?_⟩⟩
  exact pos _ ((r.advances_face hp _).trans ((r.advances_face hp d).trans ds))

theorem sphere_counts (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i))
    :
    A.atlas.Sphere ∧ (∑ i,(A.atlas.nbr i).card)+12=6*N := by
  have hp := A.pure_atlas hy hh cap
  have r := A.regular hy hh cap
  have conn : Hull27.Linked (Hull27.relation A.atlas) (Hull27.support (Hull27.relation A.atlas)) := by
    exact A.connected_graph hy hh cap
  obtain ⟨v,vn,gen⟩ := A.generic_dir hy hh cap
  obtain ⟨i0,_⟩ := cap (EuclideanSpace.single 0 1) (by simp)
  have negatives : A.Generic (-v) := by intro i j e;rw [map_neg];exact neg_ne_zero.mpr (gen _ _ e)
  have sign (d : A.Half) : A.color v d=false ↔ A.color (-v) d=true := by
    simp only [color,decide_eq_false_iff_not,decide_eq_true_eq,map_neg,neg_pos,not_lt]
    exact le_iff_lt_or_eq.trans (or_iff_left (gen _ _ d.property))
  apply r.sphere_of_darts hp i0 conn
  apply r.upper_darts hp (A.color v)
  · intro b d e src hd he
    cases b
    · apply A.runs_positive hy hh cap r (-v) d e src
      · simpa only [Hull27.Atlas.Regular.runs,sign] using hd
      · simpa only [Hull27.Atlas.Regular.runs,sign] using he
    · exact A.runs_positive hy hh cap r v d e src hd he
  · intro b
    cases b
    · obtain ⟨d,ok⟩ := A.complete_positive hy hh cap r (-v) (neg_ne_zero.mpr vn) negatives
      exact ⟨d,by simpa only [Hull27.Atlas.Regular.complete,sign] using ok⟩
    · exact A.complete_positive hy hh cap r v vn gen

end
end Tammes.Geo.Faceted
