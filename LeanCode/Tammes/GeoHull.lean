import Tammes.GeoInterface

/-! # The hull of a configuration (generic `N`): supporting planes and facets.

`closedBall_interior_hull`: the origin is an inner point of the hull. `boundary_facets`: every boundary point lies in a facet, `mem_facets`: the vertices of a facet are the points of a supporting plane. -/

namespace Tammes
variable {N : ℕ}
def admissible (X : Fin N → V) : Prop := Function.Injective X ∧ ∀ i, ‖X i‖ = 1
end Tammes
namespace Tammes.Harmonic
open scoped RealInnerProductSpace
noncomputable def dot3 (x y : V) : ℝ := x 0*y 0+x 1*y 1+x 2*y 2
theorem dot3_inner (x y : V) : dot3 x y = inner ℝ x y := by
  simp only [dot3,PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]
end Tammes.Harmonic
namespace Tammes.Geo
open scoped RealInnerProductSpace
variable {N : ℕ}
noncomputable def product (Y : Fin N → V) (i j : Fin N) : ℝ := inner ℝ (Y i) (Y j)
def geomCell (Y : Fin N → V) (s : Finset (Fin N)) : Set V := convexHull ℝ (Y '' (s : Set (Fin N)))
end Tammes.Geo



/-! ### Points of the hull and edges that a supporting plane exposes -/

namespace Tammes
variable {N : ℕ}
open scoped RealInnerProductSpace
open Finset Metric
/-- A uniform lower bound on the support function gives ball containment. -/
theorem mem_hull_of_cap (X : Fin N → V) {h : ℝ}
    (cap : ∀ n : V, ‖n‖ = 1 → ∃ i, h < inner ℝ n (X i)) (y : V) (hy : ‖y‖ ≤ h) :
    y ∈ convexHull ℝ (Set.range X) := by
  by_contra no
  obtain ⟨f,b,below,above⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (Set.range X))
    (((Set.finite_range X).isCompact_convexHull ℝ).isClosed) no
  obtain ⟨i0,_⟩ := cap (EuclideanSpace.single 0 1) (by simp)
  let z := (InnerProductSpace.toDual ℝ V).symm f
  have ev (w : V) : inner ℝ z w = f w := InnerProductSpace.toDual_symm_apply
  have edge (i : Fin N) := below (X i) (subset_convexHull ℝ (Set.range X) (Set.mem_range_self i))
  have hz : z ≠ 0 := by
    intro ez
    have eh := (edge i0).trans above
    rw [← ev, ← ev, ez] at eh
    simpa using eh
  obtain ⟨i,hi⟩ := cap (‖z‖⁻¹ • z) (norm_smul_inv_norm (𝕜:=ℝ) hz)
  have hh : h < inner ℝ z (X i) / ‖z‖ := by simpa only [real_inner_smul_left, div_eq_inv_mul] using hi
  have up := (real_inner_le_norm z y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg z))
  have down := (lt_div_iff₀ (norm_pos_iff.mpr hz)).mp hh
  rw [ev] at up down
  linarith [edge i,mul_comm h ‖z‖]

theorem exposed_by_label {X : Fin N → V} (ha : admissible X) {i j : Fin N} (hij : i ≠ j) :
    inner ℝ (X i) (X j) < 1 := by
  have hd := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ha.1.ne hij)))
  rw [norm_sub_sq_real,ha.2 i,ha.2 j] at hd
  linarith

theorem edge_product_of_support {n x y : V} {h : ℝ} (hn : ‖n‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hh : 0 ≤ h) (left : h < inner ℝ n x) (right : h < inner ℝ n y) :
    2*h^2-1 < inner ℝ x y := by
  have hb := real_inner_le_norm n (x+y)
  rw [inner_add_right,hn,one_mul] at hb
  have hl : 2*h < ‖x+y‖ := by linarith
  have hs := mul_self_lt_mul_self (show 0 ≤ 2*h by linarith) hl
  have e := norm_add_sq_real x y
  rw [hx,hy] at e
  nlinarith

end Tammes

/-! ### A ball around the origin lies in the hull -/

open Finset Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Tammes
variable {N : ℕ}

/-- Compactness turns a strict directional cap into a strict margin valid in
every direction, including those supporting a face through a boundary point. -/
theorem cap_uniform {X : (Fin N → V)} (ha : admissible X) {h : ℝ}
    (cap : ∀ n : V, ‖n‖=1 → ∃ i, h < inner ℝ n (X i)) :
    ∃ ρ : ℝ, h<ρ ∧ ∀ n : V, ‖n‖=1 → ∃ i, ρ < inner ℝ n (X i) := by
  obtain ⟨i0,_⟩ := cap (EuclideanSpace.single 0 1) (by simp)
  haveI : Nonempty (Fin N) := ⟨i0⟩
  let F (n : V) := univ.sup' univ_nonempty (fun i => inner ℝ n (X i))
  have hc : Continuous F := Continuous.finset_sup'_apply univ_nonempty
    (fun i _ => continuous_id.inner continuous_const)
  have hn : (sphere (0:V) 1).Nonempty := ⟨X i0,by simpa [mem_sphere] using ha.2 i0⟩
  obtain ⟨v,hv,hmin⟩ := (isCompact_sphere (0:V) 1).exists_isMinOn hn hc.continuousOn
  obtain ⟨i,hi⟩ := cap v (by simpa [mem_sphere] using hv)
  have hF : h<F v := hi.trans_le (le_sup' (fun k => inner ℝ v (X k)) (mem_univ i))
  refine ⟨(h+F v)/2,by linarith,?_⟩
  intro n hnorm
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty (fun i => inner ℝ n (X i))
  refine ⟨j,?_⟩
  have hh : F v ≤ F n := hmin (by simpa [mem_sphere] using hnorm)
  change F n = _ at hj
  linarith only [hF,hh,hj]

theorem closedBall_interior_hull {X : (Fin N → V)} (ha : admissible X) {h : ℝ}
    (cap : ∀ n : V, ‖n‖=1 → ∃ i, h < inner ℝ n (X i)) :
    closedBall (0:V) h ⊆ interior (convexHull ℝ (Set.range X)) := by
  obtain ⟨ρ,hρ,hcap⟩ := cap_uniform ha cap
  intro y hy
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨ρ-h,sub_pos.mpr hρ,?_⟩
  intro z hz
  have hnorm : ‖y‖≤h := by simpa [mem_closedBall] using hy
  have hdist : ‖z-y‖<ρ-h := by simpa [mem_ball,dist_eq_norm] using hz
  exact mem_hull_of_cap X hcap z (by linarith only [norm_sub_norm_le z y,hnorm,hdist])

end Tammes

/-! ### Every boundary point lies in a triangle of a supporting plane -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset Metric
open scoped RealInnerProductSpace
noncomputable section

theorem frontier_normal {Y : (Fin N → V)} (hy : admissible Y) {h : ℝ} (h0 : 0 ≤ h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i, h<⟪n,Y i⟫)
    {p : V} (hp : p ∈ frontier (convexHull ℝ (Set.range Y))) :
    ∃ n : V, ‖n‖=1 ∧ h<⟪n,p⟫ ∧ ∀ i, ⟪n,Y i⟫ ≤ ⟪n,p⟫ := by
  let H := convexHull ℝ (Set.range Y)
  have inside : (interior H).Nonempty := ⟨0,closedBall_interior_hull hy cap (mem_closedBall_self h0)⟩
  obtain ⟨f,ne,bound⟩ := geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ (Set.range Y)) hp.2 inside
  let z := (InnerProductSpace.toDual ℝ V).symm f
  have ze : z ≠ 0 := by
    intro e
    apply ne
    apply (InnerProductSpace.toDual ℝ V).symm.injective
    rw [map_zero]
    exact e
  let n := ‖z‖⁻¹ • z
  have hn : ‖n‖=1 := norm_smul_inv_norm (𝕜:=ℝ) ze
  have upper (i : Fin N) : ⟪n,Y i⟫≤⟪n,p⟫ := by
    have b := bound (Y i) (subset_convexHull ℝ _ (Set.mem_range_self i))
    have ev (v : V) : ⟪z,v⟫=f v := InnerProductSpace.toDual_symm_apply
    simpa only [n,real_inner_smul_left,ev] using mul_le_mul_of_nonneg_left b (inv_nonneg.mpr (norm_nonneg z))
  obtain ⟨i,hi⟩ := cap n hn
  exact ⟨n,hn,hi.trans_le (upper i),upper⟩

theorem plane_independent {ι : Type*} [Fintype ι] (z : ι → V) (n : V) {s : ℝ} (hs : s ≠ 0)
    (hz : AffineIndependent ℝ z) (plane : ∀ i,⟪n,z i⟫=s) : LinearIndependent ℝ z := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h := congrArg (fun v : V => ⟪n,v⟫) hg
  simp only [inner_sum,real_inner_smul_right,plane,inner_zero_right,←sum_mul] at h
  have zero := (mul_eq_zero.mp h).resolve_right hs
  exact (affineIndependent_iff_of_fintype ℝ z).mp hz g zero (by rw [weightedVSub_eq_linear_combination _ zero]; exact hg)

theorem boundary_simplex {Y : (Fin N → V)} (hy : admissible Y) {h : ℝ} (h0 : 0 ≤ h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫)
    {p : V} (hp : p ∈ frontier (convexHull ℝ (Set.range Y))) :
    ∃ (n : V) (s : Finset (Fin N)), ‖n‖=1 ∧ h<⟪n,p⟫ ∧ s.card ≤ 3 ∧ p ∈ geomCell Y s ∧
      (∀ i∈s,⟪n,Y i⟫=⟪n,p⟫) ∧ ∀ i, ⟪n,Y i⟫≤⟪n,p⟫ := by
  classical
  obtain ⟨n,hn,ht,upper⟩ := frontier_normal hy h0 cap hp
  have closed := ((Set.finite_range Y).isCompact_convexHull ℝ).isClosed
  have hp' := frontier_subset_closure hp
  rw [closed.closure_eq] at hp'
  obtain ⟨ι,inst,z,w,hz,ind,pos,total,repr⟩ := eq_pos_convex_span_of_mem_convexHull hp'
  letI : Fintype ι := inst
  choose idx idxeq using (fun i : ι => hz (Set.mem_range_self i))
  let s := univ.image idx
  have loc (i : ι) : ⟪n,z i⟫≤⟪n,p⟫ := idxeq i ▸ upper (idx i)
  have price : ∑ i,w i*⟪n,z i⟫=⟪n,p⟫ := by
    simpa only [inner_sum,real_inner_smul_right] using congrArg (fun v : V => ⟪n,v⟫) repr
  have mass : ∑ i,w i*(⟪n,p⟫-⟪n,z i⟫)=0 := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,total,one_mul,price,sub_self]
  have on (i : ι) : ⟪n,z i⟫=⟪n,p⟫ := by
    have zero := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (pos j).le (sub_nonneg.mpr (loc j)))).mp mass i (mem_univ i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (pos i).ne')).symm
  have dim := (plane_independent z n (h0.trans_lt ht).ne' ind on).fintype_card_le_finrank
  have n3 : Fintype.card ι ≤ 3 := by simpa using dim
  refine ⟨n,s,hn,ht,card_image_le.trans (by simpa using n3),?_,?_,upper⟩
  · rw [←repr]
    apply (convex_convexHull ℝ _).sum_mem (fun i _ => (pos i).le) total
    intro i _
    exact subset_convexHull ℝ _ ⟨idx i,mem_image_of_mem _ (mem_univ i),idxeq i⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    rw [idxeq,on]

end
end Tammes.Geo

/-! ### The part of the hull in a supporting plane -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset
open scoped RealInnerProductSpace
noncomputable section
def onPlane (Y : (Fin N → V)) (s : Finset (Fin N)) (n : V) (d : ℝ) := s.filter fun i => ⟪n,Y i⟫=d

theorem cutFace (Y : (Fin N → V)) (s : Finset (Fin N)) (n : V) (d : ℝ) (upper : ∀ i ∈ s,⟪n,Y i⟫≤d) :
    geomCell Y (onPlane Y s n d)=geomCell Y s ∩ {p | ⟪n,p⟫=d} := by
  classical
  ext p
  constructor
  · intro hp
    have sub : (onPlane Y s n d: Set (Fin N)) ⊆ s := fun i hi => (mem_filter.mp hi).1
    refine ⟨convexHull_mono (Set.image_mono sub) hp,?_⟩
    refine (convexHull_min ?_ (convex_hyperplane ((innerSL ℝ n).isLinear) d)) hp
    rintro _ ⟨i,hi,rfl⟩; exact (mem_filter.mp hi).2
  · rintro ⟨hp,on⟩
    obtain ⟨ι,inst,z,w,hz,_,pos,total,repr⟩ := eq_pos_convex_span_of_mem_convexHull hp
    letI : Fintype ι := inst
    choose idx hs he using fun i : ι => hz (Set.mem_range_self i)
    have loc (i : ι) : ⟪n,z i⟫≤d := he i ▸ upper (idx i) (hs i)
    have sum' : ∑ i,w i*⟪n,z i⟫=d := by
      simpa only [inner_sum,real_inner_smul_right] using (congrArg (fun v : V => ⟪n,v⟫) repr).trans on
    have zero : ∑ i,w i*(d-⟪n,z i⟫)=0 := by
      simp only [mul_sub,sum_sub_distrib,←sum_mul,total,one_mul,sum',sub_self]
    have wins (i : ι) : ⟪n,z i⟫=d := by
      have each := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (pos j).le (sub_nonneg.mpr (loc j)))).mp zero i (mem_univ i)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp each).resolve_left (pos i).ne')).symm
    rw [←repr]
    apply (convex_convexHull ℝ _).sum_mem (fun i _ => (pos i).le) total
    intro i _
    exact subset_convexHull ℝ _ ⟨idx i,mem_filter.mpr ⟨hs i,(he i).symm ▸ wins i⟩,he i⟩

theorem supported_intersection (Y : (Fin N → V)) (n q : V) (d e : ℝ)
    (hn : ∀ i,⟪n,Y i⟫≤d) (hq : ∀ i,⟪q,Y i⟫≤e) :
    let S := onPlane Y univ n d; let T := onPlane Y univ q e
    geomCell Y S ∩ geomCell Y T = geomCell Y (S∩T) := by
  classical
  let S := onPlane Y univ n d
  let T := onPlane Y univ q e
  have slice : onPlane Y S q e=S∩T := by ext i; simp [onPlane,S,T,and_assoc]
  change geomCell Y S ∩ geomCell Y T=geomCell Y (S∩T)
  rw [←slice,cutFace Y S q e (fun i _ => hq i)]
  have eq := cutFace Y univ q e (fun i _ => hq i)
  have sub : geomCell Y S ⊆ geomCell Y univ := convexHull_mono (Set.image_mono (by simp))
  change geomCell Y S ∩ geomCell Y (onPlane Y univ q e)=_
  rw [eq]
  ext p
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩



end
end Tammes.Geo

/-! ### The boundary of the hull and the rays from the origin -/

namespace Tammes.Geo
variable {N : ℕ}
open Set Metric Filter
open scoped Topology RealInnerProductSpace
noncomputable section

theorem radial_boundary {Y : (Fin N → V)} (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) :
    let K := convexHull ℝ (range Y)
    ∃ F : V ≃ₜ V, F '' frontier K = sphere 0 1 ∧
      ∀ x∈frontier K,F x=‖x‖⁻¹ • x := by
  let K := convexHull ℝ (range Y)
  let B := ball (0:V) 1
  have kc : Convex ℝ K := convex_convexHull _ _
  have origin : K ∈ 𝓝 0 := mem_interior_iff_mem_nhds.mp (closedBall_interior_hull hy cap (mem_closedBall_self hh))
  have kb := NormedSpace.isVonNBounded_of_isBounded ℝ ((finite_range Y).isCompact_convexHull ℝ).isBounded
  have bc : Convex ℝ B := convex_ball 0 1
  have bo : B ∈ 𝓝 0 := ball_mem_nhds _ (by norm_num : (0:ℝ)<1)
  have bb := NormedSpace.isVonNBounded_ball ℝ V 1
  let F := gaugeRescaleHomeomorph K B kc origin kb bc bo bb
  have im : F '' frontier K=frontier B := by
    have a := image_gaugeRescaleHomeomorph_interior kc origin kb bc bo bb
    have b := image_gaugeRescaleHomeomorph_closure kc origin kb bc bo bb
    change F '' interior K=interior B at a
    change F '' closure K=closure B at b
    rw [←closure_sdiff_interior, image_sdiff F.injective, b, a, closure_sdiff_interior]
  refine ⟨F,im.trans (frontier_ball (0:V) (by norm_num : (1:ℝ) ≠ 0)),?_⟩
  intro x hx
  change (gauge K x/gauge B x) • x = _
  rw [(gauge_eq_one_iff_mem_frontier kc origin).mpr hx,gauge_unit_ball,one_div]

theorem radial_unique {Y : (Fin N → V)} (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {v : V} (hv : ‖v‖=1) :
    ∃! x : V, x ∈ frontier (convexHull ℝ (range Y)) ∧ ‖x‖⁻¹ • x=v := by
  obtain ⟨F,im,eval⟩ := radial_boundary hy hh cap
  have member : v ∈ F '' frontier (convexHull ℝ (range Y)) := by
    rw [im]; simpa using hv
  obtain ⟨p,hp,eq⟩ := member
  refine ⟨p,⟨hp,(eval p hp).symm.trans eq⟩,?_⟩
  intro p' hp'
  apply F.injective
  exact (eval _ hp'.1).trans (hp'.2.trans eq.symm)


end
end Tammes.Geo

/-! ### Gram determinants and the plane of a face -/

namespace Tammes.PhysicalFace
variable {N : ℕ}
open Matrix
open scoped RealInnerProductSpace
noncomputable section

def gram4 (u v w s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,w,v,s; w,1,u,s; v,u,1,s; s,s,s,1]
private def D (u v w : ℝ) := 1-u^2-v^2-w^2+2*u*v*w
private def P (u v w : ℝ) := (1-u)*(1-v)*(1-w)

private theorem det4 (u v w s : ℝ) :
    (gram4 u v w s).det = (1-s^2)*D u v w-2*s^2*P u v w := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  change (-1:ℝ)^0*1*(1*1*1-1*s*s-u*u*1+u*s*s+s*u*s-s*1*s)+
    (-1:ℝ)^1*w*(w*1*1-w*s*s-u*v*1+u*s*s+s*v*s-s*1*s)+
    (-1:ℝ)^2*v*(w*u*1-w*s*s-1*v*1+1*s*s+s*v*s-s*u*s)+
    (-1:ℝ)^3*s*(w*u*s-w*1*s-1*v*s+1*1*s+u*v*s-u*u*s) = _
  unfold D P
  ring

private theorem gram_singular (a : Fin 4 → V) :
    (Matrix.of (fun i j : Fin 4 => inner ℝ (a i) (a j))).det=0 := by
  let A : Matrix (Fin 4) (Fin 3) ℝ := fun i j => a i j
  have e : Matrix.of (fun i j : Fin 4 => inner ℝ (a i) (a j)) = A * A.transpose := by
    funext i j
    change inner ℝ (a i) (a j) = (A * A.transpose) i j
    rw [Matrix.mul_apply,← Harmonic.dot3_inner,Fin.sum_univ_three]
    rfl
  rw [e]
  by_contra ne
  have rank := Matrix.rank_of_det_ne_zero ne
  have low := (Matrix.rank_mul_le_left A A.transpose).trans A.rank_le_width
  simp only [Fintype.card_fin] at rank
  omega

theorem plane_identity (n x y z : V) {s : ℝ}
    (hn : ‖n‖=1) (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
    (nx : ⟪n,x⟫=s) (ny : ⟪n,y⟫=s) (nz : ⟪n,z⟫=s) :
    let u := ⟪y,z⟫; let v := ⟪x,z⟫; let w := ⟪x,y⟫
    (1-s^2)*(1-u^2-v^2-w^2+2*u*v*w)=2*s^2*(1-u)*(1-v)*(1-w) := by
  let a : Fin 4 → V := ![x,y,z,n]
  have h := gram_singular a
  have e : Matrix.of (fun i j : Fin 4 => inner ℝ (a i) (a j)) = gram4 ⟪y,z⟫ ⟪x,z⟫ ⟪x,y⟫ s := by
    funext i j
    fin_cases i <;> fin_cases j
    · change ⟪x,x⟫ = 1
      rw [real_inner_self_eq_norm_sq,hx]; norm_num
    · rfl
    · rfl
    · exact (real_inner_comm n x).trans nx
    · exact real_inner_comm x y
    · change ⟪y,y⟫ = 1
      rw [real_inner_self_eq_norm_sq,hy]; norm_num
    · rfl
    · exact (real_inner_comm n y).trans ny
    · exact real_inner_comm x z
    · exact real_inner_comm y z
    · change ⟪z,z⟫ = 1
      rw [real_inner_self_eq_norm_sq,hz]; norm_num
    · exact (real_inner_comm n z).trans nz
    · exact nx
    · exact ny
    · exact nz
    · change ⟪n,n⟫ = 1
      rw [real_inner_self_eq_norm_sq,hn]; norm_num
  rw [e,det4] at h
  dsimp only [D,P] at h
  dsimp
  linarith only [h]

end
end Tammes.PhysicalFace

/-! ### The orientation of a face -/

namespace Tammes.PhysicalFace
variable {N : ℕ}
open scoped RealInnerProductSpace
noncomputable section

def oriented (a b c : V) := a 0*(b 1*c 2-b 2*c 1)-a 1*(b 0*c 2-b 2*c 0)+a 2*(b 0*c 1-b 1*c 0)

theorem four_vectors (n a b c d : V) :
    ⟪n,d⟫ * oriented a b c = ⟪n,a⟫ * oriented d b c + ⟪n,b⟫ * oriented a d c + ⟪n,c⟫ * oriented a b d := by
  simp only [← Harmonic.dot3_inner,Harmonic.dot3,oriented]
  ring

theorem oriented_sq (a b c : V) (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) :
    (oriented a b c)^2 = 1-⟪a,b⟫^2-⟪a,c⟫^2-⟪b,c⟫^2+2*⟪a,b⟫*⟪a,c⟫*⟪b,c⟫ := by
  have detg : (oriented a b c)^2 =
    ⟪a,a⟫*⟪b,b⟫*⟪c,c⟫-⟪a,a⟫*⟪b,c⟫^2-⟪b,b⟫*⟪a,c⟫^2-⟪c,c⟫*⟪a,b⟫^2+
    2*⟪a,b⟫*⟪a,c⟫*⟪b,c⟫ := by
    simp only [← Harmonic.dot3_inner,Harmonic.dot3,oriented]
    ring
  simp only [real_inner_self_eq_norm_sq,ha,hb,hc,one_pow,mul_one,one_mul] at detg
  linarith only [detg]

def chordNumerator (a b c : V) := 1+⟪a,b⟫-⟪a,c⟫-⟪b,c⟫

theorem normal_comparison (a b c d n : V) {s : ℝ} (ha : ‖a‖=1) (hb : ‖b‖=1) (s0 : 0<s)
    (na : ⟪n,a⟫=s) (nb : ⟪n,b⟫=s) (nc : ⟪n,c⟫=s) (nd : ⟪n,d⟫≤s) (et : -1<⟪a,b⟫)
    (opp : oriented a b c*oriented a b d<0) :
    0 ≤ chordNumerator a b c/|oriented a b c| + chordNumerator a b d/|oriented a b d| := by
  let T := 1+⟪a,b⟫
  let v := (T/s) • n - a - b
  have sf : (T/s)*s=T := div_mul_cancel₀ _ s0.ne'
  have form (p : V) : ⟪v,p⟫ = (T/s)*⟪n,p⟫-⟪a,p⟫-⟪b,p⟫ := by
    simp only [v,inner_sub_left,real_inner_smul_left]
  have za : ⟪v,a⟫=0 := by rw [form,na,sf,real_inner_self_eq_norm_sq,ha,real_inner_comm a b]; dsimp [T]; ring
  have zb : ⟪v,b⟫=0 := by rw [form,nb,sf,real_inner_self_eq_norm_sq,hb]; dsimp [T]; ring
  have zc : ⟪v,c⟫=chordNumerator a b c := by rw [form,nc,sf]; rfl
  have zd : ⟪v,d⟫ ≤ chordNumerator a b d := by
    have h := mul_le_mul_of_nonneg_left nd (div_nonneg (show 0≤T by dsimp [T]; linarith only [et]) s0.le)
    rw [sf] at h
    rw [form]
    unfold chordNumerator T at *
    linarith only [h]
  have eq := four_vectors v a b c d
  rw [za,zb,zc,zero_mul,zero_add,zero_mul,zero_add] at eq
  rcases (mul_neg_iff.mp opp) with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · rw [abs_of_pos hc,abs_of_neg hd]
    have t := mul_le_mul_of_nonneg_right zd hc.le
    rw [eq] at t
    rw [div_add_div _ _ hc.ne' (neg_ne_zero.mpr hd.ne)]
    exact div_nonneg (by linarith only [t]) (mul_nonneg hc.le (neg_nonneg.mpr hd.le))
  · rw [abs_of_neg hc,abs_of_pos hd]
    have t := mul_le_mul_of_nonpos_right zd hc.le
    rw [eq] at t
    rw [div_add_div _ _ (neg_ne_zero.mpr hc.ne) hd.ne']
    exact div_nonneg (by linarith only [t]) (mul_nonneg (neg_nonneg.mpr hc.le) hd.le)
end
end Tammes.PhysicalFace

/-! ### Two facets have at most two points in common -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset
open scoped RealInnerProductSpace
noncomputable section

theorem face_orientation_ne {Y : (Fin N → V)} (hy : admissible Y) {i j k : Fin N} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {n : V} {s : ℝ} (hn : ‖n‖=1) (s0 : 0<s) (a : ⟪n,Y i⟫=s) (b : ⟪n,Y j⟫=s) (c : ⟪n,Y k⟫=s) :
    PhysicalFace.oriented (Y i) (Y j) (Y k) ≠ 0 := by
  have det := PhysicalFace.oriented_sq (Y i) (Y j) (Y k) (hy.2 _) (hy.2 _) (hy.2 _)
  have bound := PhysicalFace.plane_identity n (Y i) (Y j) (Y k) hn (hy.2 _) (hy.2 _) (hy.2 _) a b c
  dsimp only at bound
  have x := sub_pos.mpr (exposed_by_label hy ij)
  have y := sub_pos.mpr (exposed_by_label hy ik)
  have z := sub_pos.mpr (exposed_by_label hy jk)
  have p : 0 < 2*s^2*(1-⟪Y j,Y k⟫)*(1-⟪Y i,Y k⟫)*(1-⟪Y i,Y j⟫) := by positivity
  intro e
  rw [e,zero_pow (by decide : 2≠0)] at det
  have d : 1-⟪Y j,Y k⟫^2-⟪Y i,Y k⟫^2-⟪Y i,Y j⟫^2+2*⟪Y j,Y k⟫*⟪Y i,Y k⟫*⟪Y i,Y j⟫=0 := by linarith only [det]
  rw [d,mul_zero] at bound
  exact p.ne' bound.symm

theorem normal_unique {a b c n m : V} {t s : ℝ} (hn : ‖n‖=1) (hm : ‖m‖=1)
    (t0 : 0<t) (s0 : 0<s) (ori : PhysicalFace.oriented a b c ≠ 0)
    (na : ⟪n,a⟫=t) (nb : ⟪n,b⟫=t) (nc : ⟪n,c⟫=t)
    (ma : ⟪m,a⟫=s) (mb : ⟪m,b⟫=s) (mc : ⟪m,c⟫=s) : n=m ∧ t=s := by
  let w := s • n - t • m
  have vz (x : V) (y : ⟪n,x⟫=t) (z : ⟪m,x⟫=s) : ⟪w,x⟫=0 := by simp [w,inner_sub_left,real_inner_smul_left,y,z,mul_comm]
  have e := PhysicalFace.four_vectors w a b c w
  rw [vz a na ma,vz b nb mb,vz c nc mc,zero_mul,zero_mul,zero_mul,zero_add,zero_add] at e
  have w0 : w=0 := inner_self_eq_zero.mp ((mul_eq_zero.mp e).resolve_right ori)
  have hsm : s • n=t • m := sub_eq_zero.mp w0
  have st : s=t := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos s0,abs_of_pos t0,hn,hm,mul_one] using congrArg norm hsm
  rw [←st] at hsm
  exact ⟨(smul_right_injective _ s0.ne') hsm,st.symm⟩

theorem facet_overlap_card {Y : (Fin N → V)} (hy : admissible Y) {n m : V} {s t : ℝ}
    (hn : ‖n‖=1) (hm : ‖m‖=1) (hs : 0<s) (ht : 0<t) (distinct : n≠m ∨ s≠t) :
    ((onPlane Y univ n s) ∩ (onPlane Y univ m t)).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,k,a,b,c,ij,ik,jk⟩ := two_lt_card_iff.mp h
  have eqs (i : Fin N) (h : i ∈ (onPlane Y univ n s) ∩ (onPlane Y univ m t)) : ⟪n,Y i⟫=s ∧ ⟪m,Y i⟫=t := by
    simpa only [onPlane,mem_inter,mem_filter,mem_univ,true_and] using h
  obtain ⟨ia,ib⟩ := eqs i a
  obtain ⟨ja,jb⟩ := eqs j b
  obtain ⟨ka,kb⟩ := eqs k c
  have ori := face_orientation_ne hy ij ik jk hn hs ia ja ka
  have eq := normal_unique hn hm hs ht ori ia ja ka ib jb kb
  exact distinct.elim (fun v => v eq.1) (fun v => v eq.2)

end
end Tammes.Geo

/-! ### Turning a supporting plane around an edge -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset Submodule
open scoped RealInnerProductSpace
noncomputable section

theorem orthogonal_two (x y : V) : ∃ v : V, v≠0 ∧ ⟪v,x⟫=0 ∧ ⟪v,y⟫=0 := by
  classical
  let s : Finset V := {x,y}
  let K := span ℝ (s : Set V)
  have small : Module.finrank ℝ K ≤ 2 := by
    calc
      _ ≤ s.card := by simpa [K] using (finrank_span_le_card (R:=ℝ) (s : Set V))
      _ ≤ 2 := Finset.card_le_two
  have dim := K.finrank_add_finrank_orthogonal
  have vdim : Module.finrank ℝ V=3 := by simp
  rw [vdim] at dim
  have pos : 0<Module.finrank ℝ Kᗮ := by omega
  haveI : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos pos
  obtain ⟨v,hv⟩ := exists_ne (0 : Kᗮ)
  have hx : x∈K := subset_span (by simp [s])
  have hy : y∈K := subset_span (by simp [s])
  exact ⟨v,fun e => hv (Subtype.ext e),(K.mem_orthogonal' _).mp v.property x hx,
    (K.mem_orthogonal' _).mp v.property y hy⟩

structure SupportingPlane (Y : (Fin N → V)) where
  n : V
  d : ℝ
  unit : ‖n‖=1
  upper : ∀ i,⟪n,Y i⟫≤d
  attained : ∃ i,⟪n,Y i⟫=d

namespace SupportingPlane
def labels {Y : Fin N → V} (F : SupportingPlane Y) := onPlane Y univ F.n F.d
@[simp] theorem mem_labels {Y : Fin N → V} (F : SupportingPlane Y) (i : Fin N) : i∈F.labels ↔ ⟪F.n,Y i⟫=F.d := by
  simp [labels,onPlane]
theorem inhabited {Y : Fin N → V} (F : SupportingPlane Y) : F.labels.Nonempty := by
  obtain ⟨i,hi⟩ := F.attained
  exact ⟨i,(F.mem_labels i).2 hi⟩

theorem pivot {Y : (Fin N → V)} (F : SupportingPlane Y) {a : Fin N} (ha : a∈F.labels)
    (v : V) (orth : ⟪F.n,v⟫=0) (constant : ∀ i∈F.labels,⟪v,Y i⟫=⟪v,Y a⟫)
    (rises : ∃ i, ⟪v,Y a⟫<⟪v,Y i⟫) : ∃ Q : SupportingPlane Y, F.labels ⊂ Q.labels := by
  classical
  let J := univ.filter (fun i => ⟪v,Y a⟫<⟪v,Y i⟫)
  let t (i : Fin N) := (F.d-⟪F.n,Y i⟫)/(⟪v,Y i⟫-⟪v,Y a⟫)
  have memJ (i : Fin N) : i∈J ↔ ⟪v,Y a⟫<⟪v,Y i⟫ := by simp [J]
  obtain ⟨j,rj⟩ := rises
  obtain ⟨k,hk,least⟩ := exists_min_image J t ⟨j,(memJ j).mpr rj⟩
  have slope := sub_pos.mpr ((memJ k).mp hk)
  have fresh : k∉F.labels := fun h => ((memJ k).mp hk).ne (constant k h).symm
  have gap : 0<F.d-⟪F.n,Y k⟫ := sub_pos.mpr (lt_of_le_of_ne (F.upper k) (fun he => fresh ((F.mem_labels k).mpr he)))
  have tpos : 0<t k := div_pos gap slope
  let z := F.n+t k • v
  have zne : z≠0 := by
    intro ez
    have h : ⟪F.n,z⟫=1 := by simp [z,inner_add_right,real_inner_smul_right,orth,real_inner_self_eq_norm_sq,F.unit]
    rw [ez,inner_zero_right] at h; norm_num at h
  let hgt := F.d+t k*⟪v,Y a⟫
  have eval (i : Fin N) : ⟪z,Y i⟫=⟪F.n,Y i⟫+t k*⟪v,Y i⟫ := by simp [z,inner_add_left,real_inner_smul_left]
  have keep (i : Fin N) (hi : i∈F.labels) : ⟪z,Y i⟫=hgt := by rw [eval,(F.mem_labels i).mp hi,constant i hi]
  have hit : ⟪z,Y k⟫=hgt := by
    have e : t k*(⟪v,Y k⟫-⟪v,Y a⟫)=F.d-⟪F.n,Y k⟫ := div_mul_cancel₀ _ slope.ne'
    rw [eval]; dsimp [hgt]; linarith only [e]
  have ceil (i : Fin N) : ⟪z,Y i⟫≤hgt := by
    rw [eval]; dsimp [hgt]
    by_cases inc : i∈J
    · have tbound := (le_div_iff₀ (sub_pos.mpr ((memJ i).mp inc))).mp (least i inc)
      linarith only [tbound]
    · have e := mul_le_mul_of_nonneg_left (le_of_not_gt (fun h => inc ((memJ _).mpr h))) tpos.le
      linarith only [e,F.upper i]
  let Q : SupportingPlane Y := ⟨‖z‖⁻¹ • z,‖z‖⁻¹*hgt,norm_smul_inv_norm (𝕜:=ℝ) zne,
    fun i => by simpa only [real_inner_smul_left] using mul_le_mul_of_nonneg_left (ceil i) (inv_nonneg.mpr (norm_nonneg z)),
    ⟨k,by simp only [real_inner_smul_left,hit]⟩⟩
  have old : F.labels ⊆ Q.labels := by
    intro i hi
    apply (Q.mem_labels i).mpr
    change ⟪‖z‖⁻¹ • z,Y i⟫=‖z‖⁻¹*hgt
    rw [real_inner_smul_left,keep i hi]
  have new : k∈Q.labels := (Q.mem_labels k).mpr (by change ⟪‖z‖⁻¹ • z,Y k⟫=‖z‖⁻¹*hgt; rw [real_inner_smul_left,hit])
  exact ⟨Q,Finset.ssubset_iff_subset_ne.mpr ⟨old,fun eq => fresh (eq ▸ new)⟩⟩

end SupportingPlane
end
end Tammes.Geo

/-! ### The sets of the vertices of the facets -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset Metric
open scoped RealInnerProductSpace Topology
noncomputable section

namespace SupportingPlane
theorem extend_small {Y : (Fin N → V)} (F : SupportingPlane Y) {h : ℝ} (hh : 0 ≤ h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) (few : F.labels.card ≤ 2) :
    ∃ Q : SupportingPlane Y,F.labels ⊂ Q.labels := by
  classical
  obtain ⟨a,ha⟩ := F.inhabited
  have pair : ∃ b : Fin N, ∀ i∈F.labels, i=a ∨ i=b := by
    by_cases many : ∃ b∈F.labels, a≠b
    · obtain ⟨b,hb,ab⟩ := many
      refine ⟨b,fun i hi => ?_⟩
      by_contra! none
      exact (not_lt_of_ge few) (two_lt_card_iff.mpr ⟨a,b,i,ha,hb,hi,ab,Ne.symm none.1,Ne.symm none.2⟩)
    · refine ⟨a,fun i hi => Or.inl (by by_contra bad; exact many ⟨i,hi,Ne.symm bad⟩)⟩
  obtain ⟨b,hb⟩ := pair
  obtain ⟨u,un,orth,uv⟩ := orthogonal_two F.n (Y b-Y a)
  have ex : ∃ v : V, v≠0 ∧ ⟪F.n,v⟫=0 ∧ ⟪v,Y b⟫=⟪v,Y a⟫ ∧ ⟪v,Y a⟫≤0 := by
    rw [inner_sub_right,sub_eq_zero] at uv
    have o : ⟪F.n,u⟫=0 := (real_inner_comm _ _).trans orth
    by_cases sign : ⟪u,Y a⟫≤0
    · exact ⟨u,un,o,uv,sign⟩
    · exact ⟨-u,neg_ne_zero.mpr un,by simp [inner_neg_right,o],by simp [inner_neg_left,uv],
        by simp only [inner_neg_left]; linarith only [lt_of_not_ge sign]⟩
  obtain ⟨v,vn,orth,ab,sign⟩ := ex
  obtain ⟨j,c⟩ := cap (‖v‖⁻¹ • v) (norm_smul_inv_norm (𝕜:=ℝ) vn)
  rw [real_inner_smul_left] at c
  have pos : 0<⟪v,Y j⟫ := pos_of_mul_pos_right (hh.trans_lt c) (inv_nonneg.mpr (norm_nonneg v))
  apply F.pivot ha v orth _ ⟨j,sign.trans_lt pos⟩
  intro i hi
  rcases hb i hi with rfl|rfl
  · rfl
  · exact ab

theorem extends_to_facet {Y : (Fin N → V)} (F : SupportingPlane Y) {h : ℝ} (hh : 0 ≤ h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) :
    ∃ Q : SupportingPlane Y, F.labels ⊆ Q.labels ∧ 3 ≤ Q.labels.card := by
  classical
  let all := (univ : Finset (Finset (Fin N))).filter (fun s => ∃ Q : SupportingPlane Y, Q.labels=s ∧ F.labels⊆s)
  have mem (s : Finset (Fin N)) : s∈all ↔ ∃ Q : SupportingPlane Y, Q.labels=s ∧ F.labels⊆s := by simp [all]
  obtain ⟨s,sel,most⟩ := exists_max_image all Finset.card ⟨F.labels,(mem _).mpr ⟨F,rfl,Subset.rfl⟩⟩
  obtain ⟨Q,rfl,sub⟩ := (mem _).mp sel
  refine ⟨Q,sub,?_⟩
  by_contra! few
  obtain ⟨R,lt⟩ := Q.extend_small hh cap (by omega)
  have card := most R.labels ((mem _).mpr ⟨R,rfl,sub.trans (Finset.ssubset_iff_subset_ne.mp lt).1⟩)
  exact (not_lt_of_ge card) (Finset.card_lt_card lt)

theorem in_boundary {Y : (Fin N → V)} (F : SupportingPlane Y) :
    geomCell Y F.labels ⊆ frontier (convexHull ℝ (Set.range Y)) := by
  intro p hp
  have cut := cutFace Y univ F.n F.d (fun i _ => F.upper i)
  change p∈geomCell Y (onPlane Y univ F.n F.d) at hp
  rw [cut] at hp
  have base : geomCell Y univ=convexHull ℝ (Set.range Y) := by simp [geomCell]
  rw [base] at hp
  apply (mem_frontier_iff_notMem_interior hp.1).mpr
  intro inside
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
  let x := p+(ε/2) • F.n
  have hx : x∈Metric.ball p ε := by
    rw [Metric.mem_ball,dist_eq_norm]
    dsimp only [x]
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith),F.unit,mul_one]
    linarith only [hε]
  have bound : convexHull ℝ (Set.range Y) ⊆ {z | ⟪F.n,z⟫≤F.d} :=
    convexHull_min (by rintro _ ⟨i,rfl⟩; exact F.upper i) (convex_halfSpace_le ((innerSL ℝ F.n).isLinear) F.d)
  have b := bound (ball hx)
  change ⟪F.n,p+(ε/2) • F.n⟫≤F.d at b
  have on : ⟪F.n,p⟫=F.d := hp.2
  rw [inner_add_right,real_inner_smul_right,on,real_inner_self_eq_norm_sq,F.unit] at b
  linarith
end SupportingPlane

def facetSets (Y : (Fin N → V)) : Finset (Finset (Fin N)) :=
  by classical exact univ.filter fun s => 3 ≤ s.card ∧ ∃ Q : SupportingPlane Y,Q.labels=s

theorem mem_facets (Y : (Fin N → V)) (s : Finset (Fin N)) : s∈facetSets Y ↔ 3 ≤ s.card ∧ ∃ Q : SupportingPlane Y,Q.labels=s := by
  classical
  simp [facetSets]

theorem boundary_facets {Y : (Fin N → V)} (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) :
    frontier (convexHull ℝ (Set.range Y)) = ⋃ s∈facetSets Y,geomCell Y s := by
  classical
  ext p
  simp only [Set.mem_iUnion,exists_prop]
  constructor
  · intro hp
    obtain ⟨n,s,hn,_,_,inside,on,upper⟩ := boundary_simplex hy hh cap hp
    have non : s.Nonempty := by
      by_contra! e
      have emp := Finset.not_nonempty_iff_eq_empty.mp (by simpa using e)
      simp [geomCell,emp] at inside
    obtain ⟨j,hj⟩ := non
    let F : SupportingPlane Y := ⟨n,⟪n,p⟫,hn,upper,j,on j hj⟩
    obtain ⟨Q,sub,h3⟩ := F.extends_to_facet hh cap
    refine ⟨Q.labels,(mem_facets Y _).mpr ⟨h3,Q,rfl⟩,?_⟩
    have labels : (s:Set (Fin N)) ⊆ Q.labels := fun i hi => sub ((F.mem_labels i).mpr (on i hi))
    exact convexHull_mono (Set.image_mono labels) inside
  · rintro ⟨s,hs,hp⟩
    obtain ⟨Q,rfl⟩ := ((mem_facets Y s).mp hs).2
    exact Q.in_boundary hp

end
end Tammes.Geo
