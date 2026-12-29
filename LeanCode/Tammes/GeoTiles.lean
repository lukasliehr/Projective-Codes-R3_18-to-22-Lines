import Tammes.GeoFan



/-! # Two triangles at every edge of the hull

`Faceted.two_incident`: every edge of the triangulated hull belongs to exactly two triangles, which lie on different sides of it.

### The cones over the sides of a triangle -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset
open scoped RealInnerProductSpace
noncomputable section

def sideMap (a b : V) : V →ₗ[ℝ] ℝ where
  toFun := PhysicalFace.oriented a b
  map_add' v w := by simp [PhysicalFace.oriented]; ring
  map_smul' c v := by simp [PhysicalFace.oriented]; ring
theorem side_first (a b : V) : sideMap a b a=0 := by change PhysicalFace.oriented a b a=0; unfold PhysicalFace.oriented; ring
theorem side_second (a b : V) : sideMap a b b=0 := by change PhysicalFace.oriented a b b=0; unfold PhysicalFace.oriented; ring
theorem side_cyclic (a b c : V) : sideMap b c a = sideMap a b c := by change PhysicalFace.oriented _ _ _ = PhysicalFace.oriented _ _ _; unfold PhysicalFace.oriented; ring
theorem span_pair_side (Y : (Fin N → V)) (i j : Fin N) :
    geomCell Y {i,j} ⊆ {x | sideMap (Y i) (Y j) x=0} := by
  apply convexHull_min _ (convex_hyperplane ((sideMap _ _).isLinear) 0)
  rintro _ ⟨l,hl,rfl⟩
  simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl
  · exact side_first _ _
  · exact side_second _ _

theorem basis_expand (a b c d : V) (nz : sideMap a b c ≠ 0) :
    d=(sideMap d b c/sideMap a b c) • a+(sideMap a d c/sideMap a b c) • b+(sideMap a b d/sideMap a b c) • c := by
  apply ext_inner_left ℝ
  intro n
  simp only [inner_add_right,real_inner_smul_right]
  have e := PhysicalFace.four_vectors n a b c d
  change ⟪n,d⟫*sideMap a b c=⟪n,a⟫*sideMap d b c+⟪n,b⟫*sideMap a d c+⟪n,c⟫*sideMap a b d at e
  field_simp [nz]
  linarith only [e]

theorem normalize_scale (x : V) {t : ℝ} (ht : 0<t) :
    ‖t • x‖⁻¹ • (t • x) = ‖x‖⁻¹ • x := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]

theorem boundary_same_ray {Y : (Fin N → V)} (hy : admissible Y) {h : ℝ} (hh : 0≤h) (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) (v : V)
    (sa : a • v∈frontier (convexHull ℝ (Set.range Y))) (sb : b • v∈frontier (convexHull ℝ (Set.range Y))) :
    a • v=b • v := by
  obtain ⟨F,_,rule⟩ := radial_boundary hy hh cap
  apply F.injective
  rw [rule _ sa,rule _ sb,normalize_scale _ ha,normalize_scale _ hb]

theorem Faceted.tile_boundary {Y : Fin N → V} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {s} (hs : s∈A.tiles) :
    geomCell Y s ⊆ frontier (convexHull ℝ (Set.range Y)) := by
  rw [A.boundary_tiles hy hh cap]
  exact Set.subset_iUnion_of_subset s (Set.subset_iUnion_of_subset hs (Set.Subset.rfl))

theorem normalized_triple (Y : (Fin N → V)) (i j k : Fin N) {a b c : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (ht : 0<a+b+c) :
    (a+b+c)⁻¹ • (a • Y i+b • Y j+c • Y k) ∈ geomCell Y {i,j,k} := by
  let t := a+b+c
  let w : Fin 3 → ℝ := ![t⁻¹*a,t⁻¹*b,t⁻¹*c]
  let pt : Fin 3 → V := ![Y i,Y j,Y k]
  have mem (l : Fin N) (hl : l∈({i,j,k}:Finset (Fin N))) : Y l∈geomCell Y {i,j,k} :=
    subset_convexHull ℝ _ ⟨l,hl,rfl⟩
  have z := (convex_convexHull ℝ (Y '' (({i,j,k}:Finset (Fin N)):Set (Fin N)))).sum_mem
    (w:=w) (z:=pt) (t:=univ)
    (fun l _ => by fin_cases l <;> first | exact mul_nonneg (inv_nonneg.mpr ht.le) ha |
        exact mul_nonneg (inv_nonneg.mpr ht.le) hb | exact mul_nonneg (inv_nonneg.mpr ht.le) hc)
    (by rw [Fin.sum_univ_three]; change t⁻¹*a+t⁻¹*b+t⁻¹*c=1; rw [←mul_add,←mul_add,inv_mul_cancel₀ ht.ne'])
    (fun l _ => by fin_cases l <;> apply mem <;> simp)
  rw [Fin.sum_univ_three] at z
  change (t⁻¹*a) • Y i+(t⁻¹*b) • Y j+(t⁻¹*c) • Y k ∈ _ at z
  change t⁻¹ • (a • Y i+b • Y j+c • Y k) ∈ convexHull ℝ (Y '' (({i,j,k}:Finset (Fin N)):Set (Fin N)))
  simp only [smul_add,smul_smul]
  exact z

end
end Tammes.Geo

/-! ### Two triangles at a side lie on opposite sides of it -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset
open scoped RealInnerProductSpace
noncomputable section

private theorem choose_step (a b : ℝ) : ∃ t : ℝ, 0<t ∧ 0<1+t*a ∧ 0<1+t*b := by
  let d := 1+|a|+|b|
  have pos : 0<d := by dsimp [d]; positivity
  refine ⟨1/d,one_div_pos.mpr pos,?_,?_⟩
  · rw [show 1+1/d*a=(d+a)/d by field_simp <;> ring]
    apply div_pos _ pos
    dsimp [d]; linarith only [neg_abs_le a,abs_nonneg b]
  · rw [show 1+1/d*b=(d+b)/d by field_simp <;> ring]
    apply div_pos _ pos
    dsimp [d]; linarith only [neg_abs_le b,abs_nonneg a]

theorem Faceted.side_nonzero {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {i j k : Fin N}
    (tri : {i,j,k}∈A.tiles) (ij : i≠j) (ik : i≠k) (jk : j≠k) : sideMap (Y i) (Y j) (Y k)≠0 := by
  obtain ⟨n,s,hn,high,on,_⟩ := A.tile_plane cap tri
  exact face_orientation_ne hy ij ik jk hn (hh.trans_lt high) (on i (by simp)) (on j (by simp)) (on k (by simp))

theorem Faceted.opposite_sides {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {i j k l : Fin N}
    (t1 : {i,j,k}∈A.tiles) (t2 : {i,j,l}∈A.tiles)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (il : i≠l) (jl : j≠l) (kl : k≠l) :
    sideMap (Y i) (Y j) (Y k)*sideMap (Y i) (Y j) (Y l)<0 := by
  let a := Y i; let b := Y j; let c := Y k; let d := Y l
  let sc := sideMap a b c; let sd := sideMap a b d
  have nc : sc≠0 := A.side_nonzero hy hh cap t1 ij ik jk
  have nd : sd≠0 := A.side_nonzero hy hh cap t2 ij il jl
  by_contra! same
  have prod : 0<sc*sd := lt_of_le_of_ne same (Ne.symm (mul_ne_zero nc nd))
  let u := sideMap d b c/sc; let v := sideMap a d c/sc; let w := sd/sc
  have wp : 0<w := by
    rcases mul_pos_iff.mp prod with ⟨p,q⟩|⟨p,q⟩
    · exact div_pos q p
    · exact div_pos_of_neg_of_neg q p
  obtain ⟨e,ep,l0,r0⟩ := choose_step u v
  let x := a+b+e • d
  let x1 := 1+e*u; let x2 := 1+e*v; let x3 := e*w
  have epos : 0<x3 := mul_pos ep wp
  have defx : x=x1 • a+x2 • b+x3 • c := by
    change a+b+e • d = (1+e*u) • a+(1+e*v) • b+(e*w) • c
    have ex : d=u • a+v • b+w • c := basis_expand a b c d nc
    rw [ex]
    simp only [smul_add,smul_smul,add_smul,one_smul]
    abel
  have p1 : (x1+x2+x3)⁻¹ • x ∈ geomCell Y {i,j,k} :=
    defx.symm ▸ normalized_triple Y i j k l0.le r0.le epos.le (by linarith only [l0,r0,epos])
  have dt : 0<1+1+e := by linarith only [ep]
  have p2 : (1+1+e)⁻¹ • x∈geomCell Y {i,j,l} := by
    simpa only [x,one_smul] using normalized_triple Y i j l (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤1) ep.le dt
  have eq := boundary_same_ray hy hh cap (inv_pos.mpr (by linarith only [l0,r0,epos] : 0<x1+x2+x3))
    (inv_pos.mpr dt) x (A.tile_boundary hy hh cap t1 p1) (A.tile_boundary hy hh cap t2 p2)
  have both : (1+1+e)⁻¹ • x∈geomCell Y {i,j,k} ∩ geomCell Y {i,j,l} := ⟨eq ▸ p1,p2⟩
  rw [A.tile_intersection hy hh cap t1 t2] at both
  have sub : ({i,j,k}:Finset (Fin N))∩{i,j,l} ⊆ {i,j} := by intro p hp; simp at hp ⊢; grind
  have zero := span_pair_side Y i j (cell_mono Y sub both)
  change sideMap a b ((1+1+e)⁻¹ • (a+b+e • d))=0 at zero
  simp only [map_smul,map_add,side_first,side_second,zero_add,smul_eq_mul] at zero
  exact (mul_ne_zero (inv_ne_zero dt.ne') (mul_ne_zero ep.ne' nd)) zero

end
end Tammes.Geo

/-! ### The triangles near the midpoint of an edge -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset Metric Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section

theorem third_of_tile {s : Finset (Fin N)} (sz : s.card=3) {i j : Fin N} (ij : i≠j) (hi : i∈s) (hj : j∈s) :
    ∃ k, i≠k ∧ j≠k ∧ s={i,j,k} := by
  have no : ¬s⊆{i,j} := fun sub => by have := (Finset.card_le_card sub).trans (Finset.card_le_two); omega
  obtain ⟨k,hk,ne⟩ := Finset.not_subset.mp no
  have ki : k≠i := fun e => ne (by simp [e])
  have kj : k≠j := fun e => ne (by simp [e])
  refine ⟨k,ki.symm,kj.symm,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro a ha; simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  · rw [sz]; simp [ij,ki.symm,kj.symm]

def edgeMid (a b : V) := (1/2:ℝ) • a+(1/2:ℝ) • b
theorem midpoint_mem (Y : (Fin N → V)) (i j : Fin N) : edgeMid (Y i) (Y j)∈geomCell Y {i,j} := by
  have v (l : Fin N) (h : l∈({i,j}:Finset (Fin N))) : Y l∈geomCell Y {i,j} := subset_convexHull ℝ _ ⟨l,h,rfl⟩
  exact (convex_convexHull ℝ (Y '' (({i,j}:Finset (Fin N)):Set (Fin N)))) (v i (by simp)) (v j (by simp))
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)

private theorem midpoint_vertex {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {i j k : Fin N} (tile : {i,j,k}∈A.tiles)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) {s : Finset (Fin N)} (hs : s∈A.tiles)
    (hp : edgeMid (Y i) (Y j)∈geomCell Y s) : i∈s := by
  have t : edgeMid (Y i) (Y j)∈geomCell Y {i,j,k} := cell_mono Y (by intro x hx; simp at hx ⊢; grind) (midpoint_mem Y i j)
  have both : edgeMid (Y i) (Y j)∈ geomCell Y {i,j,k} ∩ geomCell Y s := ⟨t,hp⟩
  rw [A.tile_intersection hy hh cap tile hs] at both
  by_contra missing
  have sub : ({i,j,k}:Finset (Fin N))∩s ⊆ {j,k} := by intro x hx; simp at hx ⊢; grind
  have z := span_pair_side Y j k (cell_mono Y sub both)
  change sideMap (Y j) (Y k) ((1/2:ℝ) • Y i+(1/2:ℝ) • Y j)=0 at z
  rw [map_add,map_smul,map_smul,side_first,side_cyclic] at z
  have nz := A.side_nonzero hy hh cap tile ij ik jk
  simp only [smul_eq_mul,mul_zero,add_zero] at z
  exact nz (by linarith only [z])

theorem Faceted.midpoint_labels {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {i j k : Fin N} (tile : {i,j,k}∈A.tiles)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) {s : Finset (Fin N)} (hs : s∈A.tiles)
    (hp : edgeMid (Y i) (Y j)∈geomCell Y s) : i∈s ∧ j∈s := by
  refine ⟨midpoint_vertex A hy hh cap tile ij ik jk hs hp,?_⟩
  have rev : ({j,i,k}:Finset (Fin N))={i,j,k} := by ext p; simp [or_left_comm]
  apply midpoint_vertex A hy hh cap (rev ▸ tile) ij.symm jk ik hs
  simpa [edgeMid,add_comm] using hp

theorem Faceted.near_edge {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {i j k : Fin N} (tile : {i,j,k}∈A.tiles)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∀ᶠ p in 𝓝 (edgeMid (Y i) (Y j)), p∈frontier (convexHull ℝ (range Y)) →
      ∃ s∈A.tiles,i∈s ∧ j∈s ∧ p∈geomCell Y s := by
  classical
  let discarded := A.tiles.filter (fun s => ¬(i∈s ∧ j∈s))
  let D := ⋃ s∈discarded, geomCell Y s
  have cl : IsClosed D := discarded.finite_toSet.isClosed_biUnion fun s _ =>
    ((s.finite_toSet.image Y).isCompact_convexHull ℝ).isClosed
  have absent : edgeMid (Y i) (Y j) ∉ D := by
    simp only [D,Set.mem_iUnion,exists_prop,not_exists]
    rintro s ⟨hs,hp⟩
    exact (mem_filter.mp hs).2 (A.midpoint_labels hy hh cap tile ij ik jk (mem_filter.mp hs).1 hp)
  filter_upwards [cl.isOpen_compl.mem_nhds absent] with p outside hp
  rw [A.boundary_tiles hy hh cap] at hp
  simp only [Set.mem_iUnion,exists_prop] at hp
  obtain ⟨s,hs,atS⟩ := hp
  have good : i∈s ∧ j∈s := by
    by_contra no
    apply outside
    exact Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨mem_filter.mpr ⟨hs,no⟩,atS⟩⟩
  exact ⟨s,hs,good.1,good.2,atS⟩

end
end Tammes.Geo

/-! ### Every side belongs to a second triangle -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset Metric Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section

theorem side_product (Y : (Fin N → V)) (i j k : Fin N) {p : V} (hp : p∈geomCell Y {i,j,k}) :
    0 ≤ sideMap (Y i) (Y j) (Y k)*sideMap (Y i) (Y j) p := by
  let f := sideMap (Y i) (Y j)
  let g : V →ₗ[ℝ] ℝ := (f (Y k)) • f
  have meet : (Y '' (({i,j,k}:Finset (Fin N)):Set (Fin N))) ⊆ {x | 0≤g x} := by
    rintro _ ⟨v,hv,rfl⟩
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hv
    change 0≤f (Y k)*f (Y v)
    rcases hv with rfl|rfl|rfl
    · simp [f,side_first]
    · simp [f,side_second]
    · exact mul_self_nonneg _
  exact (convexHull_min meet (convex_halfSpace_ge g.isLinear 0)) hp

theorem Faceted.other_side {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {i j k : Fin N} (tile : {i,j,k}∈A.tiles)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∃ l, i≠l ∧ j≠l ∧ k≠l ∧ {i,j,l}∈A.tiles ∧ sideMap (Y i) (Y j) (Y k)*sideMap (Y i) (Y j) (Y l)<0 := by
  classical
  let m := edgeMid (Y i) (Y j)
  have mt : m ∈ geomCell Y {i,j,k} := cell_mono Y (by intro v hv; simp at hv ⊢; grind) (midpoint_mem Y i j)
  have mb := A.tile_boundary hy hh cap tile mt
  have m0 : m≠0 := fun e => mb.2 (e ▸ closedBall_interior_hull hy cap (_root_.Metric.mem_closedBall_self hh))
  obtain ⟨F,image,radial⟩ := radial_boundary hy hh cap
  let q (t : ℝ) := m - t • Y k
  let unit (t : ℝ) := ‖q t‖⁻¹ • q t
  let X (t : ℝ) := F.symm (unit t)
  have q0 : q 0=m := by simp [q]
  have base : X 0=m := by
    change F.symm (‖q 0‖⁻¹ • q 0)=m
    rw [q0,←radial m mb,F.symm_apply_apply]
  have cq : Continuous q := by dsimp [q]; fun_prop
  have norm0 : ‖q 0‖≠0 := by rw [q0];exact norm_ne_zero_iff.mpr m0
  have cx : ContinuousAt X 0 := by
    apply F.symm.continuous.continuousAt.comp
    exact ((cq.continuousAt.norm.inv₀ norm0).smul cq.continuousAt)
  have near : ∀ᶠ x in 𝓝 (X 0), x∈frontier (convexHull ℝ (range Y)) → ∃ s∈A.tiles,i∈s ∧ j∈s ∧ x∈geomCell Y s := by
    rw [base]; exact A.near_edge hy hh cap tile ij ik jk
  have nn : ∀ᶠ t in 𝓝 (0:ℝ),q t≠0 := cq.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds (q0 ▸ m0))
  have germ := nn.and (cx.tendsto.eventually near)
  obtain ⟨ε,ep,ev⟩ := Metric.eventually_nhds_iff.mp germ
  let t := ε/2
  have tp : 0<t := by dsimp [t]; linarith
  have td : dist t 0<ε := by rw [Real.dist_0_eq_abs,abs_of_pos tp];dsimp [t];linarith
  obtain ⟨nonzero,loc⟩ := ev td
  have mem : unit t∈F '' frontier (convexHull ℝ (range Y)) := by
    rw [image,Metric.mem_sphere,dist_zero_right]
    change ‖(‖q t‖⁻¹:ℝ) • q t‖=1
    exact norm_smul_inv_norm (𝕜:=ℝ) nonzero
  obtain ⟨v,hv,eq⟩ := mem
  have actual : X t=v := by change F.symm (unit t)=v; rw [←eq,F.symm_apply_apply]
  obtain ⟨s,hs,si,sj,hit⟩ := loc (actual ▸ hv)
  obtain ⟨l,il,jl,rfl⟩ := third_of_tile (A.tile_card hs) ij si sj
  let f := sideMap (Y i) (Y j)
  have sc : f (Y k) ≠0 := A.side_nonzero hy hh cap tile ij ik jk
  have sl : f (Y l) ≠0 := A.side_nonzero hy hh cap hs ij il jl
  have dir : f m=0 := by simp only [m,edgeMid,map_add,map_smul,f,side_first,side_second,smul_zero,add_zero]
  have nr : ‖X t‖⁻¹ • X t=unit t := (radial (X t) (actual ▸ hv)).symm.trans (F.apply_symm_apply (unit t))
  have scaled := mul_nonneg (inv_nonneg.mpr (norm_nonneg (X t))) (side_product Y i j l hit)
  have bound : 0≤ f (Y l) * f (unit t) := by
    rw [←nr,map_smul,smul_eq_mul]
    change 0≤‖X t‖⁻¹*(f (Y l)*f (X t)) at scaled
    linarith only [scaled]
  have form : f (unit t)=‖q t‖⁻¹*(-t*f (Y k)) := by
    change f (‖q t‖⁻¹ • (m-t • Y k))=_
    rw [map_smul,map_sub,map_smul,dir]; simp only [smul_eq_mul]; ring
  rw [form] at bound
  have sign : f (Y k)*f (Y l) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right (a:=‖q t‖⁻¹*t) _ (mul_pos (inv_pos.mpr (norm_pos_iff.mpr nonzero)) tp)
    linarith only [bound]
  have neg := lt_of_le_of_ne sign (mul_ne_zero sc sl)
  exact ⟨l,il,jl,fun e => (mul_self_nonneg (f (Y l))).not_gt (e ▸ neg),hs,neg⟩

end
end Tammes.Geo

/-! ### The graph of the hull

`A.adj i j`: a tile contains `i` and `j`; `A.tri i j k`: `i j k` is a
tile. -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset
noncomputable section
variable {Y : Fin N → V} (A : Faceted Y)

def Faceted.adj (i j : Fin N) : Prop := i≠j ∧ ∃ t∈A.tiles,i∈t ∧ j∈t
def Faceted.tri (i j k : Fin N) : Prop := i≠j ∧ j≠k ∧ k≠i ∧ A.adj i j ∧ A.adj j k ∧ A.adj k i ∧ {i,j,k}∈A.tiles
theorem Faceted.edge (i j : Fin N) : A.adj i j ↔ i≠j ∧ ∃ t∈A.tiles,i∈t ∧ j∈t := Iff.rfl
theorem Faceted.adj_symm {i j : Fin N} (h : A.adj i j) : A.adj j i := ⟨h.1.symm,h.2.imp fun _ q => ⟨q.1,q.2.2,q.2.1⟩⟩
theorem tri_tile {A : Faceted Y} {i j k : Fin N} (t : A.tri i j k) : {i,j,k}∈A.tiles := t.2.2.2.2.2.2
theorem Faceted.tile_triangle {i j k : Fin N} (hi : i≠j) (hk : i≠k) (hj : j≠k) (t : {i,j,k}∈A.tiles) : A.tri i j k :=
  ⟨hi,hj,hk.symm,⟨hi,_,t,by simp,by simp⟩,⟨hj,_,t,by simp,by simp⟩,⟨hk.symm,_,t,by simp,by simp⟩,t⟩
theorem Faceted.tri_rot {i j k : Fin N} (t : A.tri i j k) : A.tri j k i :=
  A.tile_triangle t.2.1 t.1.symm t.2.2.1 (by have e : ({j,k,i}:Finset (Fin N))={i,j,k} := by { ext x; simp; tauto }
                                             rw [e]; exact tri_tile t)
theorem Faceted.tri_swap {i j k : Fin N} (t : A.tri i j k) : A.tri i k j :=
  A.tile_triangle t.2.2.1.symm t.1 t.2.1.symm (by have e : ({i,k,j}:Finset (Fin N))={i,j,k} := by { ext x; simp; tauto }
                                                  rw [e]; exact tri_tile t)

theorem Faceted.two_incident (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (i j : Fin N) (edge : A.adj i j) :
    ∃ k l, k≠l ∧ ∀ z, A.tri i j z ↔ z=k ∨ z=l := by
  obtain ⟨ij,s,hs,hi,hj⟩ := edge
  obtain ⟨k,ik,jk,rfl⟩ := third_of_tile (A.tile_card hs) ij hi hj
  obtain ⟨l,il,jl,kl,hother,across⟩ := A.other_side hy hh cap hs ij ik jk
  refine ⟨k,l,kl,fun z => ⟨fun hz => ?_,?_⟩⟩
  · by_contra! diff
    have zt := tri_tile hz
    have zk := A.opposite_sides hy hh cap hs zt ij ik jk hz.2.2.1.symm hz.2.1 diff.1.symm
    have zl := A.opposite_sides hy hh cap hother zt ij il jl hz.2.2.1.symm hz.2.1 diff.2.symm
    rcases mul_neg_iff.mp across with ac|ac <;> rcases mul_neg_iff.mp zk with v|v <;>
      rcases mul_neg_iff.mp zl with w|w <;> obtain ⟨a,b⟩ := ac <;> obtain ⟨c,d⟩ := v <;>
      obtain ⟨e,f⟩ := w <;> linarith
  · rintro (rfl|rfl)
    · exact A.tile_triangle ij ik jk hs
    · exact A.tile_triangle ij il jl hother

end
end Tammes.Geo
