import Tammes.GeoTiles

open scoped Classical



/-! # The neighbours of a vertex of the hull

The directions of the edges at a vertex, ordered by their angle in the tangent plane, form one cycle, and consecutive ones belong to one triangle. So the triangulated hull is an `Atlas`
(`atlas`, `regular`), and the angles at every vertex add up to `2 π` (`Faceted.angle_sum`).

### The triangles at a vertex, seen in the tangent plane -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset
open scoped RealInnerProductSpace
noncomputable section

private theorem step_one (x : ℝ) : ∃ e : ℝ,0<e ∧ 0<1+e*x := by
  let d := 1+|x|
  have dp : 0<d := by dsimp [d]; positivity
  refine ⟨1/d,one_div_pos.mpr dp,?_⟩
  rw [show 1+1/d*x=(d+x)/d by field_simp <;> ring]
  apply div_pos _ dp
  dsimp [d]; linarith only [neg_abs_le x]

theorem Faceted.no_inner_ray {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i, h < inner ℝ n (Y i)) {i j k l : Fin N} (tile : {i,j,k}∈A.tiles)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (jl : j≠l) (kl : k≠l) (edge : A.adj i l)
    {r s t : ℝ} (sp : 0<s) (tp : 0<t) :
    Y l ≠ r • Y i+s • Y j+t • Y k := by
  intro eq
  obtain ⟨il,u,hu,iu,lu⟩ := (A.edge i l).mp edge
  obtain ⟨g,ig,lg,rfl⟩ := third_of_tile (A.tile_card hu) il iu lu
  obtain ⟨e,ep,cost⟩ := step_one r
  let x := Y i+e • Y l
  let u := 1+e*r; let v := e*s; let w := e*t
  have vp : 0<v := mul_pos ep sp
  have wp : 0<w := mul_pos ep tp
  have total : 0<u+v+w := by linarith only [cost,vp,wp]
  have xu : x=u • Y i+v • Y j+w • Y k := by
    dsimp [x,u,v,w]; rw [eq]; simp only [smul_add,smul_smul,add_smul,one_smul]; abel
  have a : (u+v+w)⁻¹ • x ∈ geomCell Y {i,j,k} := xu.symm ▸ normalized_triple Y i j k cost.le vp.le wp.le total
  have sum2 : 0<1+e := by linarith only [ep]
  have b : (1+e)⁻¹ • x∈geomCell Y {i,l,g} := by
    simpa only [x,one_smul,add_zero,zero_smul] using normalized_triple Y i l g (by norm_num : (0:ℝ)≤1) ep.le (by norm_num : (0:ℝ)≤0) (by linarith only [ep] : 0<1+e+0)
  have same := boundary_same_ray hy hh cap (inv_pos.mpr total) (inv_pos.mpr sum2) x
    (A.tile_boundary hy hh cap tile a) (A.tile_boundary hy hh cap hu b)
  have both : (u+v+w)⁻¹ • x ∈ geomCell Y {i,j,k} ∩ geomCell Y {i,l,g} := ⟨a,same.symm ▸ b⟩
  rw [A.tile_intersection hy hh cap tile hu] at both
  have nz := A.side_nonzero hy hh cap tile ij ik jk
  have part (a b : V) : sideMap (Y i) a b = -sideMap (Y i) b a := by
    change PhysicalFace.oriented _ _ _ = -PhysicalFace.oriented _ _ _
    unfold PhysicalFace.oriented; ring
  by_cases ge : g=j
  · have sub : ({i,j,k}:Finset (Fin N)) ∩ {i,l,g} ⊆ {i,j} := by intro p hv; simp at hv ⊢; grind
    have z := span_pair_side Y i j (cell_mono Y sub both)
    change sideMap (Y i) (Y j) ((u+v+w)⁻¹ • x)=0 at z
    rw [xu,map_smul,map_add,map_add,map_smul,map_smul,map_smul,side_first,side_second] at z
    simp only [smul_eq_mul,mul_zero,add_zero,zero_add] at z
    exact (mul_ne_zero (inv_ne_zero total.ne') (mul_ne_zero wp.ne' nz)) z
  · have sub : ({i,j,k}:Finset (Fin N)) ∩ {i,l,g} ⊆ {i,k} := by intro p hv; simp at hv ⊢; grind
    have z := span_pair_side Y i k (cell_mono Y sub both)
    change sideMap (Y i) (Y k) ((u+v+w)⁻¹ • x)=0 at z
    rw [xu,map_smul,map_add,map_add,map_smul,map_smul,map_smul,side_first,side_second,part (Y k) (Y j)] at z
    simp only [smul_eq_mul,mul_zero,add_zero,zero_add] at z
    exact (mul_ne_zero (inv_ne_zero total.ne') (mul_ne_zero vp.ne' (neg_ne_zero.mpr nz))) z

end
end Tammes.Geo

/-! ### A frame of the tangent plane -/

namespace Tammes.Geo
variable {N : ℕ}
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

structure TangentFrame (r : V) where
  project : V →ₗ[ℝ] ℂ
  dot : ∀ a c, (project a*conj (project c)).re=⟪a,c⟫-⟪r,a⟫*⟪r,c⟫

theorem tangent_frame (r : V) (hr : ‖r‖=1) : Nonempty (TangentFrame r) := by
  have hv : Orthonormal ℝ (({0}:Set (Fin 3)).domRestrict fun _ => r) :=
    ⟨fun _ => hr,fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have b0 := hb 0 (Set.mem_singleton 0)
  let z : V →ₗ[ℝ] ℂ := {
    toFun := fun x => ⟨⟪b 1,x⟫,⟪b 2,x⟫⟩
    map_add' := by intro x y; apply Complex.ext <;> simp [inner_add_right]
    map_smul' := by intro t x; apply Complex.ext <;> simp [real_inner_smul_right] }
  refine ⟨⟨z,fun x y => ?_⟩⟩
  have eq := b.sum_inner_mul_inner x y
  rw [Fin.sum_univ_three,b0,real_inner_comm r x,real_inner_comm (b 1) x,real_inner_comm (b 2) x] at eq
  change (⟨⟪b 1,x⟫,⟪b 2,x⟫⟩ * conj (⟨⟪b 1,y⟫,⟪b 2,y⟫⟩:ℂ)).re = _
  simp [Complex.mul_re]; linarith only [eq]

namespace TangentFrame
variable {r : V} (F : TangentFrame r)
theorem norm_sq (a : V) : ‖F.project a‖^2=‖a‖^2-⟪r,a⟫^2 := by
  have h := F.dot a a
  simpa only [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,real_inner_self_eq_norm_sq,sq] using h

theorem kernel_line (hr : ‖r‖=1) {a : V} (zero : F.project a=0) : a=⟪r,a⟫ • r := by
  have h := F.norm_sq a
  rw [zero,norm_zero,zero_pow (by decide : 2≠0)] at h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have k := norm_sub_sq_real a (⟪r,a⟫ • r)
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hr,one_pow,mul_one,real_inner_smul_right,real_inner_comm r a] at k
  nlinarith only [h,k]

theorem root (hr : ‖r‖=1) : F.project r=0 := by
  have h := F.norm_sq r
  rw [real_inner_self_eq_norm_sq,hr] at h
  exact norm_eq_zero.mp (by nlinarith only [h])

theorem combination (hr : ‖r‖=1) {a b c : V} {s t : ℝ}
    (eq : F.project c=s • F.project a+t • F.project b) :
    ∃ w : ℝ,c=w • r+s • a+t • b := by
  let v := c-s • a-t • b
  have zz : F.project v=0 := by simp only [v,map_sub,map_smul,eq]; abel
  have h := F.kernel_line hr zz
  refine ⟨⟪r,v⟫,?_⟩
  rw [←h]; dsimp [v]; abel

theorem angle_at {a b : V} (ha : ‖a‖=1) (hb : ‖b‖=1) (na : F.project a≠0) (nb : F.project b≠0)
    {δ : ℝ} (d0 : 0≤δ) (dπ : δ≤Real.pi) (c : Real.cos δ=Real.cos ((F.project a).arg-(F.project b).arg)) :
    angle ⟪a,b⟫ ⟪r,a⟫ ⟪r,b⟫ = δ := by
  have sa := F.norm_sq a; have sb := F.norm_sq b
  rw [ha,one_pow] at sa; rw [hb,one_pow] at sb
  have ds : Real.sqrt ((1-⟪r,a⟫^2)*(1-⟪r,b⟫^2))=‖F.project a‖*‖F.project b‖ := by
    rw [←sa,←sb,←mul_pow,Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have x := F.dot a b
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add] at x
  unfold angle
  rw [ds,←x]
  have eq := c
  rw [Real.cos_sub,Complex.cos_arg na,Complex.cos_arg nb,Complex.sin_arg,Complex.sin_arg] at eq
  have ratio : ((F.project a).re*(F.project b).re + (F.project a).im*(F.project b).im) /
      (‖F.project a‖*‖F.project b‖)=Real.cos δ := by
    rw [eq];field_simp [norm_ne_zero_iff.mpr na,norm_ne_zero_iff.mpr nb] <;> ring
  rw [ratio,Real.arccos_cos d0 dπ]

end TangentFrame
end
end Tammes.Geo

/-! ### The directions of the neighbours are different -/

namespace Tammes.Geo
variable {N : ℕ}
open scoped RealInnerProductSpace
noncomputable section

theorem Faceted.edge_support {Y : (Fin N → V)} (A : Faceted Y) {h : ℝ} (cap : ∀ n : V, ‖n‖=1 → ∃ i, h < inner ℝ n (Y i))
    {i j : Fin N} (edge : A.adj i j) :
    ∃ n : V, ∃ d : ℝ, ‖n‖=1 ∧ h<d ∧ ⟪n,Y i⟫=d ∧ ⟪n,Y j⟫=d ∧ ∀ k,⟪n,Y k⟫≤d := by
  obtain ⟨_,s,hs,hi,hj⟩ := (A.edge ..).mp edge
  obtain ⟨n,d,hn,hd,on,bound⟩ := A.tile_plane cap hs
  exact ⟨n,d,hn,hd,on _ hi,on _ hj,bound⟩

theorem Faceted.not_edge_cone {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (h0 : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i j k : Fin N} (edge : A.adj i j)
    (ki : k≠i) (kj : k≠j) {s t : ℝ} (hs : 0<s) (ht : 0<t) : Y k≠s • Y i+t • Y j := by
  intro eq
  obtain ⟨n,d,_,high,ni,nj,upper⟩ := A.edge_support cap edge
  have one := upper k
  rw [eq,inner_add_right,real_inner_smul_right,real_inner_smul_right,ni,nj,←add_mul] at one
  have sum : s+t≤1 := by
    by_contra! big
    have bad := mul_lt_mul_of_pos_right big (h0.trans_lt high)
    linarith only [one,bad]
  have v := congrArg (fun x : V => ⟪Y k,x⟫) eq
  simp only [real_inner_self_eq_norm_sq,hy.2,one_pow,inner_add_right,real_inner_smul_right] at v
  have a := mul_lt_mul_of_pos_left (exposed_by_label hy ki) hs
  have b := mul_lt_mul_of_pos_left (exposed_by_label hy kj) ht
  linarith only [a,b,v,sum]

theorem Faceted.nonzero_projection {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (h0 : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i j : Fin N} (frame : TangentFrame (Y i))
    (edge : A.adj i j) : frame.project (Y j)≠0 := by
  intro zero
  obtain ⟨n,d,_,high,ni,nj,_⟩ := A.edge_support cap edge
  have e := frame.kernel_line (hy.2 i) zero
  have nr := congrArg (fun x : V => ⟪n,x⟫) e
  simp only [ni,nj,real_inner_smul_right] at nr
  have one : ⟪Y i,Y j⟫=1 := mul_right_cancel₀ (h0.trans_lt high).ne' (by simpa using nr.symm)
  rw [one,one_smul] at e
  exact ((A.edge ..).mp edge).1 (hy.1 e.symm)

theorem Faceted.azimuth_injective {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (h0 : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i : Fin N} (frame : TangentFrame (Y i))
    {j k : Fin N} (jedge : A.adj i j) (kedge : A.adj i k)
    (eq : (frame.project (Y j)).arg=(frame.project (Y k)).arg) : j=k := by
  have nzj := A.nonzero_projection hy h0 cap frame jedge
  have nzk := A.nonzero_projection hy h0 cap frame kedge
  let t := ‖frame.project (Y k)‖/‖frame.project (Y j)‖
  have tp : 0<t := div_pos (norm_pos_iff.mpr nzk) (norm_pos_iff.mpr nzj)
  have proj : frame.project (Y k) = t • frame.project (Y j)+ (0:ℝ) • frame.project (Y j) := by
    rw [zero_smul,add_zero,Complex.real_smul]
    simpa only [t,Complex.ofReal_div] using ((Complex.arg_eq_arg_iff nzj nzk).mp eq).symm
  obtain ⟨w,sp⟩ := frame.combination (hy.2 i) proj
  rw [zero_smul,add_zero] at sp
  by_contra diff
  rcases lt_trichotomy w 0 with neg|zero|pos
  · have back : Y j = ((-w)/t) • Y i+t⁻¹ • Y k := by
      rw [sp,smul_add,smul_smul,smul_smul,inv_mul_cancel₀ tp.ne',one_smul]
      rw [show -w/t= -(t⁻¹*w) by ring,neg_smul]
      abel
    exact A.not_edge_cone hy h0 cap kedge ((A.edge ..).mp jedge).1.symm diff (div_pos (neg_pos.mpr neg) tp) (inv_pos.mpr tp) back
  · rw [zero,zero_smul,zero_add] at sp
    have unit := congrArg norm sp
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos tp,hy.2,mul_one] at unit
    rw [←unit,one_smul] at sp
    exact diff (hy.1 sp.symm)
  · exact A.not_edge_cone hy h0 cap jedge ((A.edge ..).mp kedge).1.symm (Ne.symm diff) pos tp sp

end
end Tammes.Geo

/-! ### Angles between directions of a circle -/

namespace Tammes.TangentCircle
variable {N : ℕ}
open Real
noncomputable section

def ray (x : ℝ) : ℂ := ⟨cos x,sin x⟩
def gap (a b : ℝ) := if a<b then b-a else b-a+2*π
theorem ray_arg (z : ℂ) : ‖z‖ • ray z.arg=z := by
  by_cases nz : z=0
  · subst z; simp
  apply Complex.ext
  · simp only [Complex.smul_re,ray,smul_eq_mul]
    rw [Complex.cos_arg nz]; field_simp
  · simp only [Complex.smul_im,ray,smul_eq_mul]
    rw [Complex.sin_arg]; field_simp

theorem shifted (a b : ℝ) : ray (a+gap a b)=ray b := by
  unfold gap
  split
  · rw [show a+(b-a)=b by ring]
  · rw [show a+(b-a+2*π)=b+2*π by ring]
    apply Complex.ext <;> simp [ray]

theorem gap_cos (a b : ℝ) : cos (gap a b)=cos (a-b) := by
  have rev : cos (b-a)=cos (a-b) := by rw [←Real.cos_neg (b-a),neg_sub]
  unfold gap; split
  · exact rev
  · rw [Real.cos_add_two_pi]; exact rev

theorem gap_positive {a b : ℝ} (ai : a∈Set.Ioc (-π) π) (bi : b∈Set.Ioc (-π) π) (ab : a≠b) :
    0<gap a b ∧ gap a b<2*π := by
  rcases lt_or_gt_of_ne ab with lt|gt
  · rw [gap,if_pos lt]; constructor <;> linarith [ai.1,ai.2,bi.1,bi.2]
  · rw [gap,if_neg gt.not_gt]; constructor <;> linarith [ai.1,ai.2,bi.1,bi.2]

theorem gap_reverse {a b : ℝ} (ab : a≠b) : gap a b+gap b a=2*π := by
  rcases lt_or_gt_of_ne ab with lt|gt
  · simp only [gap,if_pos lt,if_neg lt.not_gt]; ring
  · simp only [gap,if_pos gt,if_neg gt.not_gt]; ring

theorem between_gap {a b c : ℝ} (ai : a∈Set.Ioc (-π) π) (bi : b∈Set.Ioc (-π) π) (ci : c∈Set.Ioc (-π) π)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (order : gap a b < gap a c) :
    gap b c=gap a c-gap a b := by
  rcases lt_or_gt_of_ne ab with ab|ab <;> rcases lt_or_gt_of_ne ac with ac|ac <;> rcases lt_or_gt_of_ne bc with bc|bc <;>
    unfold gap at * <;> split_ifs at * <;> linarith [ai.1,ai.2,bi.1,bi.2,ci.1,ci.2,Real.pi_pos]

theorem angles_between {a b x : ℝ} (ax : a<x) (xb : x<b) (short : b-a<π) :
    ∃ s t : ℝ, 0<s ∧ 0<t ∧ ray x=s • ray a+t • ray b := by
  have ab := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (ax.trans xb)) short
  have xa := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ax) (by linarith only [short,xb])
  have bx := sin_pos_of_pos_of_lt_pi (sub_pos.mpr xb) (by linarith only [short,ax])
  refine ⟨sin (b-x)/sin (b-a),sin (x-a)/sin (b-a),div_pos bx ab,div_pos xa ab,?_⟩
  apply Complex.ext
  · simp only [Complex.add_re,Complex.smul_re,ray,smul_eq_mul]
    field_simp [ab.ne']; simp only [sin_sub];ring
  · simp only [Complex.add_im,Complex.smul_im,ray,smul_eq_mul]
    field_simp [ab.ne']; simp only [sin_sub];ring

theorem inside_positive_cone {a b z : ℂ} (an : a≠0) (bn : b≠0) (zn : z≠0)
    (positive : 0<gap a.arg z.arg) (inner : gap a.arg z.arg < gap a.arg b.arg) (short : gap a.arg b.arg < π) :
    ∃ u v : ℝ, 0<u ∧ 0<v ∧ z=u • a+v • b := by
  obtain ⟨p,q,hp,hq,comb⟩ := angles_between
    (show a.arg < a.arg+gap a.arg z.arg by linarith)
    (show a.arg+gap a.arg z.arg<a.arg+gap a.arg b.arg by linarith)
    (by linarith only [short] : (a.arg+gap a.arg b.arg)-a.arg<π)
  rw [shifted,shifted] at comb
  have ap := norm_pos_iff.mpr an; have bp := norm_pos_iff.mpr bn; have zp := norm_pos_iff.mpr zn
  refine ⟨‖z‖*p/‖a‖,‖z‖*q/‖b‖,div_pos (mul_pos zp hp) ap,div_pos (mul_pos zp hq) bp,?_⟩
  calc
    z = ‖z‖ • ray z.arg := (ray_arg z).symm
    _ = (‖z‖*p) • ray a.arg + (‖z‖*q) • ray b.arg := by rw [comb,smul_add,smul_smul,smul_smul]
    _ = _ := by
      calc
        _ = (‖z‖*p/‖a‖) • (‖a‖ • ray a.arg)+(‖z‖*q/‖b‖) • (‖b‖ • ray b.arg) := by
          rw [smul_smul,smul_smul,div_mul_cancel₀ _ ap.ne',div_mul_cancel₀ _ bp.ne']
        _ = _ := by rw [ray_arg,ray_arg]

end
end Tammes.TangentCircle

/-! ### The next direction on a circle, and the sum of all gaps -/

namespace Tammes.TangentCircle
variable {N : ℕ}
open Finset Real
noncomputable section

theorem gap_injective {a b c : ℝ} (bi : b∈Set.Ioc (-π) π) (ci : c∈Set.Ioc (-π) π) (eq : gap a b=gap a c) : b=c := by
  unfold gap at eq
  split_ifs at eq <;> linarith [bi.1,bi.2,ci.1,ci.2]

theorem incoming_unique {ι : Type*} (f : ι → ℝ) (inj : Function.Injective f)
    (ar : ∀ i, f i∈Set.Ioc (-π) π) (next : ι→ι) (fresh : ∀ i,next i≠i)
    (least : ∀ i j,i≠j → gap (f i) (f (next i))≤gap (f i) (f j)) : Function.Injective next := by
  intro i j eq
  by_contra distinct
  let k := next i
  have ik : i≠k := (fresh i).symm
  have jk : j≠k := fun e => fresh j (eq.symm.trans e.symm)
  have pre (x y : ι) (xk : x≠k) (yk : y≠k) (xy : x≠y) (nx : next x=k)
      (ord : gap (f k) (f x)<gap (f k) (f y)) : False := by
    have turn := between_gap (ar k) (ar x) (ar y) (inj.ne xk.symm) (inj.ne yk.symm) (inj.ne xy) ord
    have rev := gap_reverse (inj.ne xk)
    have rng := (gap_positive (ar k) (ar y) (inj.ne yk.symm)).2
    have low := least x y xy
    rw [nx] at low
    linarith only [rev,turn,rng,low]
  rcases lt_trichotomy (gap (f k) (f i)) (gap (f k) (f j)) with before|same|after
  · exact pre i j ik jk distinct rfl before
  · exact distinct (inj (gap_injective (ar i) (ar j) same))
  · exact pre j i jk ik (Ne.symm distinct) eq.symm after

theorem sum_gaps {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (inj : Function.Injective f)
    (ar : ∀ i,f i∈Set.Ioc (-π) π) (next : ι→ι) (fresh : ∀ i,next i≠i)
    (least : ∀ i j,i≠j → gap (f i) (f (next i))≤gap (f i) (f j)) :
    (∑ i,gap (f i) (f (next i)))=2*π := by
  classical
  obtain ⟨m,_,top⟩ := exists_max_image (univ : Finset ι) f univ_nonempty
  let e : Equiv.Perm ι := Equiv.ofBijective next (Finite.injective_iff_bijective.mp (incoming_unique f inj ar next fresh least))
  have perm : (∑ i,f (next i))=∑ i,f i := Equiv.sum_comp e f
  have form (i : ι) : gap (f i) (f (next i))=(f (next i)-f i)+(if i=m then 2*π else 0) := by
    by_cases im : i=m
    · subst i
      rw [gap,if_neg (not_lt_of_ge (top (next m) (mem_univ _))),if_pos rfl]
    · have low := least i m im
      have lt := lt_of_le_of_ne (top i (mem_univ _)) (inj.ne im)
      have step : f i<f (next i) := by
        by_contra no
        rw [gap,if_neg no,gap,if_pos lt] at low
        linarith only [low,(ar (next i)).1,(ar m).2]
      rw [gap,if_pos step,if_neg im,add_zero]
  simp only [form,sum_add_distrib,sum_sub_distrib,perm,sub_self,zero_add]
  simp

end
end Tammes.TangentCircle

/-! ### The next neighbour of a vertex -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset
open Tammes.TangentCircle
open scoped RealInnerProductSpace
noncomputable section
def Faceted.neighbors {Y : Fin N → V} (A : Faceted Y) (i : Fin N) := univ.filter fun j => A.adj i j
theorem Faceted.neighbor_iff {Y : Fin N → V} (A : Faceted Y) (i j : Fin N) : j∈A.neighbors i ↔ A.adj i j := by simp [Faceted.neighbors]

theorem Faceted.vertex_tile {Y : Fin N → V} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (i : Fin N) : ∃ s∈A.tiles,i∈s := by
  classical
  have self : ⟪Y i,Y i⟫=1 := by simp [real_inner_self_eq_norm_sq,hy.2]
  let P : SupportingPlane Y := ⟨Y i,1,hy.2 _,fun j => by simpa [hy.2] using real_inner_le_norm (Y i) (Y j),i,self⟩
  have v : Y i ∈ frontier (convexHull ℝ (Set.range Y)) :=
    P.in_boundary (subset_convexHull ℝ _ ⟨i,(P.mem_labels i).mpr self,rfl⟩)
  rw [A.boundary_tiles hy hh cap] at v
  simp only [Set.mem_iUnion,exists_prop] at v
  obtain ⟨s,hs,inside⟩ := v
  refine ⟨s,hs,?_⟩
  by_contra missing
  have cut : geomCell Y s ⊆ {x | ⟪Y i,x⟫<1} := convexHull_min (by
    rintro _ ⟨j,hj,rfl⟩
    exact exposed_by_label hy (fun eq => missing (eq ▸ hj))) (convex_halfSpace_lt ((innerSL ℝ (Y i)).isLinear) 1)
  have bad : ⟪Y i,Y i⟫<1 := cut inside
  exact self.not_lt bad

theorem Faceted.neighbors_nonempty {Y : Fin N → V} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (i : Fin N) : (A.neighbors i).Nonempty := by
  obtain ⟨s,hs,hi⟩ := A.vertex_tile hy hh cap i
  have non : ¬s⊆{i} := fun incl => by have n := Finset.card_le_card incl; rw [A.tile_card hs,card_singleton] at n; omega
  obtain ⟨j,hj,ji⟩ := Finset.not_subset.mp non
  have ij : i≠j := fun eq => ji (by simp [eq])
  exact ⟨j,(A.neighbor_iff ..).mpr ((A.edge ..).mpr ⟨ij,s,hs,hi,hj⟩)⟩

def az {Y : (Fin N → V)} {i : Fin N} (F : TangentFrame (Y i)) (j : Fin N) := (F.project (Y j)).arg
def turn {Y : (Fin N → V)} {i : Fin N} (F : TangentFrame (Y i)) (j k : Fin N) := gap (az F j) (az F k)
theorem turn_pos {Y : (Fin N → V)} {i : Fin N} (F : TangentFrame (Y i)) {j k}
    (ne : az F j≠az F k) : 0<turn F j k ∧ turn F j k<2*Real.pi :=
  gap_positive (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) ne

theorem Faceted.not_straight {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i j k : Fin N} (F : TangentFrame (Y i))
    (t : {i,j,k}∈A.tiles) (ij : i≠j) (ik : i≠k) (jk : j≠k) : turn F j k≠Real.pi := by
  intro eq
  let u := F.project (Y j); let v := F.project (Y k)
  have ep := A.tile_triangle ij ik jk t
  have uj : u≠0 := A.nonzero_projection hy hh cap F ep.2.2.2.1
  have vj : v≠0 := A.nonzero_projection hy hh cap F (A.adj_symm ep.2.2.2.2.2.1)
  have opp : ray v.arg= -ray u.arg := by
    rw [←shifted u.arg v.arg,show gap u.arg v.arg=Real.pi from eq]
    apply Complex.ext <;> simp [ray]
  let w := -(‖v‖/‖u‖)
  have proj : v=w • u+(0:ℝ) • u := by
    rw [zero_smul,add_zero]
    calc
      v = ‖v‖ • ray v.arg := (ray_arg v).symm
      _ = w • (‖u‖ • ray u.arg) := by
        rw [opp,smul_neg,smul_smul,show w*‖u‖= -‖v‖ by dsimp [w]; field_simp [norm_ne_zero_iff.mpr uj]]; simp
      _ = _ := by rw [ray_arg]
  obtain ⟨z,model⟩ := F.combination (hy.2 i) proj
  rw [zero_smul,add_zero] at model
  have nz := A.side_nonzero hy hh cap t ij ik jk
  apply nz
  rw [model,map_add,map_smul,map_smul,side_first,side_second,smul_zero,zero_add]
  simp

theorem Faceted.minimal_short {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i j k : Fin N} (F : TangentFrame (Y i))
    (t : {i,j,k}∈A.tiles) (ij : i≠j) (ik : i≠k) (jk : j≠k) (short : turn F j k < Real.pi)
    {l : Fin N} (adj : A.adj i l) (jl : j≠l) : turn F j k ≤ turn F j l := by
  by_contra! between
  have kl : k≠l := fun e => by subst l; exact (lt_irrefl _) between
  have tri := A.tile_triangle ij ik jk t
  have qj := tri.2.2.2.1
  have qk : A.adj i k := A.adj_symm tri.2.2.2.2.2.1
  have u := A.nonzero_projection hy hh cap F qj
  have v := A.nonzero_projection hy hh cap F qk
  have z := A.nonzero_projection hy hh cap F adj
  have delta := (turn_pos F (fun eq => jl (A.azimuth_injective hy hh cap F qj adj eq))).1
  obtain ⟨s,t',sp,tp,eq⟩ := inside_positive_cone u v z delta between short
  obtain ⟨r,model⟩ := F.combination (hy.2 i) eq
  exact A.no_inner_ray hy hh cap t ij ik jk jl kl adj sp tp model

end
end Tammes.Geo

/-! ### Permutations with one cycle -/

namespace Tammes.TangentCircle
variable {N : ℕ}
open Finset Real
noncomputable section

theorem closed_cycle {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (inj : Function.Injective f)
    (ar : ∀ i,f i∈Set.Ioc (-π) π) (next : ι→ι) (fresh : ∀ i,next i≠i)
    (least : ∀ i j,i≠j → gap (f i) (f (next i))≤gap (f i) (f j))
    (P : ι→Prop) (closed : ∀ i,P i→P (next i)) {a : ι} (ha : P a) (b : ι) : P b := by
  classical
  let S := univ.filter P
  have mem (i : ι) : i∈S ↔ P i := by simp [S]
  letI : Nonempty ↥S := ⟨⟨a,(mem _).mpr ha⟩⟩
  let step (i : S) : S := ⟨next i.val,(mem _).mpr (closed _ ((mem _).mp i.2))⟩
  let v (i : S) := f i.val
  have vi : Function.Injective v := fun a b h => Subtype.ext (inj h)
  have q : ∀ j : S, step j≠j := fun j e => fresh _ (congrArg Subtype.val e)
  let g (i : ι) := gap (f i) (f (next i))
  have pos (i : ι) : 0<g i := (gap_positive (ar _) (ar _) (inj.ne (fresh i).symm)).1
  have whole : (∑ i,g i)=2*π := sum_gaps f inj ar next fresh least
  have inner := sum_gaps v vi (fun j => ar _) step q (fun i j ne => least _ _ (fun e => ne (Subtype.ext e)))
  change (∑ i : S,g i.val)=2*π at inner
  rw [sum_coe_sort] at inner
  by_contra miss
  have notin : b∉S := fun h => miss ((mem _).mp h)
  have extra := sum_le_sum_of_subset_of_nonneg (s:=insert b S) (t:=univ) (f:=g) (subset_univ _) (fun i _ _ => (pos i).le)
  rw [sum_insert notin,inner,whole] at extra
  linarith only [extra,pos b]

theorem permutation_backward {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (P : ι→Prop) (closed : ∀ i,P i → P (e i)) :
    ∀ i,P (e i) → P i := by
  classical
  let S := univ.filter P
  have mem (i : ι) : i∈S ↔ P i := by simp [S]
  have sub : S.map e.toEmbedding⊆S := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact (mem _).mpr (closed _ ((mem _).mp hi))
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [card_map])
  intro i h
  have hit : e i ∈ S.map e.toEmbedding := by rw [eq];exact (mem _).mpr h
  obtain ⟨j,hj,same⟩ := mem_map.mp hit
  exact e.injective same ▸ (mem _).mp hj

end
end Tammes.TangentCircle

/-! ### The next neighbour belongs to the same triangle -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset TangentCircle
noncomputable section

theorem Faceted.short_successor {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i))
    {i j : Fin N} (F : TangentFrame (Y i)) (ej : A.adj i j) :
    ∃! k : Fin N,A.tri i j k ∧ turn F j k < Real.pi := by
  classical
  obtain ⟨k,l,kl,exactly⟩ := A.two_incident hy hh cap i j ej
  have tk := (exactly k).mpr (Or.inl rfl)
  have tl := (exactly l).mpr (Or.inr rfl)
  have other (v : Fin N) (hv : A.tri i j v) : A.adj i v :=
    A.adj_symm hv.2.2.2.2.2.1
  have tri (v : Fin N) (hv : A.tri i j v) : {i,j,v}∈A.tiles := (tri_tile hv)
  have inj {p q : Fin N} (ep : A.adj i p) (eq : A.adj i q) (pq : p≠q) :
      az F p≠az F q := fun az => pq (A.azimuth_injective hy hh cap F ep eq az)
  have impossible (p q : Fin N) (pface : A.tri i j p) (qface : A.tri i j q) (ne : p≠q)
      (big : Real.pi ≤ turn F j p) (ord : turn F j p < turn F j q) : False := by
    have jp := inj ej (other p pface) pface.2.1
    have jq := inj ej (other q qface) qface.2.1
    have pq := inj (other p pface) (other q qface) ne
    have rev := gap_reverse jp
    change turn F j p+turn F p j=2*Real.pi at rev
    have notπ := A.not_straight hy hh cap F (tri p pface) pface.1 pface.2.2.1.symm pface.2.1
    have short : turn F p j < Real.pi := by linarith only [rev,lt_of_le_of_ne big notπ.symm]
    have swap : ({i,p,j}:Finset (Fin N))={i,j,p} := by ext x; simp [or_comm,or_left_comm]
    have low := A.minimal_short hy hh cap F (swap ▸ tri p pface) pface.2.2.1.symm pface.1 pface.2.1.symm
      short (other q qface) ne
    have diff := between_gap (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) jp jq pq ord
    change turn F p q=turn F j q-turn F j p at diff
    linarith only [rev,low,diff,(turn_pos F jq).2]
  have existsShort : ∃ v, A.tri i j v ∧ turn F j v < Real.pi := by
    by_cases s : turn F j k < Real.pi
    · exact ⟨k,tk,s⟩
    by_cases t : turn F j l < Real.pi
    · exact ⟨l,tl,t⟩
    exfalso
    rcases lt_trichotomy (turn F j k) (turn F j l) with before|eq|after
    · exact impossible k l tk tl kl (le_of_not_gt s) before
    · have same := gap_injective (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) eq
      exact (inj (other k tk) (other l tl) kl) same
    · exact impossible l k tl tk kl.symm (le_of_not_gt t) after
  obtain ⟨v,face,short⟩ := existsShort
  refine ⟨v,⟨face,short⟩,?_⟩
  rintro u ⟨uf,us⟩
  have order (p q) (pf : A.tri i j p) (qf : A.tri i j q) (ss : turn F j p < Real.pi) :
      turn F j p ≤ turn F j q :=
    A.minimal_short hy hh cap F (tri p pf) pf.1 pf.2.2.1.symm pf.2.1 ss (other q qf) qf.2.1
  have same := le_antisymm (order u v uf face us) (order v u face uf short)
  exact A.azimuth_injective hy hh cap F (other u uf) (other v face)
    (gap_injective (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) same)

end
end Tammes.Geo

/-! ### The triangulation of the hull as an `Atlas` -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset
noncomputable section
theorem side_reverse (a b c : V) : sideMap c b a = -sideMap a b c := by
  change PhysicalFace.oriented _ _ _ = -PhysicalFace.oriented _ _ _
  unfold PhysicalFace.oriented;ring
namespace Faceted
variable {Y : (Fin N → V)} (A : Faceted Y)
def positiveFace (x u y : Fin N) := A.tri x u y ∧ 0<sideMap (Y x) (Y u) (Y y)
theorem positive_rotate {x u y : Fin N} (p : A.positiveFace x u y) : A.positiveFace u y x :=
  ⟨A.tri_rot p.1,(side_cyclic ..).symm ▸ p.2⟩
def nextLabel (x u : Fin N) : Fin N := by
  classical exact if h : ∃ y,A.positiveFace x u y then h.choose else x
def atlas : Hull27.Atlas N := ⟨fun x u => A.adj x u,A.nextLabel⟩

@[simp] theorem atlas_edges (x y : Fin N) : A.atlas.edge x y ↔ A.adj x y := Iff.rfl

theorem positive_exists (hy : admissible Y) {h : ℝ} (hh : 0≤h) (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {x u : Fin N} (edge : A.adj x u) : ∃! y,A.positiveFace x u y := by
  obtain ⟨xu,s,hs,xs,us⟩ := (A.edge ..).mp edge
  obtain ⟨k,xk,uk,rfl⟩ := third_of_tile (A.tile_card hs) xu xs us
  obtain ⟨l,xl,ul,kl,hl,sides⟩ := A.other_side hy hh cap hs xu xk uk
  have ex : ∃ y,A.positiveFace x u y := by
    rcases mul_neg_iff.mp sides with s|s
    · exact ⟨k,A.tile_triangle xu xk uk hs,s.1⟩
    · exact ⟨l,A.tile_triangle xu xl ul hl,s.2⟩
  obtain ⟨a,pa⟩ := ex
  refine ⟨a,pa,fun b pb => ?_⟩
  by_contra ba
  have ta := (tri_tile pa.1)
  have tb := (tri_tile pb.1)
  have opp := A.opposite_sides hy hh cap tb ta xu pb.1.2.2.1.symm pb.1.2.1 pa.1.2.2.1.symm pa.1.2.1 ba
  exact (mul_pos pb.2 pa.2).not_gt opp

theorem next_spec {x u : Fin N} (ex : ∃! y,A.positiveFace x u y) : A.positiveFace x u (A.nextLabel x u) := by
  classical
  simp only [nextLabel,dif_pos ex.exists]
  exact ex.exists.choose_spec

theorem unique_next {x u y : Fin N} (ex : ∃! z,A.positiveFace x u z) (p : A.positiveFace x u y) : A.nextLabel x u=y :=
  ex.unique (A.next_spec ex) p

theorem face_turn (hy : admissible Y) {h : ℝ} (hh : 0≤h) (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {x u y : Fin N} (face : A.positiveFace x u y) : A.atlas.Tri x u y := by
  have arc {a b c : Fin N} (p : A.positiveFace a b c) : A.atlas.Arc a b c :=
    ⟨p.1.2.2.2.1,A.unique_next (A.positive_exists hy hh cap p.1.2.2.2.1) p⟩
  exact ⟨arc face,arc (A.positive_rotate face),arc (A.positive_rotate (A.positive_rotate face))⟩

theorem pure_atlas (hy : admissible Y) {h : ℝ} (hh : 0≤h) (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) : A.atlas.Pure := by
  intro x u e
  have p := A.next_spec (A.positive_exists hy hh cap e)
  exact ⟨_,A.face_turn hy hh cap p⟩

theorem face_or_reverse (hy : admissible Y) {h : ℝ} (hh : 0≤h) (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) {i j k : Fin N} (t : A.tri i j k) :
    A.positiveFace i j k ∨ A.positiveFace k j i := by
  have nz := A.side_nonzero hy hh cap ((tri_tile t)) t.1 t.2.2.1.symm t.2.1
  rcases lt_or_gt_of_ne nz with low|high
  · right
    refine ⟨A.tri_rot (A.tri_swap t),?_⟩
    rw [side_reverse]; exact neg_pos.mpr low
  · exact Or.inl ⟨t,high⟩

end Faceted
end
end Tammes.Geo

/-! ### The neighbours of a vertex form one cycle -/

namespace Tammes.Geo.Faceted
variable {N : ℕ}
open Finset Tammes.TangentCircle
noncomputable section
variable {Y : (Fin N → V)} (A : Faceted Y)

theorem positive_closed (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i))
    (u : Fin N) (P : Fin N → Prop)
    (closed : ∀ x,A.atlas.edge x u → P x → P (A.atlas.turn x u)) :
    ∀ x y,A.tri u x y → P x → P y := by
  classical
  let N := A.neighbors u
  have incoming (x : N) : A.adj x.val u :=
    A.adj_symm ((A.neighbor_iff ..).mp x.2)
  have current (x : N) := A.next_spec (A.positive_exists hy hh cap (incoming x))
  let go (x : N) : N := ⟨A.nextLabel x.val u,(A.neighbor_iff ..).mpr (current x).1.2.2.2.2.1⟩
  have inv (x : N) : A.nextLabel u (go x).val = x.val := by
    have t := A.positive_rotate (current x)
    exact A.unique_next (A.positive_exists hy hh cap t.1.2.2.2.1) t
  have inject : Function.Injective go := by
    intro x y same
    apply Subtype.ext
    rw [←inv x,←inv y,same]
  let perm := Equiv.ofBijective go (Finite.injective_iff_bijective.mp inject)
  have back := permutation_backward perm (fun i => P i.val) (fun x => closed x.val (incoming x))
  intro x y t px
  have rot : A.tri x u y := A.tri_swap (A.tri_rot t)
  rcases A.face_or_reverse hy hh cap rot with f|g
  · have step := A.unique_next (A.positive_exists hy hh cap rot.2.2.2.1) f
    rw [←step]
    exact closed x rot.2.2.2.1 px
  · let v : N := ⟨y,(A.neighbor_iff ..).mpr rot.2.2.2.2.1⟩
    have step := A.unique_next (A.positive_exists hy hh cap g.1.2.2.2.1) g
    apply back v
    change P (A.nextLabel y u)
    rwa [step]

theorem local_cycle (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) :
    A.atlas.LocalCycle := by
  classical
  intro i P step x hx px y hy'
  obtain ⟨F⟩ := tangent_frame (Y i) (hy.2 i)
  let N := A.neighbors i
  haveI : Nonempty ↥N := (A.neighbors_nonempty hy hh cap i).to_subtype
  have existsNext (j : N) := A.short_successor hy hh cap F ((A.neighbor_iff ..).mp j.2)
  let winner (j : N) := Classical.choose (existsNext j)
  have win (j : N) : A.tri i j.val (winner j) ∧ turn F j.val (winner j)<Real.pi :=
    (Classical.choose_spec (existsNext j)).1
  let next (j : N) : N := ⟨winner j,(A.neighbor_iff ..).mpr (A.adj_symm (win j).1.2.2.2.2.2.1)⟩
  let arg (j : N) := az F j.val
  have inj : Function.Injective arg := fun a b same => Subtype.ext (A.azimuth_injective hy hh cap F
    ((A.neighbor_iff ..).mp a.2) ((A.neighbor_iff ..).mp b.2) same)
  have ne (j : N) : next j≠j := fun eq => (win j).1.2.1 (congrArg Subtype.val eq).symm
  have low (j k : N) (jk : j≠k) : gap (arg j) (arg (next j)) ≤ gap (arg j) (arg k) := by
    have t := (win j).1
    exact A.minimal_short hy hh cap F ((tri_tile t)) t.1 t.2.2.1.symm t.2.1 (win j).2
      ((A.neighbor_iff ..).mp k.2) (fun eq => jk (Subtype.ext eq))
  let j : N := ⟨x,(A.neighbor_iff ..).mpr (A.adj_symm hx)⟩
  let k : N := ⟨y,(A.neighbor_iff ..).mpr (A.adj_symm hy')⟩
  exact closed_cycle arg inj (fun _ => Complex.arg_mem_Ioc _) next ne low (fun v => P v.val)
    (fun b => A.positive_closed hy hh cap i P step _ _ (win b).1) (a:=j) px k

/-- At least three edges at every vertex -/
theorem lower_degree (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (i : Fin N) : 3≤(A.neighbors i).card := by
  obtain ⟨j,hj⟩ := A.neighbors_nonempty hy hh cap i
  have e := (A.neighbor_iff ..).mp hj
  obtain ⟨k,l,kl,all⟩ := A.two_incident hy hh cap i j e
  have tk := (all k).mpr (.inl rfl)
  have tl := (all l).mpr (.inr rfl)
  have mk {z} (t : A.tri i j z) : z∈A.neighbors i := (A.neighbor_iff ..).mpr (A.adj_symm t.2.2.2.2.2.1)
  have sub : ({j,k,l}:Finset (Fin N))⊆A.neighbors i := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact hj
    · exact mk tk
    · exact mk tl
  have card : ({j,k,l}:Finset (Fin N)).card=3 := by simp [tk.2.1,tl.2.1,kl]
  exact card ▸ card_le_card sub

theorem nbr_eq (i : Fin N) : A.atlas.nbr i=A.neighbors i := by
  ext j
  rw [Hull27.Atlas.mem_nbr,A.neighbor_iff];rfl

theorem regular (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) : A.atlas.Regular :=
  ⟨fun {_ _} e => A.adj_symm e,fun {_ _} e => e.1,fun i => (A.nbr_eq i).symm ▸ A.lower_degree hy hh cap i,
   A.local_cycle hy hh cap,A.pure_atlas hy hh cap⟩

end
end Tammes.Geo.Faceted

/-! ### The angles at a vertex add up to `2 π` -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset TangentCircle
open scoped RealInnerProductSpace
noncomputable section

private def directed {Y : (Fin N → V)} (A : Faceted Y) {i : Fin N} (F : TangentFrame (Y i)) (j k : Fin N) :=
  if A.tri i j k ∧ turn F j k < Real.pi then turn F j k else 0

private theorem directed_sum {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (i : Fin N)
    (F : TangentFrame (Y i)) : (∑ j,∑ k,directed A F j k)=2*Real.pi := by
  classical
  let N := A.neighbors i
  haveI : Nonempty ↥N := (A.neighbors_nonempty hy hh cap i).to_subtype
  have existsNext (j : N) := A.short_successor hy hh cap F ((A.neighbor_iff ..).mp j.2)
  let winner (j : N) := Classical.choose (existsNext j)
  have wins (j : N) := Classical.choose_spec (existsNext j)
  have win (j : N) : A.tri i j.val (winner j) ∧ turn F j.val (winner j) < Real.pi := (wins j).1
  let next (j : N) : N := ⟨winner j,(A.neighbor_iff ..).mpr (A.adj_symm (win j).1.2.2.2.2.2.1)⟩
  let arg (j : N) := az F j.val
  have inj : Function.Injective arg := fun a b same => Subtype.ext (A.azimuth_injective hy hh cap F
    ((A.neighbor_iff ..).mp a.2) ((A.neighbor_iff ..).mp b.2) same)
  have ne (j : N) : next j≠j := fun eq => (win j).1.2.1 (congrArg Subtype.val eq).symm
  have low (j k : N) (jk : j≠k) : gap (arg j) (arg (next j)) ≤ gap (arg j) (arg k) := by
    have t := (win j).1
    exact A.minimal_short hy hh cap F ((tri_tile t)) t.1 t.2.2.1.symm t.2.1 (win j).2
      ((A.neighbor_iff ..).mp k.2) (fun eq => jk (Subtype.ext eq))
  have sum := sum_gaps arg inj (fun _ => Complex.arg_mem_Ioc _) next ne low
  calc
    _ = ∑ j∈N,∑ k,directed A F j k := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ off
      apply sum_eq_zero;intro k _
      have impossible : ¬A.tri i j k := fun t => off ((A.neighbor_iff ..).mpr t.2.2.2.1)
      simp [directed,impossible]
    _ = ∑ j : N,∑ k,directed A F j.val k := (sum_coe_sort N _).symm
    _ = ∑ j : N,gap (arg j) (arg (next j)) := by
      apply sum_congr rfl;intro j _
      rw [sum_eq_single_of_mem (winner j) (mem_univ _) _]
      · simp only [directed,(win j),if_true];rfl
      · intro k _ diff
        apply if_neg
        intro v
        exact diff ((wins j).2 k v)
    _ = _ := sum

private theorem pair_charge {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i))
    {i j k : Fin N} (F : TangentFrame (Y i)) :
    directed A F j k+directed A F k j =
      if A.tri i j k then angle (product Y j k) (product Y i j) (product Y i k) else 0 := by
  by_cases t : A.tri i j k
  · have rev := A.tri_swap t
    have ej := t.2.2.2.1
    have ek := rev.2.2.2.1
    have nj := A.nonzero_projection hy hh cap F ej
    have nk := A.nonzero_projection hy hh cap F ek
    have distinct : az F j≠az F k := fun eq => t.2.1 (A.azimuth_injective hy hh cap F ej ek eq)
    have comp := gap_reverse distinct
    change turn F j k+turn F k j=2*Real.pi at comp
    have straight := A.not_straight hy hh cap F ((tri_tile t)) t.1 t.2.2.1.symm t.2.1
    rw [if_pos t]
    by_cases s : turn F j k < Real.pi
    · have other : ¬turn F k j < Real.pi := by linarith only [comp,s]
      simp only [directed,t,rev,s,other,true_and,if_true,if_false,add_zero]
      exact (F.angle_at (hy.2 _) (hy.2 _) nj nk (turn_pos F distinct).1.le s.le (gap_cos ..)).symm
    · have short : turn F k j < Real.pi := by linarith only [comp,lt_of_le_of_ne (le_of_not_gt s) straight.symm]
      simp only [directed,t,rev,s,short,true_and,if_true,if_false,zero_add]
      apply (F.angle_at (hy.2 _) (hy.2 _) nj nk (turn_pos F distinct.symm).1.le short.le _).symm
      calc
        _ = Real.cos (az F k-az F j) := gap_cos .. 
        _ = _ := by rw [←Real.cos_neg (az F k-az F j),neg_sub];rfl
  · have rev : ¬A.tri i k j := fun g => t (A.tri_swap g)
    simp [directed,t,rev]

/-- Every tile at `i` is counted twice. -/
theorem Faceted.angle_sum {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (i : Fin N) :
    (∑ j,∑ k, if A.tri i j k then angle (product Y j k) (product Y i j) (product Y i k) else 0)=2*(2*Real.pi) := by
  obtain ⟨F⟩ := tangent_frame (Y i) (hy.2 i)
  have e := directed_sum A hy hh cap i F
  calc
    _ = ∑ j,∑ k,(directed A F j k+directed A F k j) :=
      sum_congr rfl fun j _ => sum_congr rfl fun k _ => (pair_charge A hy hh cap F).symm
    _ = _ := by simp only [sum_add_distrib]; rw [e,sum_comm,e]; ring

/-- The angles at `i` of the faces on the left of the darts `j → i` add up to `2 π`. -/
theorem Faceted.angle_darts {Y : (Fin N → V)} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h < inner ℝ n (Y i)) (i : Fin N) :
    (∑ j∈A.neighbors i, angle (product Y j (A.nextLabel j i)) (product Y i j) (product Y i (A.nextLabel j i)))=2*Real.pi := by
  have e := A.angle_sum hy hh cap i
  let a (j k : Fin N) := angle (product Y j k) (product Y i j) (product Y i k)
  let f (j k : Fin N) := if A.positiveFace j i k then a j k else 0
  have asym (j k) : a j k=a k j := by
    change angle _ _ _=angle _ _ _
    unfold angle
    rw [show product Y k j=product Y j k from real_inner_comm _ _,mul_comm (product Y i k),mul_comm (1-product Y i k^2)]
  have split (j k) : (if A.tri i j k then a j k else 0)=f j k+f k j := by
    by_cases t : A.tri i j k
    · have t1 : A.tri j i k := A.tri_swap (A.tri_rot t)
      have sg : sideMap (Y k) (Y i) (Y j)= -sideMap (Y j) (Y i) (Y k) := side_reverse _ _ _
      rw [if_pos t]
      rcases A.face_or_reverse hy hh cap t1 with p|p
      · have q : ¬A.positiveFace k i j := fun q => by have a := p.2; have b := q.2; rw [sg] at b; linarith
        simp only [f,if_pos p,if_neg q,add_zero]
      · have q : ¬A.positiveFace j i k := fun q => by have a := p.2; have b := q.2; rw [sg] at a; linarith
        simp only [f,if_pos p,if_neg q,zero_add,asym j k]
    · have q1 : ¬A.positiveFace j i k := fun q => t (A.tri_rot (A.tri_rot (A.tri_swap q.1)))
      have q2 : ¬A.positiveFace k i j := fun q => t (A.tri_rot q.1)
      simp only [f,if_neg t,if_neg q1,if_neg q2,add_zero]
  have two : (∑ j,∑ k,(if A.tri i j k then a j k else 0))=2*∑ j,∑ k,f j k := by
    simp only [split,sum_add_distrib]
    rw [sum_comm (f:=fun j k => f k j)]; ring
  have fin : (∑ j,∑ k,f j k)=∑ j∈A.neighbors i,a j (A.nextLabel j i) := by
    symm
    rw [←sum_subset (subset_univ (A.neighbors i))]
    · apply sum_congr rfl;intro j hj
      have ex := A.positive_exists hy hh cap (A.adj_symm ((A.neighbor_iff ..).mp hj))
      rw [sum_eq_single_of_mem (A.nextLabel j i) (mem_univ _)]
      · exact (if_pos (A.next_spec ex)).symm
      · intro k _ ne
        exact if_neg fun p => ne (A.unique_next ex p).symm
    · intro j _ off
      apply sum_eq_zero;intro k _
      exact if_neg fun p => off ((A.neighbor_iff ..).mpr (A.adj_symm p.1.2.2.2.1))
  change (∑ j∈A.neighbors i,a j (A.nextLabel j i))=_
  change (∑ j,∑ k,(if A.tri i j k then a j k else 0))=_ at e
  rw [two,fin] at e
  linarith

end
end Tammes.Geo
