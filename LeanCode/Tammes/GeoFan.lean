import Tammes.GeoHull



/-! # The facets of the hull, cut into triangles by fans

`chooseFacets` orders the vertices of each facet and cuts it into triangles (`Faceted`). `boundary_tiles`: these triangles cover the boundary of the hull.
`Faceted.tile_intersection`: two of them have only a common side or a common vertex.

### Triangles with one corner at 0 and two corners on a conic -/

namespace Tammes.PlanarFan
variable {N : ℕ}
open Finset Set
noncomputable section
abbrev Plane := ℝ × ℝ

def quad (a b c t : ℝ) := a+b*t+c*t^2
def rim (a b c t : ℝ) : Plane := ((quad a b c t)⁻¹,t*(quad a b c t)⁻¹)
def chord (a b c l r : ℝ) (p : Plane) := (a-c*l*r)*p.1+(b+c*(l+r))*p.2
def cell (a b c l r : ℝ) : Set Plane := convexHull ℝ {0,rim a b c l,rim a b c r}

theorem chord_at (a b c l r t : ℝ) (hp : 0 < quad a b c t) (hc : 0 ≤ c) (side : t ≤ l ∨ r ≤ t) (lr : l ≤ r) :
    chord a b c l r (rim a b c t) ≤ 1 := by
  have z : 0 ≤ c*((t-l)*(t-r)) := by
    apply mul_nonneg hc
    rcases side with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans lr))
    · exact mul_nonneg (sub_nonneg.mpr (lr.trans h)) (sub_nonneg.mpr h)
  have v : (a-c*l*r)+(b+c*(l+r))*t ≤ quad a b c t := by unfold quad; linarith only [z]
  have m := mul_le_mul_of_nonneg_right v (inv_nonneg.mpr hp.le)
  rw [mul_inv_cancel₀ hp.ne'] at m
  unfold chord rim
  dsimp only
  linarith only [m]

theorem convex_linear (a b d : ℝ) : Convex ℝ {p : Plane | a*p.1+b*p.2 ≤ d} := by
  intro x hx y hy t u ht hu weights
  change a*(t*x.1+u*y.1)+b*(t*x.2+u*y.2) ≤ d
  change a*x.1+b*x.2≤d at hx
  change a*y.1+b*y.2≤d at hy
  have v := add_le_add (mul_le_mul_of_nonneg_left hx ht) (mul_le_mul_of_nonneg_left hy hu)
  calc
    _ = t*(a*x.1+b*x.2)+u*(a*y.1+b*y.2) := by ring
    _ ≤ t*d+u*d := v
    _ = d := by rw [←add_mul,weights,one_mul]

theorem convex_chord (a b c l r : ℝ) : Convex ℝ {p : Plane | chord a b c l r p ≤ 1} :=
  convex_linear _ _ _

theorem cell_mem {a b c l r : ℝ} (lt : l<r) (ql : 0 < quad a b c l) (qr : 0 < quad a b c r) (p : Plane)
    (lo : l*p.1 ≤ p.2) (hi : p.2 ≤ r*p.1) (limit : chord a b c l r p ≤ 1) : p∈cell a b c l r := by
  let L := (r*p.1-p.2)/(r-l)
  let R := (p.2-l*p.1)/(r-l)
  have den := sub_pos.mpr lt
  have l0 : 0≤L := div_nonneg (sub_nonneg.mpr hi) den.le
  have r0 : 0≤R := div_nonneg (sub_nonneg.mpr lo) den.le
  have sum : L+R=p.1 := by dsimp [L,R]; field_simp; ring
  have y : L*l+R*r=p.2 := by dsimp [L,R]; field_simp; ring
  let wl := quad a b c l*L
  let wr := quad a b c r*R
  have left0 : 0≤wl := mul_nonneg ql.le l0
  have right0 : 0≤wr := mul_nonneg qr.le r0
  have terms : wl+wr=chord a b c l r p := by
    dsimp [wl,wr,quad,chord,L,R]; field_simp; ring
  have slack : 0≤1-wl-wr := by linarith only [terms,limit]
  let w : Fin 3 → ℝ := ![1-wl-wr,wl,wr]
  let v : Fin 3 → Plane := ![0,rim a b c l,rim a b c r]
  have inside (i : Fin 3) : v i∈cell a b c l r := by
    apply subset_convexHull ℝ _
    fin_cases i <;> simp [v]
  have comb : ∑ i,w i • v i ∈ cell a b c l r :=
    (convex_convexHull ℝ _).sum_mem (fun i _ => by fin_cases i <;> first | exact slack | exact left0 | exact right0)
      (by change (∑ i,w i)=1; rw [Fin.sum_univ_three]; change 1-wl-wr+wl+wr=1; ring)
      (fun i _ => inside i)
  suffices eq : (∑ i,w i • v i)=p by exact eq ▸ comb
  rw [Fin.sum_univ_three]
  ext
  · change (1-wl-wr)*0+wl*(quad a b c l)⁻¹+wr*(quad a b c r)⁻¹=p.1
    simpa [wl,wr,ql.ne',qr.ne',mul_assoc,mul_comm,mul_left_comm] using sum
  · change (1-wl-wr)*0+wl*(l*(quad a b c l)⁻¹)+wr*(r*(quad a b c r)⁻¹)=p.2
    simpa [wl,wr,ql.ne',qr.ne',mul_assoc,mul_comm,mul_left_comm] using y

end
end Tammes.PlanarFan

/-! ### The triangles of a fan cover the polygon -/

namespace Tammes.PlanarFan
variable {N : ℕ}
open Finset Set
noncomputable section

def Consecutive (S : Finset ℝ) (l r : ℝ) := l∈S ∧ r∈S ∧ l<r ∧ ∀ t∈S,t≤l ∨ r≤t

theorem bracket {S : Finset ℝ} (many : 1<S.card) {t : ℝ}
    (down : ∃ a∈S,a≤t) (up : ∃ a∈S,t≤a) :
    ∃ l r, Consecutive S l r ∧ l≤t ∧ t≤r := by
  classical
  let L := S.filter (·≤t)
  obtain ⟨a,ha,at'⟩ := down
  obtain ⟨l,hl,greatest⟩ := exists_max_image L id ⟨a,mem_filter.mpr ⟨ha,at'⟩⟩
  obtain ⟨ls,lt'⟩ := mem_filter.mp hl
  by_cases higher : ∃ r∈S,l<r
  · obtain ⟨z,hz,lz⟩ := higher
    let R := S.filter (l<·)
    obtain ⟨r,hr,least⟩ := exists_min_image R id ⟨z,mem_filter.mpr ⟨hz,lz⟩⟩
    obtain ⟨rs,lr⟩ := mem_filter.mp hr
    have blank (u : ℝ) (us : u∈S) : u≤l ∨ r≤u := by
      rcases le_or_gt u l with le|gt
      · exact Or.inl le
      · exact Or.inr (least u (mem_filter.mpr ⟨us,gt⟩))
    refine ⟨l,r,⟨ls,rs,lr,blank⟩,lt',?_⟩
    by_contra! rt
    exact lr.not_ge (greatest r (mem_filter.mpr ⟨rs,rt.le⟩))
  · have all (u : ℝ) (us : u∈S) : u≤l := le_of_not_gt (fun h => higher ⟨u,us,h⟩)
    obtain ⟨b,hb,tb⟩ := up
    have tl := tb.trans (all b hb)
    have ne : (S.erase l).Nonempty := by
      apply card_pos.mp; rw [card_erase_of_mem ls]; omega
    obtain ⟨v,hv,most⟩ := exists_max_image (S.erase l) id ne
    obtain ⟨vl,vs⟩ := mem_erase.mp hv
    refine ⟨v,l,⟨vs,ls,lt_of_le_of_ne (all _ vs) vl,?_⟩,(all _ vs).trans lt',tl⟩
    intro u us
    by_cases eq : u=l
    · exact Or.inr eq.ge
    · exact Or.inl (most u (mem_erase.mpr ⟨eq,us⟩))

def fanHull (a b c : ℝ) (S : Finset ℝ) := convexHull ℝ (insert (0:Plane) (rim a b c '' (S:Set ℝ)))

theorem half_mem {a b c A B D : ℝ} {S : Finset ℝ} (zero : 0≤D)
    (edge : ∀ t∈S, A*(rim a b c t).1+B*(rim a b c t).2 ≤ D)
    {p : Plane} (hp : p∈fanHull a b c S) : A*p.1+B*p.2 ≤D := by
  apply (convexHull_min _ (convex_linear A B D)) hp
  rintro v (rfl|⟨t,ht,rfl⟩)
  · change A*0+B*0 ≤D; simpa using zero
  · exact edge t ht

theorem fan_cover {a b c : ℝ} {S : Finset ℝ} (many : 1<S.card)
    (pos : ∀ t∈S,0<quad a b c t) (conv : 0≤c) {p : Plane} (hp : p∈fanHull a b c S) :
    ∃ l r, Consecutive S l r ∧ p∈cell a b c l r := by
  classical
  have sn : S.Nonempty := card_pos.mp (by omega)
  let u := S.min' sn; let v := S.max' sn
  have all (t : ℝ) (ht : t∈S) : u≤t ∧ t≤v := ⟨S.min'_le _ ht,S.le_max' _ ht⟩
  have px : 0≤p.1 := by
    have k := half_mem (A:=-1) (B:=0) (D:=0) (by norm_num) (fun t ht => by
      simpa [rim] using (inv_nonneg.mpr (pos t ht).le)) hp
    linarith only [k]
  have lo : u*p.1 ≤ p.2 := by
    have k := half_mem (A:=u) (B:=-1) (D:=0) (by norm_num) (fun t ht => by
      have e := mul_le_mul_of_nonneg_right (all t ht).1 (inv_nonneg.mpr (pos t ht).le)
      change u*(quad a b c t)⁻¹ + -1*(t*(quad a b c t)⁻¹) ≤ 0
      linarith only [e]) hp
    linarith only [k]
  have hi : p.2 ≤ v*p.1 := by
    have k := half_mem (A:=-v) (B:=1) (D:=0) (by norm_num) (fun t ht => by
      have e := mul_le_mul_of_nonneg_right (all t ht).2 (inv_nonneg.mpr (pos t ht).le)
      change -v*(quad a b c t)⁻¹ + 1*(t*(quad a b c t)⁻¹) ≤ 0
      linarith only [e]) hp
    linarith only [k]
  by_cases p0 : p.1=0
  · obtain ⟨l,r,side,_,_⟩ := bracket many ⟨u,S.min'_mem sn,le_rfl⟩ ⟨v,S.max'_mem sn,(all _ (S.min'_mem sn)).2⟩
    have y0 : p.2=0 := by rw [p0] at lo hi; linarith only [lo,hi]
    have eq : p=0 := Prod.ext p0 y0
    refine ⟨l,r,side,?_⟩
    rw [eq]
    apply subset_convexHull ℝ _; simp
  · have xp : 0<p.1 := lt_of_le_of_ne px (Ne.symm p0)
    obtain ⟨l,r,side,lt',tr⟩ := bracket many ⟨u,S.min'_mem sn,(le_div_iff₀ xp).mpr lo⟩
      ⟨v,S.max'_mem sn,(div_le_iff₀ xp).mpr hi⟩
    refine ⟨l,r,side,cell_mem side.2.2.1 (pos _ side.1) (pos _ side.2.1) p ((le_div_iff₀ xp).mp lt') ((div_le_iff₀ xp).mp tr) ?_⟩
    exact half_mem (A:=a-c*l*r) (B:=b+c*(l+r)) (by norm_num) (fun t ht =>
      chord_at a b c l r t (pos t ht) conv (side.2.2.2 t ht) side.2.2.1.le) hp

end
end Tammes.PlanarFan

/-! ### Two triangles of a fan have only a common side or vertex -/

namespace Tammes.PlanarFan
variable {N : ℕ}
open Finset Set
noncomputable section

theorem cell_as_hull (a b c l r : ℝ) : cell a b c l r=fanHull a b c {l,r} := by simp only [cell,fanHull,Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton]
theorem cell_bounds {a b c l r : ℝ} (lr : l<r)
    (hl : 0<quad a b c l) (hr : 0<quad a b c r) {p} (hp : p∈cell a b c l r) :
    0≤p.1 ∧ l*p.1≤p.2 ∧ p.2≤r*p.1 ∧ chord a b c l r p≤1 := by
  rw [cell_as_hull] at hp
  have h (x) (hx : x∈({l,r}:Finset ℝ)) : l≤x ∧ x≤r ∧ 0<quad a b c x := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨le_rfl,lr.le,hl⟩
    · exact ⟨lr.le,le_rfl,hr⟩
  have lo := half_mem (A:=l) (B:=-1) (D:=0) (by norm_num) (fun x hx => by
    change l*(quad a b c x)⁻¹ + -1*(x*(quad a b c x)⁻¹) ≤ 0
    linarith only [mul_le_mul_of_nonneg_right (h x hx).1 (inv_nonneg.mpr (h x hx).2.2.le)]) hp
  have hi := half_mem (A:=-r) (B:=1) (D:=0) (by norm_num) (fun x hx => by
    change -r*(quad a b c x)⁻¹ + 1*(x*(quad a b c x)⁻¹) ≤ 0
    linarith only [mul_le_mul_of_nonneg_right (h x hx).2.1 (inv_nonneg.mpr (h x hx).2.2.le)]) hp
  have px : 0≤p.1 := by
    apply nonneg_of_mul_nonneg_right (a:=r-l) _ (sub_pos.mpr lr)
    linarith only [lo,hi]
  refine ⟨px,by linarith only [lo],by linarith only [hi],?_⟩
  apply half_mem (A:=a-c*l*r) (B:=b+c*(l+r)) (by norm_num) _ hp
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · change (a-c*x*r)*(quad a b c x)⁻¹+(b+c*(x+r))*(x*(quad a b c x)⁻¹) ≤ 1
    rw [←mul_inv_cancel₀ hl.ne']; apply le_of_eq; unfold quad; ring
  · change (a-c*l*x)*(quad a b c x)⁻¹+(b+c*(l+x))*(x*(quad a b c x)⁻¹) ≤ 1
    rw [←mul_inv_cancel₀ hr.ne']; apply le_of_eq; unfold quad; ring

theorem endpoint_segment {a b c l r t : ℝ} (lr : l<r) (hl : 0<quad a b c l) (hr : 0<quad a b c r)
    (endpt : t=l ∨ t=r) {p : Plane} (hp : p∈cell a b c l r) (on : p.2=t*p.1) :
    p ∈ convexHull ℝ ({0,rim a b c t}:Set Plane) := by
  let w := quad a b c t*p.1
  have h := cell_bounds lr hl hr hp
  have qt : 0<quad a b c t := endpt.elim (fun e => e ▸ hl) (fun e => e ▸ hr)
  have w0 : 0≤w := mul_nonneg qt.le h.1
  have w1 : w≤1 := by
    have e : chord a b c l r p=w := by
      unfold chord w quad
      rw [on]
      rcases endpt with rfl|rfl <;> ring
    exact e ▸ h.2.2.2
  have h0 : (0:Plane)∈convexHull ℝ ({0,rim a b c t}:Set Plane) := subset_convexHull ℝ _ (by simp)
  have h1 : rim a b c t ∈ convexHull ℝ ({0,rim a b c t}:Set Plane) := subset_convexHull ℝ _ (by simp)
  have blend := (convex_convexHull ℝ ({0,rim a b c t}:Set Plane)) h0 h1 (sub_nonneg.mpr w1) w0 (sub_add_cancel 1 w)
  simp only [smul_zero,zero_add] at blend
  have e : w • rim a b c t=p := by
    apply Prod.ext
    · change (quad a b c t*p.1)*(quad a b c t)⁻¹=p.1
      field_simp
    · change (quad a b c t*p.1)*(t*(quad a b c t)⁻¹)=p.2
      rw [on]; field_simp
      <;> ring
  exact e ▸ blend

theorem ordered_intervals {S : Finset ℝ} {l r u v : ℝ} (h : Consecutive S l r) (g : Consecutive S u v) :
    (l=u ∧ r=v) ∨ r≤u ∨ v≤l := by
  rcases lt_trichotomy l u with lt|eq|gt
  · exact Or.inr (Or.inl ((h.2.2.2 u g.1).resolve_left lt.not_ge))
  · subst u
    left; refine ⟨rfl,le_antisymm ?_ ?_⟩
    · exact (h.2.2.2 v g.2.1).resolve_left g.2.2.1.not_ge
    · exact (g.2.2.2 r h.2.1).resolve_left h.2.2.1.not_ge
  · exact Or.inr (Or.inr ((g.2.2.2 l h.1).resolve_left gt.not_ge))

end
end Tammes.PlanarFan

/-! ### Coordinates on the circle through the vertices of a facet -/

namespace Tammes.Geo
variable {N : ℕ}
open scoped RealInnerProductSpace
noncomputable section

def chordWeight (a b : V) := 1-⟪a,b⟫
def chordDirection (a b : V) := (chordWeight a b)⁻¹ • (b-a)
theorem chordWeight_pos {Y : (Fin N → V)} (h : admissible Y) {a i : Fin N} (ne : a≠i) :
    0<chordWeight (Y a) (Y i) := sub_pos.mpr (exposed_by_label h ne)

theorem direction_sq {a b : V} (ha : ‖a‖=1) (hb : ‖b‖=1) (pos : 0<chordWeight a b) :
    ‖chordDirection a b‖^2 = 2/chordWeight a b := by
  have q : ‖b-a‖^2=2*chordWeight a b := by
    rw [norm_sub_sq_real,ha,hb]; unfold chordWeight; rw [real_inner_comm a b]; ring
  rw [chordDirection,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),mul_pow,q]
  field_simp
  <;> ring

theorem reconstruct (a b : V) (h : 0<chordWeight a b) : b=a+chordWeight a b • chordDirection a b := by
  rw [chordDirection,smul_smul,mul_inv_cancel₀ h.ne',one_smul]; abel

theorem direction_injective {Y : (Fin N → V)} (hy : admissible Y) {a i j : Fin N} (ai : a≠i) (aj : a≠j)
    (eq : chordDirection (Y a) (Y i)=chordDirection (Y a) (Y j)) : i=j := by
  have pi := chordWeight_pos hy ai; have pj := chordWeight_pos hy aj
  have p := direction_sq (hy.2 a) (hy.2 i) pi
  rw [eq,direction_sq (hy.2 a) (hy.2 j) pj] at p
  have w : chordWeight (Y a) (Y i)=chordWeight (Y a) (Y j) := by
    field_simp [pi.ne',pj.ne'] at p; linarith only [p]
  apply hy.1
  calc
    Y i = _ := reconstruct _ _ pi
    _ = _ := by rw [w,eq]
    _ = Y j := (reconstruct _ _ pj).symm

theorem direction_eqs {a x n : V} {d : ℝ} (ha : ‖a‖=1) (h : 0<chordWeight a x)
    (na : ⟪n,a⟫=d) (nx : ⟪n,x⟫=d) : ⟪n,chordDirection a x⟫=0 ∧ ⟪a,chordDirection a x⟫= -1 := by
  simp only [chordDirection,real_inner_smul_right,inner_sub_right,na,nx,sub_self,mul_zero,real_inner_self_eq_norm_sq,ha,one_pow,true_and]
  have q : ⟪a,x⟫-1= -chordWeight a x := by unfold chordWeight; ring
  rw [q,mul_neg,inv_mul_cancel₀ h.ne']

private theorem gram (a b c : V) :
    (PhysicalFace.oriented a b c)^2 = ⟪a,a⟫*⟪b,b⟫*⟪c,c⟫-⟪a,a⟫*⟪b,c⟫^2-⟪b,b⟫*⟪a,c⟫^2-
    ⟪c,c⟫*⟪a,b⟫^2+2*⟪a,b⟫*⟪a,c⟫*⟪b,c⟫ := by
  simp only [PhysicalFace.oriented,←Harmonic.dot3_inner,Harmonic.dot3]
  ring

private theorem orth_zero {v a b c : V} (ori : PhysicalFace.oriented a b c≠0)
    (ha : ⟪v,a⟫=0) (hb : ⟪v,b⟫=0) (hc : ⟪v,c⟫=0) : v=0 := by
  have e := PhysicalFace.four_vectors v a b c v
  simp only [ha,hb,hc,zero_mul,add_zero] at e
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp e).resolve_right ori)

theorem chord_line {n a B D H : V} {s : ℝ} (hn : ‖n‖=1) (ha : ‖a‖=1) (hs : ⟪n,a⟫=s)
    (low : 0<s) (top : s<1) (nonzero : D≠0) (nd : ⟪n,D⟫=0) (ad : ⟪a,D⟫=0)
    (nh : ⟪n,H-B⟫=0) (ah : ⟪a,H-B⟫=0) :
    H = B + (⟪H-B,D⟫/‖D‖^2) • D := by
  have ds := sq_pos_of_pos (norm_pos_iff.mpr nonzero)
  have lam : 0<1-s^2 := by nlinarith only [mul_pos (sub_pos.mpr top) (by linarith only [low] : 0<1+s)]
  have g := gram n a D
  simp only [nd,ad,hs,real_inner_self_eq_norm_sq,hn,ha,one_pow,mul_one,one_mul,zero_pow (by decide : 2≠0),mul_zero,sub_zero,add_zero] at g
  have ori : PhysicalFace.oriented n a D≠0 := by
    intro e; rw [e,zero_pow (by decide : 2≠0)] at g
    nlinarith only [g,mul_pos lam ds]
  let t := ⟪H-B,D⟫/‖D‖^2
  have z : H-B-t • D = 0 := by
    apply orth_zero (a:=n) (b:=a) (c:=D) ori
    · rw [real_inner_comm,inner_sub_right,nh,real_inner_smul_right,nd]; ring
    · rw [real_inner_comm,inner_sub_right,ah,real_inner_smul_right,ad]; ring
    · rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ds.ne').symm
  change H=B+t • D
  have := sub_eq_zero.mp z
  rw [←this]; abel

end
end Tammes.Geo

/-! ### A facet in these coordinates -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset PlanarFan
open scoped RealInnerProductSpace
noncomputable section

def planeLinear (B D : V) : Plane →ₗ[ℝ] V where
  toFun p := p.1 • B+p.2 • D
  map_add' p q := by change (p.1+q.1) • B+(p.2+q.2) • D=_; rw [add_smul,add_smul]; abel
  map_smul' r p := by change (r*p.1) • B+(r*p.2) • D = r • (p.1 • B+p.2 • D); simp only [smul_add,smul_smul]
def chartMap (a B D : V) : Plane →ᵃ[ℝ] V := AffineMap.const ℝ Plane a + (planeLinear B D).toAffineMap
theorem chart_eq (a B D : V) (p : Plane) : chartMap a B D p = a+(p.1 • B+p.2 • D) := rfl

theorem chart_injective {a B D : V} (hB : ⟪a,B⟫= -1) (hD : ⟪a,D⟫=0) (ne : D≠0) :
    Function.Injective (chartMap a B D) := by
  intro p q eq
  simp only [chart_eq,add_right_inj] at eq
  have x := congrArg (fun z => ⟪a,z⟫) eq
  simp only [inner_add_right,real_inner_smul_right,hB,hD,mul_zero,add_zero,mul_neg,mul_one,neg_inj] at x
  have v := congrArg (fun z => ⟪D,z⟫) eq
  simp only [inner_add_right,real_inner_smul_right,x,add_right_inj] at v
  exact Prod.ext x (mul_right_cancel₀ (by rwa [inner_self_ne_zero]) v)

theorem quad_norm (B D : V) (t : ℝ) :
    quad (‖B‖^2/2) ⟪B,D⟫ (‖D‖^2/2) t = ‖B+t • D‖^2/2 := by
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right]
  unfold quad; ring

structure FanCoordinates (Y : (Fin N → V)) (S : Finset (Fin N)) where
  anchor : Fin N
  member : anchor∈S
  slope : Fin N → ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  map : Plane →ᵃ[ℝ] V
  origin : map 0=Y anchor
  injective : Function.Injective map
  positive : ∀ i∈S.erase anchor, 0<quad a b c (slope i)
  curvature : 0≤c
  separate : Set.InjOn slope (S.erase anchor : Set (Fin N))
  point : ∀ i∈S.erase anchor, map (rim a b c (slope i))=Y i

theorem SupportingPlane.coordinates {Y : (Fin N → V)} (F : SupportingPlane Y) (hy : admissible Y)
    (h3 : 3≤F.labels.card) (height : 0<F.d) : Nonempty (FanCoordinates Y F.labels) := by
  classical
  let S := F.labels
  let a := S.min' F.inhabited
  have ha : a∈S := min'_mem _ _
  have sz : 1<(S.erase a).card := by rw [card_erase_of_mem ha]; dsimp [S]; omega
  obtain ⟨b,c,hb,hc,bc⟩ := one_lt_card_iff.mp sz
  let v (i : Fin N) := chordDirection (Y a) (Y i)
  let B := v b
  let D := v c-B
  let t (i : Fin N) := ⟪v i-B,D⟫/‖D‖^2
  have pos (i) (h : i∈S.erase a) := chordWeight_pos hy (mem_erase.mp h).1.symm
  have on (i) (h : i∈S) := (F.mem_labels i).mp h
  have dirs (i) (h : i∈S.erase a) : ⟪F.n,v i⟫=0 ∧ ⟪Y a,v i⟫= -1 :=
    direction_eqs (hy.2 _) (pos i h) (on _ ha) (on i (mem_erase.mp h).2)
  have dne : D≠0 := by
    intro eq
    have eq' : v c=v b := sub_eq_zero.mp eq
    exact bc (direction_injective hy (mem_erase.mp hb).1.symm (mem_erase.mp hc).1.symm eq'.symm)
  have orth : ⟪F.n,D⟫=0 ∧ ⟪Y a,D⟫=0 := by
    simp [D,B,inner_sub_right,dirs b hb,dirs c hc]
  have top : F.d<1 := by
    have le : F.d≤1 := (on a ha) ▸ (by simpa [F.unit,hy.2] using real_inner_le_norm F.n (Y a))
    apply lt_of_le_of_ne le
    intro eq
    have same (i) (h : i∈S) : F.n=Y i := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      have q := norm_sub_sq_real F.n (Y i)
      rw [F.unit,hy.2,on i h,eq] at q
      nlinarith only [q]
    exact (mem_erase.mp hb).1 (hy.1 ((same b (mem_erase.mp hb).2).symm.trans (same a ha)))
  have expr (i) (h : i∈S.erase a) : v i=B+t i • D :=
    chord_line F.unit (hy.2 _) (on a ha) height top dne orth.1 orth.2
      (by rw [inner_sub_right,(dirs i h).1,(dirs b hb).1]; ring)
      (by rw [inner_sub_right,(dirs i h).2,(dirs b hb).2]; ring)
  let qa := ‖B‖^2/2; let qb := ⟪B,D⟫; let qc := ‖D‖^2/2
  have qi (i) (h : i∈S.erase a) : quad qa qb qc (t i)=(chordWeight (Y a) (Y i))⁻¹ := by
    rw [show quad qa qb qc (t i)=‖B+t i • D‖^2/2 from quad_norm ..,←expr i h]
    have val := direction_sq (hy.2 a) (hy.2 i) (pos i h)
    change ‖v i‖^2 = _ at val
    rw [val]; ring
  refine ⟨⟨a,ha,t,qa,qb,qc,chartMap (Y a) B D,by simp [chart_eq],chart_injective (dirs b hb).2 orth.2 dne,
    fun i h => (qi i h).symm ▸ inv_pos.mpr (pos i h),by dsimp [qc]; positivity,?_,?_⟩⟩
  · intro i hi j hj eq
    apply direction_injective hy (mem_erase.mp hi).1.symm (mem_erase.mp hj).1.symm
    exact (expr i hi).trans ((congrArg (fun t => B+t • D) eq).trans (expr j hj).symm)
  · intro i hi
    rw [chart_eq,rim,qi i hi]
    simp only [inv_inv]
    calc
      _ = Y a+chordWeight (Y a) (Y i) • v i := by
        rw [expr i hi,smul_add,smul_smul,mul_comm (t i) (chordWeight (Y a) (Y i))]
      _ = Y i := (reconstruct _ _ (pos i hi)).symm

end
end Tammes.Geo

/-! ### The triangles of one facet -/

namespace Tammes.Geo.FanCoordinates
variable {N : ℕ}
open Finset PlanarFan
noncomputable section
variable {Y : (Fin N → V)} {S : Finset (Fin N)}

def slopes (F : FanCoordinates Y S) := (S.erase F.anchor).image F.slope
def pairs (F : FanCoordinates Y S) : Finset (Fin N × Fin N) := by
  classical
  exact ((S.erase F.anchor) ×ˢ (S.erase F.anchor)).filter (fun p => Consecutive F.slopes (F.slope p.1) (F.slope p.2))
def tiles (F : FanCoordinates Y S) : Finset (Finset (Fin N)) := F.pairs.image (fun p => {F.anchor,p.1,p.2})
theorem slope_card (F : FanCoordinates Y S) : F.slopes.card=(S.erase F.anchor).card :=
  card_image_of_injOn F.separate

theorem config_image (F : FanCoordinates Y S) : F.map '' fanHull F.a F.b F.c F.slopes = geomCell Y S := by
  classical
  rw [fanHull,F.map.image_convexHull,geomCell]
  congr 1
  ext z
  constructor
  · rintro ⟨p,(rfl|⟨u,hu,rfl⟩),rfl⟩
    · exact ⟨F.anchor,F.member,F.origin.symm⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact ⟨i,(mem_erase.mp hi).2,(F.point i hi).symm⟩
  · rintro ⟨i,hi,rfl⟩
    by_cases eq : i=F.anchor
    · exact ⟨0,Set.mem_insert ..,eq ▸ F.origin⟩
    · have e := mem_erase.mpr ⟨eq,hi⟩
      exact ⟨rim F.a F.b F.c (F.slope i),Or.inr ⟨F.slope i,mem_image_of_mem _ e,rfl⟩,F.point i e⟩

theorem tile_image (F : FanCoordinates Y S) {i j : Fin N} (hi : i∈S.erase F.anchor) (hj : j∈S.erase F.anchor) :
    F.map '' cell F.a F.b F.c (F.slope i) (F.slope j) = geomCell Y {F.anchor,i,j} := by
  rw [cell,F.map.image_convexHull,geomCell]
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,F.origin,F.point i hi,F.point j hj]

theorem tile_info (F : FanCoordinates Y S) {t : Finset (Fin N)} (ht : t∈F.tiles) :
    t⊆S ∧ t.card=3 := by
  classical
  obtain ⟨⟨i,j⟩,p,rfl⟩ := mem_image.mp ht
  obtain ⟨co,gap⟩ := mem_filter.mp p
  obtain ⟨hi,hj⟩ := mem_product.mp co
  have ij : i≠j := fun e => gap.2.2.1.ne (congrArg F.slope e)
  refine ⟨?_,?_⟩
  · intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact F.member
    · exact (mem_erase.mp hi).2
    · exact (mem_erase.mp hj).2
  · change ({F.anchor,i,j}:Finset (Fin N)).card=3
    simp [ij,Ne.symm (mem_erase.mp hi).1,Ne.symm (mem_erase.mp hj).1]

theorem polygon_cover (F : FanCoordinates Y S) (h3 : 3≤S.card) :
    geomCell Y S=⋃ t∈F.tiles,geomCell Y t := by
  classical
  ext p
  simp only [Set.mem_iUnion,exists_prop]
  constructor
  · intro hp
    rw [←F.config_image] at hp
    obtain ⟨u,hu,rfl⟩ := hp
    have many : 1<F.slopes.card := by rw [F.slope_card,card_erase_of_mem F.member]; omega
    have pos (x : ℝ) (hx : x∈F.slopes) : 0<quad F.a F.b F.c x := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx; exact F.positive _ hi
    obtain ⟨l,r,gap,ht⟩ := fan_cover many pos F.curvature hu
    obtain ⟨i,hi,el⟩ := mem_image.mp gap.1
    obtain ⟨j,hj,er⟩ := mem_image.mp gap.2.1
    subst l; subst r
    refine ⟨{F.anchor,i,j},mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,gap⟩,rfl⟩,?_⟩
    rw [←F.tile_image hi hj]
    exact ⟨u,ht,rfl⟩
  · rintro ⟨t,ht,hp⟩
    exact convexHull_mono (Set.image_mono (F.tile_info ht).1) hp

end
end Tammes.Geo.FanCoordinates

/-! ### Intersections of triangles of one facet -/

namespace Tammes.Geo.FanCoordinates
variable {N : ℕ}
open Finset PlanarFan
noncomputable section
variable {Y : (Fin N → V)} {S : Finset (Fin N)}

theorem segment_image (F : FanCoordinates Y S) {j : Fin N} (hj : j∈S.erase F.anchor) :
    F.map '' convexHull ℝ ({0,rim F.a F.b F.c (F.slope j)} : Set Plane)=geomCell Y {F.anchor,j} := by
  rw [F.map.image_convexHull,geomCell]
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,F.origin,F.point j hj]

private theorem ordered_overlap (F : FanCoordinates Y S) {i j k l : Fin N}
    (hi : i∈S.erase F.anchor) (hj : j∈S.erase F.anchor) (hk : k∈S.erase F.anchor) (hl : l∈S.erase F.anchor)
    (ij : F.slope i < F.slope j) (kl : F.slope k < F.slope l) (order : F.slope j ≤ F.slope k) :
    geomCell Y {F.anchor,i,j} ∩ geomCell Y {F.anchor,k,l} ⊆ geomCell Y ({F.anchor,i,j}∩{F.anchor,k,l}) := by
  classical
  rintro p ⟨hp,hq⟩
  rw [← F.tile_image hi hj] at hp
  rw [← F.tile_image hk hl] at hq
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨v,hv,eq⟩ := hq
  obtain rfl := F.injective eq
  have a := cell_bounds ij (F.positive _ hi) (F.positive _ hj) hu
  have b := cell_bounds kl (F.positive _ hk) (F.positive _ hl) hv
  rcases lt_or_eq_of_le order with gap|touch
  · have x0 : v.1=0 := by
      by_contra ne
      have lt := mul_lt_mul_of_pos_right gap (lt_of_le_of_ne a.1 (Ne.symm ne))
      linarith only [lt,a.2.2.1,b.2.1]
    have y0 : v.2=0 := by have z := a.2.1; have z' := a.2.2.1; rw [x0] at z z'; linarith only [z,z']
    rw [show v=0 from Prod.ext x0 y0,F.origin]
    exact subset_convexHull ℝ _ ⟨F.anchor,by simp,rfl⟩
  · have same := F.separate hj hk touch
    subst k
    have on : v.2 = F.slope j*v.1 := le_antisymm a.2.2.1 b.2.1
    have hit := endpoint_segment ij (F.positive _ hi) (F.positive _ hj) (Or.inr rfl) hu on
    have seg : F.map v ∈ geomCell Y {F.anchor,j} := F.segment_image hj ▸ (Set.mem_image_of_mem F.map hit)
    apply convexHull_mono (Set.image_mono _) seg
    intro x hx; simp only [Finset.mem_coe,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp

theorem polygon_intersection (F : FanCoordinates Y S) {a b : Finset (Fin N)} (ha : a∈F.tiles) (hb : b∈F.tiles) :
    geomCell Y a ∩ geomCell Y b = geomCell Y (a∩b) := by
  classical
  apply Set.Subset.antisymm _ (Set.subset_inter (convexHull_mono (Set.image_mono (Finset.inter_subset_left ..)))
    (convexHull_mono (Set.image_mono (Finset.inter_subset_right ..))))
  obtain ⟨⟨i,j⟩,hit,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨k,l⟩,hits,rfl⟩ := mem_image.mp hb
  obtain ⟨active,h⟩ := mem_filter.mp hit
  obtain ⟨active',g⟩ := mem_filter.mp hits
  obtain ⟨hi,hj⟩ := mem_product.mp active
  obtain ⟨hk,hl⟩ := mem_product.mp active'
  rcases ordered_intervals h g with ⟨u,v⟩|ord|ord
  · have e := F.separate hi hk u
    have d := F.separate hj hl v
    change i=k at e
    change j=l at d
    subst k; subst l
    simp
  · exact F.ordered_overlap hi hj hk hl h.2.2.1 g.2.2.1 ord
  · rw [Set.inter_comm,Finset.inter_comm]
    exact F.ordered_overlap hk hl hi hj g.2.2.1 h.2.2.1 ord

end
end Tammes.Geo.FanCoordinates

/-! ### The triangles of all facets cover the boundary -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset
open scoped RealInnerProductSpace
noncomputable section

structure Faceted (Y : (Fin N → V)) where
  normal : ∀ S∈facetSets Y, SupportingPlane Y
  labels : ∀ S (hS : S∈facetSets Y), (normal S hS).labels=S
  coordinates : ∀ S∈facetSets Y, FanCoordinates Y S

def chooseFacets {Y : (Fin N → V)} (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) : Faceted Y := by
  classical
  let N := fun S (hs : S∈facetSets Y) => Classical.choose ((mem_facets Y S).mp hs).2
  have ns (S) (hs : S∈facetSets Y) : (N S hs).labels=S := Classical.choose_spec ((mem_facets Y S).mp hs).2
  refine ⟨N,ns,fun S hs => ?_⟩
  let Q := N S hs
  have positive : 0<Q.d := by
    obtain ⟨i,hi⟩ := cap Q.n Q.unit
    exact hh.trans_lt (hi.trans_le (Q.upper i))
  have h3 := ((mem_facets Y S).mp hs).1
  have eq : Q.labels=S := ns S hs
  exact eq ▸ Classical.choice (Q.coordinates hy (eq ▸ h3) positive)

namespace Faceted
def tiles {Y : Fin N → V} (A : Faceted Y) : Finset (Finset (Fin N)) :=
  (facetSets Y).attach.biUnion (fun s => (A.coordinates s.val s.property).tiles)

theorem mem_tiles {Y : Fin N → V} (A : Faceted Y) (t : Finset (Fin N)) : t∈A.tiles ↔
    ∃ (S : Finset (Fin N)) (hS : S∈facetSets Y), t∈(A.coordinates S hS).tiles := by
  constructor
  · intro ht
    obtain ⟨s,_,h⟩ := mem_biUnion.mp ht
    exact ⟨s.val,s.property,h⟩
  · rintro ⟨s,hs,h⟩
    exact mem_biUnion.mpr ⟨⟨s,hs⟩,mem_attach ..,h⟩

theorem tile_card {Y : Fin N → V} (A : Faceted Y) {t} (ht : t∈A.tiles) : t.card=3 := by
  obtain ⟨S,hs,h⟩ := (A.mem_tiles _).mp ht
  exact ((A.coordinates S hs).tile_info h).2

theorem tile_plane {Y : Fin N → V} (A : Faceted Y) {h : ℝ} (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {t} (ht : t∈A.tiles) :
    ∃ (n : V) (d : ℝ), ‖n‖=1 ∧ h<d ∧ (∀ i∈t,⟪n,Y i⟫=d) ∧ ∀ i,⟪n,Y i⟫≤d := by
  obtain ⟨S,hs,ht⟩ := (A.mem_tiles _).mp ht
  let Q := A.normal S hs
  obtain ⟨i,hi⟩ := cap Q.n Q.unit
  refine ⟨Q.n,Q.d,Q.unit,hi.trans_le (Q.upper i),?_,Q.upper⟩
  intro j hj
  apply (Q.mem_labels j).mp
  rw [show Q.labels=S from A.labels S hs]
  exact ((A.coordinates S hs).tile_info ht).1 hj

theorem boundary_tiles {Y : Fin N → V} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) :
    frontier (convexHull ℝ (Set.range Y)) = ⋃ t∈A.tiles,geomCell Y t := by
  rw [boundary_facets hy hh cap]
  ext p
  simp only [Set.mem_iUnion,exists_prop]
  constructor
  · rintro ⟨s,hs,hp⟩
    rw [(A.coordinates s hs).polygon_cover ((mem_facets Y s).mp hs).1] at hp
    simp only [Set.mem_iUnion,exists_prop] at hp
    obtain ⟨t,ht,hp⟩ := hp
    exact ⟨t,(A.mem_tiles _).mpr ⟨s,hs,ht⟩,hp⟩
  · rintro ⟨t,ht,hp⟩
    obtain ⟨s,hs,h⟩ := (A.mem_tiles _).mp ht
    exact ⟨s,hs,convexHull_mono (Set.image_mono ((A.coordinates s hs).tile_info h).1) hp⟩

end Faceted
end
end Tammes.Geo

/-! ### Intersections of triangles of different facets -/

namespace Tammes.Geo
variable {N : ℕ}
open Finset
open scoped RealInnerProductSpace
noncomputable section

theorem cell_mono (Y : (Fin N → V)) {s t : Finset (Fin N)} (sub : s ⊆ t) : geomCell Y s ⊆ geomCell Y t :=
  convexHull_mono (Set.image_mono sub)

private theorem small_intersection {Y : (Fin N → V)} (hy : admissible Y) {s a b : Finset (Fin N)}
    (small : s.card ≤ 2) (sa : a⊆s) (sb : b⊆s) : geomCell Y a ∩ geomCell Y b=geomCell Y (a∩b) := by
  classical
  by_cases ab : a⊆b
  · rw [Finset.inter_eq_left.mpr ab,Set.inter_eq_left.mpr (cell_mono Y ab)]
  by_cases ba : b⊆a
  · rw [Finset.inter_eq_right.mpr ba,Set.inter_eq_right.mpr (cell_mono Y ba)]
  obtain ⟨i,ia,ib⟩ := Finset.not_subset.mp ab
  obtain ⟨j,jb,ja⟩ := Finset.not_subset.mp ba
  have ij : i≠j := fun e => ib (e ▸ jb)
  have cover (k : Fin N) (ks : k∈s) : k=i ∨ k=j := by
    by_contra! bad
    exact (not_lt_of_ge small) (two_lt_card_iff.mpr ⟨i,j,k,sa ia,sb jb,ks,ij,Ne.symm bad.1,Ne.symm bad.2⟩)
  have eqA : a={i} := Finset.ext (fun k => by
    simp only [mem_singleton]
    exact ⟨fun h => (cover k (sa h)).resolve_right (fun e => ja (e ▸ h)),fun e => e ▸ ia⟩)
  have eqB : b={j} := Finset.ext (fun k => by
    simp only [mem_singleton]
    exact ⟨fun h => (cover k (sb h)).resolve_left (fun e => ib (e ▸ h)),fun e => e ▸ jb⟩)
  subst a; subst b
  have dis : ({i}:Finset (Fin N)) ∩ {j} = ∅ := by ext k; simp; grind
  rw [dis]
  simp [geomCell,hy.1.ne ij]

private theorem onPlane_inter {Y : (Fin N → V)} (s : Finset (Fin N)) (P : SupportingPlane Y) :
    onPlane Y s P.n P.d = s∩P.labels := by
  ext i
  simp only [onPlane,SupportingPlane.labels,mem_filter,mem_univ,true_and,mem_inter]

private theorem intersection_on_plane {Y : (Fin N → V)} (P : SupportingPlane Y) {a b : Finset (Fin N)} (h : b⊆P.labels)
    {p : V} (ha : p∈geomCell Y a) (hb : p∈geomCell Y b) : p∈geomCell Y (a∩P.labels) := by
  have point := cell_mono Y h hb
  change p∈geomCell Y (onPlane Y univ P.n P.d) at point
  rw [cutFace Y univ P.n P.d (fun i _ => P.upper i)] at point
  rw [←onPlane_inter,cutFace Y a P.n P.d (fun i _ => P.upper i)]
  exact ⟨ha,point.2⟩

theorem Faceted.tile_intersection {Y : Fin N → V} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0≤h)
    (cap : ∀ n : V, ‖n‖=1 → ∃ i,h<⟪n,Y i⟫) {a b : Finset (Fin N)} (ha : a∈A.tiles) (hb : b∈A.tiles) :
    geomCell Y a ∩ geomCell Y b = geomCell Y (a∩b) := by
  obtain ⟨s,hs,ha⟩ := (A.mem_tiles _).mp ha
  obtain ⟨t,ht,hb⟩ := (A.mem_tiles _).mp hb
  by_cases eq : s=t
  · subst t; exact (A.coordinates s hs).polygon_intersection ha hb
  let P := A.normal s hs; let Q := A.normal t ht
  have sa : a⊆P.labels := A.labels s hs ▸ ((A.coordinates s hs).tile_info ha).1
  have sb : b⊆Q.labels := A.labels t ht ▸ ((A.coordinates t ht).tile_info hb).1
  have different : P.n≠Q.n ∨ P.d≠Q.d := by
    by_contra! bad
    apply eq
    rw [←A.labels s hs,←A.labels t ht]
    change onPlane Y univ P.n P.d=onPlane Y univ Q.n Q.d
    rw [bad.1,bad.2]
  have positive (R : SupportingPlane Y) : 0<R.d := by
    obtain ⟨i,hi⟩ := cap R.n R.unit
    exact hh.trans_lt (hi.trans_le (R.upper i))
  have few := facet_overlap_card hy P.unit Q.unit (positive P) (positive Q) different
  have small := small_intersection (a:=a∩Q.labels) (b:=b∩P.labels) hy few
    (fun i hi => mem_inter.mpr ⟨sa (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩)
    (fun i hi => mem_inter.mpr ⟨(mem_inter.mp hi).2,sb (mem_inter.mp hi).1⟩)
  apply Set.Subset.antisymm _ (Set.subset_inter (cell_mono Y (inter_subset_left ..)) (cell_mono Y (inter_subset_right ..)))
  intro p hp
  have hit : p∈geomCell Y (a∩Q.labels) ∩ geomCell Y (b∩P.labels) :=
    ⟨intersection_on_plane Q sb hp.1 hp.2,intersection_on_plane P sa hp.2 hp.1⟩
  rw [small] at hit
  exact cell_mono Y (fun i hi => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hi).1).1,(mem_inter.mp (mem_inter.mp hi).2).1⟩) hit

end
end Tammes.Geo
