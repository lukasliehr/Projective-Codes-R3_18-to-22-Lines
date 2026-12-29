import Tammes.GeoAtlas



/-! # Euler's formula for a triangulation given by its darts

`euler_ineq`: `V - E + F ≤ 2` for a connected triangulation. `sphere_of_darts`: equality, if there are at most `6 V - 12` darts.

### Maps given by permutations of darts, and the ranks of their gradient matrices -/

noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Tammes.Hull27.Darts
variable {N : ℕ}
abbrev Dart (E : Type) := Bool × E
variable {E F : Type}

def rev (d : Dart E) : Dart E := (!d.1, d.2)
@[simp] theorem rev_rev (d : Dart E) : rev (rev d) = d := by simp [rev]

structure Map (N : ℕ) (E F : Type) where
  src : Dart E → Fin N
  face : Dart E → F
  step : Equiv.Perm (Dart E)
  src_onto : Function.Surjective src
  face_onto : Function.Surjective face
  step_src : ∀ d, src (step d) = src (rev d)
  step_face : ∀ d, face (step d) = face d
  src_cycle : ∀ d e, src d = src e → ∃ n : ℕ, (step ∘ rev)^[n] d = e
  face_cycle : ∀ d e, face d = face e → ∃ n : ℕ, (⇑step)^[n] d = e
def grad {A : Type} [DecidableEq A] (lab : Dart E → A) : Matrix E A ℝ :=
  Matrix.of fun e a => (if lab (false,e) = a then 1 else 0) -
                         (if lab (true,e) = a then 1 else 0)

theorem grad_apply {A : Type} [DecidableEq A] [Fintype A]
    (lab : Dart E → A) (x : A → ℝ) (e : E) :
    (grad lab).mulVecLin x e = x (lab (false,e)) - x (lab (true,e)) := by
  simp [grad, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem grad_ker {A : Type} [DecidableEq A] [Fintype A]
    (lab : Dart E → A) (x : A → ℝ) :
    x ∈ LinearMap.ker (grad lab).mulVecLin ↔ ∀ d, x (lab d) = x (lab (rev d)) :=
  ⟨fun h ⟨b,e⟩ =>
    have he := sub_eq_zero.mp ((grad_apply lab x e).symm.trans (congrFun (LinearMap.mem_ker.mp h) e))
    by cases b; exact he; exact he.symm,
   fun h => LinearMap.mem_ker.mpr (funext fun e =>
     (grad_apply lab x e).trans (sub_eq_zero.mpr (h (false,e))))⟩

theorem descend {A : Type} (lab : Dart E → A) (σ : Dart E → Dart E)
    (surj : Function.Surjective lab)
    (cyc : ∀ d e, lab d = lab e → ∃ n : ℕ, σ^[n] d = e)
    (x : Dart E → ℝ) (hx : ∀ d, x (σ d) = x d) :
    ∃ y : A → ℝ, ∀ d, y (lab d) = x d := by
  obtain ⟨s,hs⟩ := surj.hasRightInverse
  refine ⟨x ∘ s,fun d => ?_⟩
  have eqn : ∀ n : ℕ, x (σ^[n] d) = x d := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',hx,ih]
  obtain ⟨n,hn⟩ := cyc d (s (lab d)) (hs _).symm
  exact (congrArg x hn.symm).trans (eqn n)

def lift {A : Type} (lab : Dart E → A) : (A → ℝ) →ₗ[ℝ] (Dart E → ℝ) where
  toFun x := x ∘ lab
  map_add' _ _ := rfl
  map_smul' _ _ := rfl



def components (M : Map N E F) : ℕ := finrank ℝ (LinearMap.ker (grad M.src).mulVecLin)

theorem components_pos (i0 : Fin N) (M : Map N E F) : 0 < components M :=
  have he : (fun _ : Fin N => (1:ℝ)) ∈ LinearMap.ker (grad M.src).mulVecLin :=
    (grad_ker _ _).mpr fun _ => rfl
  finrank_pos_iff.mpr ⟨⟨⟨_,he⟩,0, fun h => by
    have e : (1:ℝ) = 0 := congrFun (congrArg Subtype.val h) i0
    exact one_ne_zero e⟩⟩


variable [Fintype F] [DecidableEq F]

theorem components_dual (M : Map N E F) :
    components M = finrank ℝ (LinearMap.ker (grad M.face).mulVecLin) := by
  let A := LinearMap.ker (grad M.src).mulVecLin
  let B := LinearMap.ker (grad M.face).mulVecLin
  have eu : A.map (lift M.src) = B.map (lift M.face) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have he := (grad_ker _ _).mp hx
      obtain ⟨y,hy⟩ := descend M.face M.step M.face_onto M.face_cycle (x ∘ M.src) (fun d => by
        rw [Function.comp_apply,Function.comp_apply,M.step_src]; exact (he d).symm)
      exact ⟨y, (grad_ker _ _).mpr (fun d => by rw [hy,hy]; exact he d), funext hy⟩
    · rintro ⟨y,hy,rfl⟩
      have he := (grad_ker _ _).mp hy
      obtain ⟨x,hx⟩ := descend M.src (M.step ∘ rev) M.src_onto M.src_cycle
        (y ∘ M.face) (fun d => by
          simp only [Function.comp_apply, M.step_face]; exact (he d).symm)
      exact ⟨x, (grad_ker _ _).mpr (fun d => by rw [hx,hx]; exact he d), funext hx⟩
  have ea := (A.equivMapOfInjective (lift M.src) M.src_onto.injective_comp_right).finrank_eq
  have eb := (B.equivMapOfInjective (lift M.face) M.face_onto.injective_comp_right).finrank_eq
  rw [eu] at ea
  exact ea.trans eb.symm

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

omit [DecidableEq E] in
theorem boundary_zero (M : Map N E F) :
    LinearMap.range (grad M.face).mulVecLin ≤ LinearMap.ker (grad M.src)ᵀ.mulVecLin := by
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker]
  ext v
  let f : Dart E → ℝ := fun d => (if M.src d = v then 1 else 0) * x (M.face d)
  have h : ∑ d, (f d - f (M.step d)) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp, sub_self]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib] at h
  rw [Matrix.mulVecLin_apply]
  change (∑ i, (grad M.src)ᵀ v i * (grad M.face).mulVecLin x i) = 0
  refine Eq.trans (sum_congr rfl (fun e _ => ?_)) h
  rw [grad_apply]
  simp only [grad, Matrix.transpose_apply, Matrix.of_apply, f, M.step_src,
    M.step_face, rev, Bool.not_true, Bool.not_false]
  ring

theorem integrate_euler (M : Map N E F) (eu : N+Fintype.card F = Fintype.card E + 2 * components M)
    (x : E → ℝ) (hx : x ∈ LinearMap.ker (grad M.src)ᵀ.mulVecLin) : x ∈ LinearMap.range (grad M.face).mulVecLin := by
  have v : (grad M.src).rank + components M=N := by
    simpa [Matrix.rank,components,finrank_pi] using (grad M.src).mulVecLin.finrank_range_add_finrank_ker
  have f : (grad M.face).rank + components M = Fintype.card F := by
    rw [components_dual M]
    simpa [Matrix.rank,finrank_pi] using (grad M.face).mulVecLin.finrank_range_add_finrank_ker
  have e : (grad M.src).rank + finrank ℝ (LinearMap.ker (grad M.src)ᵀ.mulVecLin) = Fintype.card E := by
    rw [← Matrix.rank_transpose (grad M.src)]
    simpa [Matrix.rank,finrank_pi] using (grad M.src)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  have eq := Submodule.eq_of_le_of_finrank_eq (boundary_zero M) (show finrank ℝ (LinearMap.range (grad M.face).mulVecLin) = _ by change (grad M.face).rank = _; omega)
  exact eq.symm ▸ hx

section
variable {E F : Type} {Y : Fin N → Fin N → Prop} {M : Map N E F}
def target (M : Map N E F) (d : Dart E) := M.src (rev d)
def rotate (M : Map N E F) (d : Dart E) := M.step (rev d)
@[simp] theorem rotate_src (M : Map N E F) (d : Dart E) : M.src (rotate M d) = M.src d := by
  simp [rotate, M.step_src]

structure Embeds (Y : Fin N → Fin N → Prop) (M : Map N E F) : Prop where
  simple : ∀ d e, M.src d = M.src e → M.src (rev d) = M.src (rev e) → d = e
  edges : ∀ i j, Y i j ↔ ∃ d, M.src d = i ∧ M.src (rev d) = j

theorem Embeds.adj (h : Embeds Y M) (d : Dart E) : Y (M.src d) (M.src (rev d)) := (h.edges _ _).mpr ⟨d,rfl,rfl⟩
theorem Embeds.reverse (h : Embeds Y M) {i j : Fin N} (he : Y i j) : Y j i := by
  obtain ⟨d,rfl,rfl⟩ := (h.edges _ _).mp he
  simpa using h.adj (rev d)
def Embeds.pick (h : Embeds Y M) (i j : Fin N) (e : Y i j) :=
  Classical.choose ((h.edges i j).mp e)

theorem Embeds.pick_spec (h : Embeds Y M) (i j : Fin N) (e : Y i j) :
    M.src (h.pick i j e) = i ∧ target M (h.pick i j e) = j :=
  Classical.choose_spec ((h.edges i j).mp e)

theorem Embeds.pick_dart (h : Embeds Y M) (d : Dart E) (e : Y (M.src d) (target M d)) :
    h.pick _ _ e = d :=
  h.simple _ _ (h.pick_spec _ _ e).1 (h.pick_spec _ _ e).2

def Embeds.atlas (h : Embeds Y M) : Atlas N where
  edge := Y
  turn i j := if e : Y i j then target M (M.step (h.pick i j e)) else i

theorem Embeds.recover (h : Embeds Y M) (d : Dart E) :
    h.atlas.turn (M.src d) (target M d) = target M (M.step d) := by
  simp only [atlas, dif_pos (show Y (M.src d) (target M d) from h.adj d),h.pick_dart]

theorem Embeds.arc (h : Embeds Y M) (d : Dart E) :
    h.atlas.Arc (M.src d) (M.src (M.step d)) (M.src (M.step (M.step d))) := by
  rw [M.step_src (M.step d),M.step_src d]
  exact ⟨h.adj d,h.recover d⟩
theorem Embeds.local_cycle (h : Embeds Y M) : h.atlas.LocalCycle := by
  intro u P hp x hx px y hy
  obtain ⟨d,hd,tx⟩ := (h.edges _ _).mp (h.reverse hx)
  obtain ⟨e,he,ty⟩ := (h.edges _ _).mp (h.reverse hy)
  have hh : P (target M d) := by rw [target,tx]; exact px
  have hn (n : ℕ) : M.src ((rotate M)^[n] d) = u ∧ P (target M ((rotate M)^[n] d)) := by
    induction n with
    | zero => exact ⟨hd,hh⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(rotate_src M _).trans ih.1,?_⟩
      have e := h.recover (rev ((rotate M)^[n] d))
      have ax : h.atlas.edge (target M ((rotate M)^[n] d)) u := by
        rw [← ih.1]; exact h.reverse (h.adj _)
      have ha := hp _ ax ih.2
      simp only [target,rev_rev,ih.1] at e
      rw [target,rotate,← e]; exact ha
  obtain ⟨n,eq⟩ := M.src_cycle d e (hd.trans he.symm)
  rw [←ty,←eq]; exact (hn n).2

section
def directed (M : Map N E F) (x u : Fin N) (d : Dart E) : ℝ :=
  (if M.src d = x ∧ target M d = u then 1 else 0) -
  (if M.src d = u ∧ target M d = x then 1 else 0)
def value (z : E → ℝ) (d : Dart E) : ℝ := if d.1 then -z d.2 else z d.2

variable [DecidableEq E]
def pulse (d : Dart E) (k : E) : ℝ := if k = d.2 then (if d.1 then -1 else 1) else 0

theorem pulse_val (h : Embeds Y M) (d e : Dart E) :
    value (pulse d) e = directed M (M.src d) (target M d) e := by
  have f : (M.src e = M.src d ∧ target M e = target M d) ↔ e = d :=
    ⟨fun p => h.simple e d p.1 p.2, fun eq => by rw [eq]; simp⟩
  have g : (M.src e = target M d ∧ target M e = M.src d) ↔ e = rev d :=
    ⟨fun p => h.simple e _ p.1 (by rw [rev_rev]; exact p.2),
      fun eq => by rw [eq]; simp [target]⟩
  rw [directed,if_congr f rfl rfl,if_congr g rfl rfl]
  rcases d with ⟨b,k⟩
  rcases e with ⟨c,l⟩
  cases b <;> cases c <;> simp [value,pulse,rev] <;> split <;> norm_num

variable [Fintype E]

theorem div_pulse (M : Map N E F) (d : Dart E) (v : Fin N) :
    (grad M.src)ᵀ.mulVecLin (pulse d) v =
    (if M.src d = v then 1 else 0) - (if target M d = v then 1 else 0) := by
  rcases d with ⟨b,k⟩
  cases b <;> simp [pulse, target, rev, Matrix.vecMul, dotProduct,grad, ite_mul] <;> ring

end
variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
open Atlas

omit [Fintype F] [DecidableEq F] in
theorem Embeds.route (h : Embeds Y M) (L : Route N) (fit : h.atlas.Fits L) :
    ∃ z : E → ℝ, (∀ v, (grad M.src)ᵀ.mulVecLin z v = flux L v) ∧
      ∀ d, value z d = wind L (M.src d) (target M d) := by
  induction L with
  | nil => exact ⟨0,by simp [flux],by simp [value,wind]⟩
  | cons ij L ih =>
    obtain ⟨z,hz,he⟩ := ih (fun e eh => fit e (List.mem_cons_of_mem _ eh))
    obtain ⟨d,hi,hj⟩ := (h.edges _ _).mp (fit ij List.mem_cons_self)
    have ej : target M d = ij.2 := hj
    refine ⟨pulse d + z,?_,?_⟩
    · intro v
      rw [map_add,Pi.add_apply,div_pulse,hz,hi,ej]
      simp [flux,hit]
    · intro k
      have e : value (pulse d + z) k = value (pulse d) k + value z k := by
        unfold value; split <;> simp [add_comm]
      rw [e, pulse_val h, hi,ej, he]
      simp [wind,mark,directed,hit,eq_comm,mul_ite,ite_and]
      split_ifs <;> simp_all

omit [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] in
theorem Embeds.read_face (h : Embeds Y M) (p : F → ℝ) :
    ∃ q : Fin N → Fin N → ℝ, ∀ d : Dart E, q (M.src d) (target M d) = p (M.face d) :=
  ⟨fun x u => if e : Y x u then p (M.face (h.pick x u e)) else 0,
   fun d => by simp only [dif_pos (show Y (M.src d) (target M d) from h.adj d),h.pick_dart]⟩

theorem Embeds.fill (h : Embeds Y M) (eu : N+Fintype.card F = Fintype.card E + 2 * components M) : h.atlas.Fills := by
  intro L fit zero
  obtain ⟨z,hz,he⟩ := h.route L fit
  have hc : z ∈ LinearMap.ker (grad M.src)ᵀ.mulVecLin :=
    LinearMap.mem_ker.mpr (funext fun i => (hz i).trans (zero i))
  obtain ⟨p,hp⟩ := integrate_euler M eu z hc
  obtain ⟨q,hq⟩ := h.read_face p
  refine ⟨q,?_⟩
  intro x u xu
  obtain ⟨d,rfl,rfl⟩ := (h.edges _ _).mp xu
  have revq : q (target M d) (M.src d) = p (M.face (rev d)) := by
    simpa only [target,rev_rev] using hq (rev d)
  have ht : q (target M d) (target M (M.step d)) = p (M.face d) := by
    rw [← M.step_face d,← hq, M.step_src]; rfl
  change q (M.src d) (target M d) = q (target M d) (h.atlas.turn (M.src d) (target M d)) ∧
    q (M.src d) (target M d) - q (target M d) (M.src d) = wind L (M.src d) (target M d)
  rw [h.recover,ht,hq,revq,← he,←hp]
  rcases d with ⟨b,k⟩
  cases b <;> simp only [value,rev,grad_apply,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true] <;> simp [neg_sub]

end

end Tammes.Hull27.Darts

/-! ### The darts and the faces of a triangulation, numbered -/

namespace Tammes.Hull27
variable {N : ℕ}
open Finset
open scoped Classical
noncomputable section

/-- Oriented edges and their canonical order representatives. -/
abbrev Ends (A : Atlas N) := {p : Fin N × Fin N // A.edge p.1 p.2}
abbrev Seg (A : Atlas N) := {p : Fin N × Fin N // A.edge p.1 p.2 ∧ p.1<p.2}

namespace Atlas
variable {A : Atlas N}
def tile (A : Atlas N) (e : Ends A) : Finset (Fin N) := {e.val.1,e.val.2,A.turn e.val.1 e.val.2}
def surface (A : Atlas N) := univ.image A.tile
def leftFace (A : Atlas N) (e : Ends A) : A.surface := ⟨A.tile e,mem_image_of_mem _ (mem_univ _)⟩

theorem Regular.cornerE (r : A.Regular) (pure : A.Pure) (e : Ends A) :
    A.Tri e.val.1 e.val.2 (A.turn e.val.1 e.val.2) := by
  obtain ⟨k,f⟩ := pure _ _ e.property
  rw [f.a.next]; exact f

namespace Regular
variable (r : A.Regular) (pure : A.Pure)
include r in
theorem relation_iff (a b : Fin N) : relation A a b=true ↔ A.edge a b := by simp [relation]

def reverse (r : A.Regular) (e : Ends A) : Ends A := ⟨(e.val.2,e.val.1),r.rev e.property⟩
def advance (r : A.Regular) (e : Ends A) : Ends A :=
  ⟨(e.val.2,A.turn e.val.1 e.val.2),r.post e.property⟩
def orient (r : A.Regular) (e : Darts.Dart (Seg A)) : Ends A :=
  let a : Ends A := ⟨e.2.val,e.2.property.1⟩
  if e.1 then r.reverse a else a

theorem orient_reverse (d : Darts.Dart (Seg A)) : r.orient (Darts.rev d)=r.reverse (r.orient d) := by
  obtain ⟨b,e⟩ := d
  cases b <;> rfl

theorem orient_bijective : Function.Bijective r.orient := by
  constructor
  · rintro ⟨b,⟨⟨i,j⟩,e,ij⟩⟩ ⟨c,⟨⟨k,l⟩,f,kl⟩⟩ same
    change i<j at ij
    change k<l at kl
    have p := congrArg (fun e : Ends A => e.val) same
    cases b <;> cases c <;> simp [orient,reverse] at p <;> obtain ⟨rfl,rfl⟩ := p <;>
      first | rfl | exact (lt_asymm ij kl).elim
  · rintro ⟨⟨i,j⟩,a⟩
    change A.edge i j at a
    rcases lt_or_gt_of_ne (r.ne a) with h|h
    · exact ⟨⟨false,⟨(i,j),a,h⟩⟩,rfl⟩
    · exact ⟨⟨true,⟨(j,i),r.rev a,h⟩⟩,rfl⟩

def bij (r : A.Regular) : Darts.Dart (Seg A) ≃ Ends A := Equiv.ofBijective r.orient r.orient_bijective

include r pure in
theorem advance_twice (e : Ends A) :
    (r.advance (r.advance e)).val=(A.turn e.val.1 e.val.2,e.val.1) := by
  exact Prod.ext rfl (r.cornerE pure e).b.next

include r pure in
theorem advance_three (e : Ends A) : r.advance (r.advance (r.advance e)) = e := by
  apply Subtype.ext
  change ((r.advance (r.advance e)).val.2,A.turn (r.advance (r.advance e)).val.1 (r.advance (r.advance e)).val.2)=_
  rw [r.advance_twice pure]
  exact Prod.ext rfl (r.cornerE pure e).c.next

def step (r : A.Regular) (p : A.Pure) : Equiv.Perm (Ends A) :=
  ⟨r.advance,fun e => r.advance (r.advance e),r.advance_three p,r.advance_three p⟩

include r pure in
theorem advances_face (e : Ends A) : A.tile (r.advance e) = A.tile e := by
  have f := r.cornerE pure e
  change ({e.val.2,A.turn e.val.1 e.val.2,A.turn e.val.2 (A.turn e.val.1 e.val.2)} : Finset (Fin N)) = _
  rw [f.b.next]
  ext i; simp [tile]; tauto

include r pure in
theorem triangle_vertices (e : Ends A) :
    e.val.1≠e.val.2 ∧ e.val.2≠A.turn e.val.1 e.val.2 ∧ A.turn e.val.1 e.val.2≠e.val.1 :=
  ⟨r.ne e.property,r.ne (r.cornerE pure e).b.edge,r.ne (r.cornerE pure e).c.edge⟩

include r pure in
theorem tile_source_unique (e f : Ends A) (same : A.tile e=A.tile f) (src : e.val.1=f.val.1) : e=f := by
  obtain ⟨⟨a,b⟩,ab⟩ := e
  obtain ⟨⟨c,d⟩,cd⟩ := f
  change a=c at src
  subst c
  have g := r.cornerE pure ⟨(a,b),ab⟩
  have h := r.cornerE pure ⟨(a,d),cd⟩
  change A.Tri a b (A.turn a b) at g
  change A.Tri a d (A.turn a d) at h
  by_cases bd : b=d
  · subst d; rfl
  change ({a,b,A.turn a b}:Finset (Fin N))={a,d,A.turn a d} at same
  have u : b∈({a,d,A.turn a d}:Finset (Fin N)) := by rw [←same];simp
  have v : d∈({a,b,A.turn a b}:Finset (Fin N)) := by rw [same];simp
  have ba := (r.ne g.a.edge).symm
  have da := (r.ne h.a.edge).symm
  simp only [mem_insert,mem_singleton] at u v
  have eqb := (u.resolve_left ba).resolve_left bd
  have eqd := (v.resolve_left da).resolve_left (Ne.symm bd)
  have cyc1 : A.Arc b a d := by rw [eqb]; exact h.c
  have cyc2 : A.Arc d a b := by rw [eqd]; exact g.c
  exact (cyc1.not_rev r cyc2).elim

include r pure in
theorem tile_fiber (e f : Ends A) (same : A.tile e=A.tile f) :
    f=e ∨ f=r.advance e ∨ f=r.advance (r.advance e) := by
  have h : f.val.1∈A.tile e := same.symm ▸ (show f.val.1∈A.tile f by simp [tile])
  simp only [tile,mem_insert,mem_singleton] at h
  rcases h with a|b|c
  · exact Or.inl (r.tile_source_unique pure f e same.symm a)
  · exact Or.inr (Or.inl (r.tile_source_unique pure f _ (same.symm.trans (r.advances_face pure e).symm) b))
  · refine Or.inr (Or.inr (r.tile_source_unique pure f _ ?_ ?_))
    · rw [r.advances_face pure,r.advances_face pure,same]
    · rw [r.advance_twice pure]; exact c


end Regular
end Atlas
end
end Tammes.Hull27

/-! ### The map of a triangulation -/

namespace Tammes.Hull27.Atlas.Regular
variable {N : ℕ}
open Tammes.Hull27.Darts Finset
open scoped Classical
noncomputable section
variable {A : Atlas N} (r : A.Regular) (hp : A.Pure)

def ringStep (r : A.Regular) (hp : A.Pure) : Equiv.Perm (Dart (Seg A)) :=
  r.bij.trans ((r.step hp).trans r.bij.symm)
theorem step_eq (d : Dart (Seg A)) :
    r.orient (r.ringStep hp d) = r.advance (r.orient d) := r.bij.apply_symm_apply _
def start (r : A.Regular) (d : Dart (Seg A)) := (r.orient d).val.1
def tileOf (r : A.Regular) (d : Dart (Seg A)) := A.leftFace (r.orient d)
theorem next_at (d : Dart (Seg A)) :
    r.start (r.ringStep hp d) = r.start (Darts.rev d) := by
  unfold start
  rw [r.step_eq hp,r.orient_reverse];rfl
theorem end_at (d : Dart (Seg A)) :
    r.start (Darts.rev (r.ringStep hp d)) = A.turn (r.start d) (r.start (Darts.rev d)) := by
  unfold start
  rw [r.orient_reverse,r.step_eq hp,r.orient_reverse];rfl

theorem simple (d e : Dart (Seg A)) (s : r.start d=r.start e) (t : r.start (Darts.rev d)=r.start (Darts.rev e)) : d=e := by
  apply r.orient_bijective.1
  apply Subtype.ext
  unfold start at t
  rw [r.orient_reverse,r.orient_reverse] at t
  exact Prod.ext s t
include r in
theorem identifies (i j : Fin N) :
    A.edge i j ↔ ∃ d : Dart (Seg A),r.start d=i ∧ r.start (Darts.rev d)=j := by
  constructor
  · intro e
    obtain ⟨d,hd⟩ := r.orient_bijective.2 ⟨(i,j),e⟩
    exact ⟨d,by unfold start;rw [hd],by unfold start;rw [r.orient_reverse,hd];rfl⟩
  · rintro ⟨d,rfl,rfl⟩
    unfold start
    rw [r.orient_reverse]
    exact (r.orient d).property

theorem around_vertex (d e : Dart (Seg A)) (src : r.start d=r.start e) :
    ∃ n : ℕ, (r.ringStep hp ∘ Darts.rev)^[n] d=e := by
  let g := r.ringStep hp ∘ Darts.rev
  let u := r.start d
  let P (x : Fin N) := ∃ n : ℕ, r.start (g^[n] d)=u ∧ r.start (Darts.rev (g^[n] d))=x
  have go (x) (_ : A.edge x u) (h : P x) : P (A.turn x u) := by
    obtain ⟨n,s,t⟩ := h
    refine ⟨n+1,?_,?_⟩ <;> rw [Function.iterate_succ_apply',show g = r.ringStep hp ∘ Darts.rev from rfl,Function.comp_apply]
    · rw [r.next_at hp,rev_rev]; exact s
    · rw [r.end_at hp,rev_rev];exact congrArg₂ A.turn t s
  have edge (b : Dart (Seg A)) := (r.identifies _ _).mpr ⟨b,rfl,rfl⟩
  have he : A.edge (r.start (Darts.rev e)) u := by rw [show u = r.start e from src];exact r.rev (edge e)
  obtain ⟨n,s,t⟩ := r.cycle u P go _ (r.rev (edge d)) ⟨0,rfl,rfl⟩ _ he
  exact ⟨n,r.simple _ _ (s.trans src) t⟩

theorem around_face (d e : Dart (Seg A)) (same : r.tileOf d=r.tileOf e) :
    ∃ n : ℕ,(⇑(r.ringStep hp))^[n] d=e := by
  rcases r.tile_fiber hp (r.orient d) (r.orient e) (congrArg Subtype.val same) with f|f|f
  · exact ⟨0,r.orient_bijective.1 f.symm⟩
  · exact ⟨1,r.orient_bijective.1 ((r.step_eq hp d).trans f.symm)⟩
  · refine ⟨2,r.orient_bijective.1 ?_⟩
    change r.orient (r.ringStep hp (r.ringStep hp d))=_
    rw [r.step_eq hp,r.step_eq hp,f]

def surfaceMap (r : A.Regular) (hp : A.Pure) : Map N (Seg A) ↥A.surface where
  src := r.start
  face := r.tileOf
  step := r.ringStep hp
  src_onto i := by
    obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) (r.degree i))
    obtain ⟨d,hd,_⟩ := (r.identifies i j).mp (mem_nbr.mp hj)
    exact ⟨d,hd⟩
  face_onto f := by
    obtain ⟨e,_,ef⟩ := mem_image.mp f.2
    obtain ⟨d,rfl⟩ := r.orient_bijective.2 e
    exact ⟨d,Subtype.ext ef⟩
  step_src := r.next_at hp
  step_face d := by
    apply Subtype.ext
    change A.tile (r.orient (r.ringStep hp d))=A.tile (r.orient d)
    rw [r.step_eq hp,r.advances_face hp]
  src_cycle := r.around_vertex hp
  face_cycle := r.around_face hp

theorem embedded : Embeds A.edge (r.surfaceMap hp) :=
  ⟨r.simple,r.identifies⟩

theorem fills (eu : N+Fintype.card ↥A.surface = Fintype.card (Seg A)+2*components (r.surfaceMap hp)) :
    A.Fills := by
  intro L fit zero
  have emb := r.embedded hp
  obtain ⟨p,body⟩ := emb.fill eu L fit zero
  refine ⟨p,fun x y xy => ?_⟩
  obtain ⟨d,hd,hy⟩ := (r.identifies x y).mp xy
  have eq := emb.recover d
  change emb.atlas.turn (r.start d) (r.start (Darts.rev d)) = r.start (Darts.rev (r.ringStep hp d)) at eq
  rw [r.end_at hp,hd,hy] at eq
  rw [←eq]
  exact body x y xy

end
end Tammes.Hull27.Atlas.Regular

/-! ### Euler's inequality -/

namespace Tammes.Hull27.Atlas.Regular
variable {N : ℕ}
open Tammes.Hull27.Darts Finset Module Matrix
open scoped Classical
noncomputable section
variable {A : Atlas N} (r : A.Regular) (hp : A.Pure)

include r in
theorem edge_count : Fintype.card (Ends A)=2*Fintype.card (Seg A) := by
  rw [←Fintype.card_congr r.bij]
  simp [Dart]

theorem total_nbr (A : Atlas N) : (∑ i,(A.nbr i).card)=Fintype.card (Ends A) := by
  let equiv : (Σ i,↥(A.nbr i)) ≃ Ends A :=
    ⟨fun x => ⟨(x.1,x.2.val),mem_nbr.mp x.2.property⟩,
      fun e => ⟨e.val.1,⟨e.val.2,mem_nbr.mpr e.property⟩⟩,fun _ => rfl,fun _ => rfl⟩
  rw [←Fintype.card_congr equiv,Fintype.card_sigma]
  simp only [Fintype.card_coe]

include r hp in
theorem face_count : Fintype.card (Ends A)=3*Fintype.card ↥A.surface := by
  have single (f : A.surface) : (univ.filter (fun e => A.leftFace e = f)).card=3 := by
    obtain ⟨e,_,he⟩ := mem_image.mp f.2
    have eq : A.leftFace e=f := Subtype.ext he
    have fiber : univ.filter (fun d => A.leftFace d = f) = {e,r.advance e,r.advance (r.advance e)} := by
      ext d
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · intro h
        exact r.tile_fiber hp e d (congrArg Subtype.val (eq.trans h.symm))
      · rintro (rfl|rfl|rfl)
        · exact eq
        · exact (show A.leftFace (r.advance e)=A.leftFace e from Subtype.ext (r.advances_face hp e)).trans eq
        · apply Subtype.ext;change A.tile _=_
          rw [r.advances_face hp,r.advances_face hp];exact he
    have ⟨x,y,z⟩ := r.triangle_vertices hp e
    have ne1 : e≠r.advance e := fun h => x (congrArg (fun d : Ends A => d.val.1) h)
    have ne2 : e≠r.advance (r.advance e) := by
      intro h
      have t := congrArg (fun d : Ends A => d.val.1) h
      change e.val.1=(r.advance (r.advance e)).val.1 at t
      rw [r.advance_twice hp] at t
      exact z t.symm
    have ne3 : r.advance e≠r.advance (r.advance e) := fun h => y (congrArg (fun d : Ends A => d.val.1) h)
    rw [fiber]
    simp [ne1,ne2,ne3]
  have total := Finset.sum_card_fiberwise_eq_card_filter (s:=univ) (t:=univ) (g:=A.leftFace)
  simpa [single,mul_comm] using total.symm

include r hp in
theorem connected_component (i0 : Fin N) (link : Linked (relation A) (support (relation A))) :
    components (r.surfaceMap hp)=1 := by
  let M := r.surfaceMap hp
  let K := LinearMap.ker (grad M.src).mulVecLin
  let probe : K →ₗ[ℝ] ℝ := (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N => ℝ) i0).comp K.subtype
  have point (i : Fin N) : i∈support (relation A) := by rw [relation_support r];simp
  have inj : Function.Injective probe := by
    refine (injective_iff_map_eq_zero probe).mpr ?_
    intro x hx
    have val := (grad_ker _ _).mp x.property
    have cl : ClosedOn (relation A) (support (relation A)) (fun i => x.val i=0) := by
      intro i j _ _ e hi
      obtain ⟨d,s,t⟩ := (r.identifies i j).mp (relation_edge.mp e)
      rw [←t]
      rw [←s] at hi
      exact (val d).symm.trans hi
    apply Subtype.ext
    funext i
    exact link _ cl i0 (point i0) hx i (point i)
  have hi : finrank ℝ K ≤ 1 := by simpa using LinearMap.finrank_le_finrank_of_injective inj
  exact le_antisymm hi (components_pos i0 _)

include r hp in
theorem euler_ineq (i0 : Fin N) (link : Linked (relation A) (support (relation A))) :
    N+Fintype.card ↥A.surface ≤ Fintype.card (Seg A)+2 := by
  let M := r.surfaceMap hp
  have one : components M=1 := r.connected_component hp i0 link
  have v : (grad M.src).rank+components M=N := by
    simpa [Matrix.rank,components,finrank_pi] using (grad M.src).mulVecLin.finrank_range_add_finrank_ker
  have f : (grad M.face).rank+components M=Fintype.card ↥A.surface := by
    rw [components_dual M]
    simpa [Matrix.rank,finrank_pi] using (grad M.face).mulVecLin.finrank_range_add_finrank_ker
  have e : (grad M.src).rank+finrank ℝ (LinearMap.ker (grad M.src)ᵀ.mulVecLin)=Fintype.card (Seg A) := by
    rw [← Matrix.rank_transpose (grad M.src)]
    simpa [Matrix.rank,finrank_pi] using (grad M.src)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  have le : (grad M.face).rank ≤ finrank ℝ (LinearMap.ker (grad M.src)ᵀ.mulVecLin) :=
    Submodule.finrank_mono (boundary_zero M)
  omega
end
end Tammes.Hull27.Atlas.Regular

/-! ### Colourings of the vertices, and equality in Euler's formula -/

namespace Tammes.Hull27.Atlas.Regular
variable {N : ℕ}
open Finset
open scoped Classical
noncomputable section
variable {A : Atlas N} (r : A.Regular) (hp : A.Pure)

/-- Around the three oriented sides, each monochromatic triangle contributes
three matches. Each other triangle contributes one. -/
def runs (r : A.Regular) (c : Ends A → Bool) (b : Bool) (e : Ends A) : ℕ :=
  if c e=b ∧ c (r.advance (r.advance e))=b then 1 else 0

def complete (r : A.Regular) (c : Ends A → Bool) (b : Bool) (e : Ends A) : ℕ :=
  if c e=b ∧ c (r.advance e)=b ∧ c (r.advance (r.advance e))=b then 1 else 0

theorem sum_runs_bound (c : Ends A → Bool) (b : Bool)
    (uniq : ∀ d e : Ends A,d.val.1=e.val.1 → r.runs c b d=1 → r.runs c b e=1 → d=e) :
    (∑ d,r.runs c b d) ≤ N := by
  let S := univ.filter fun d => r.runs c b d=1
  have inj : Set.InjOn (fun d : Ends A => d.val.1) S :=
    fun d hd e he eq => uniq d e eq (mem_filter.mp hd).2 (mem_filter.mp he).2
  have card := (card_image_of_injOn inj).symm.trans_le (card_le_univ _)
  rw [Fintype.card_fin] at card
  have eq : (∑ d,r.runs c b d)=S.card := by
    have z (d : Ends A) : r.runs c b d = if r.runs c b d=1 then 1 else 0 := by
      unfold runs;split <;> simp
    exact (sum_congr rfl fun d _ => z d).trans (by simp [←sum_filter,S])
  rw [eq]; exact card

include hp in
theorem complete_count (c : Ends A → Bool) (b : Bool) (e : Ends A) (all : r.complete c b e=1) :
    3 ≤ ∑ d,r.complete c b d := by
  let S := ({e,r.advance e,r.advance (r.advance e)}:Finset (Ends A))
  have marks : c e=b ∧ c (r.advance e)=b ∧ c (r.advance (r.advance e))=b := by
    simpa [complete] using all
  have val (d) (mem : d∈S) : r.complete c b d=1 := by
    simp only [S,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl <;> simp [complete,r.advance_three hp,marks.1,marks.2.1,marks.2.2]
  have sz : S.card=3 := by
    have ⟨x,y,z⟩ := r.triangle_vertices hp e
    have ne1 : e≠r.advance e := fun h => x (congrArg (fun d : Ends A => d.val.1) h)
    have ne2 : e≠r.advance (r.advance e) := by
      intro h
      have t := congrArg (fun d : Ends A => d.val.1) h
      change e.val.1=(r.advance (r.advance e)).val.1 at t
      rw [r.advance_twice hp] at t
      exact z t.symm
    have ne3 : r.advance e≠r.advance (r.advance e) := fun h => y (congrArg (fun d : Ends A => d.val.1) h)
    simp [S,ne1,ne2,ne3]
  calc
    3 = ∑ d∈S,r.complete c b d := by rw [sum_congr rfl val];simp [sz]
    _ ≤ _ := sum_le_sum_of_subset (subset_univ S)

include hp in
theorem upper_darts (c : Ends A → Bool)
    (uniq : ∀ b, ∀ d e : Ends A,d.val.1=e.val.1 → r.runs c b d=1 → r.runs c b e=1 → d=e)
    (covered : ∀ b, ∃ d,r.complete c b d=1) :
    Fintype.card (Ends A) + 12 ≤ 6*N := by
  let W := fun d => r.runs c true d + r.runs c false d
  have inequality (d : Ends A) : W d+W (r.advance d)+W (r.advance (r.advance d)) =
      1+2*r.complete c true d+2*r.complete c false d := by
    dsimp only [W,runs,complete]
    simp only [r.advance_three hp]
    cases h0 : c d <;> cases h1 : c (r.advance d) <;> cases h2 : c (r.advance (r.advance d)) <;> decide
  have bound (b : Bool) : 3≤∑ d,r.complete c b d := by
    obtain ⟨d,ok⟩ := covered b
    exact r.complete_count hp c b d ok
  have limit : (∑ d,W d) ≤ N+N := by
    dsimp only [W];rw [sum_add_distrib]
    exact add_le_add (r.sum_runs_bound c true (uniq true)) (r.sum_runs_bound c false (uniq false))
  have same (f : Ends A → ℕ) : (∑ d,f (r.advance d))=∑ d,f d := Equiv.sum_comp (r.step hp) f
  have sum := Finset.sum_congr (s₁:=univ) rfl (fun i _ => inequality i)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,smul_eq_mul,mul_one] at sum
  rw [same W,same (fun d => W (r.advance d)),same W] at sum
  have := bound true
  have := bound false
  omega

include r hp in
theorem sphere_of_darts (i0 : Fin N) (connected : Linked (relation A) (support (relation A))) (upper : Fintype.card (Ends A) + 12 ≤ 6*N) :
    A.Sphere ∧ (∑ i,(A.nbr i).card)+12=6*N := by
  have eq1 := r.face_count hp
  have eq2 := r.edge_count
  have eu := r.euler_ineq hp i0 connected
  refine ⟨⟨r,r.fills hp ?_⟩,?_⟩
  · rw [r.connected_component hp i0 connected];omega
  · rw [total_nbr];omega


end
end Tammes.Hull27.Atlas.Regular
