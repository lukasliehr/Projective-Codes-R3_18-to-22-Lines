import Tammes.WideFlip
import Tammes.MainHull

/-! # Additive prices of stars, the combinatorial part

`p x u ≥ 0` is the cost of the face on the left of the dart `x → u` (`Cost`). `st v` is the cost of the closed star of `v`, `Ds v x` the cost of the faces that touch one of the
adjacent vertices `v, x`, `Rs v` the cost of the faces that touch `v` or a neighbour of `v`; the last two are written as linear combinations of stars and faces, so no case
distinction for coinciding vertices of the second ring is needed. `sum_Ev`: the terms `Ev v` of the stars add up to `K` times the sum of `p` over all darts, for all multipliers
`g, l, u, w`. `Ev_ge`: a lower bound of `Ev v` from lower bounds of `st`, `Ds`, `Rs`. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas
variable {nv : ℕ} {T : Atlas nv}

/-- the sum over all darts -/
def ds (T : Atlas nv) (F : Fin nv → Fin nv → ℝ) : ℝ := ∑ x, ∑ u ∈ T.nbr x, F x u

theorem ds_congr {F G : Fin nv → Fin nv → ℝ} (h : ∀ x u, T.edge x u → F x u = G x u) : ds T F = ds T G :=
  sum_congr rfl fun x _ => sum_congr rfl fun u hu => h x u (mem_nbr.mp hu)
theorem ds_le {F G : Fin nv → Fin nv → ℝ} (h : ∀ x u, T.edge x u → F x u ≤ G x u) : ds T F ≤ ds T G :=
  sum_le_sum fun x _ => sum_le_sum fun u hu => h x u (mem_nbr.mp hu)
theorem ds_add (F G : Fin nv → Fin nv → ℝ) : ds T (fun x u => F x u + G x u) = ds T F + ds T G := by simp only [ds, sum_add_distrib]
theorem ds_sub (F G : Fin nv → Fin nv → ℝ) : ds T (fun x u => F x u - G x u) = ds T F - ds T G := by simp only [ds, sum_sub_distrib]
theorem ds_mul (c : ℝ) (F : Fin nv → Fin nv → ℝ) : ds T (fun x u => c * F x u) = c * ds T F := by simp only [ds, mul_sum]
theorem ds_left (a : Fin nv → ℝ) (F : Fin nv → Fin nv → ℝ) : ds T (fun x u => a x * F x u) = ∑ x, a x * ∑ u ∈ T.nbr x, F x u := by simp only [ds, mul_sum]

theorem ds_rev (r : T.Regular) (F : Fin nv → Fin nv → ℝ) : ds T (fun x u => F u x) = ds T F := by
  unfold ds
  simp only [Atlas.nbr, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  by_cases e : T.edge x u
  · rw [if_pos e, if_pos (r.rev e)]
  · rw [if_neg e, if_neg fun h => e (r.rev h)]
theorem ds_turn (r : T.Regular) (F : Fin nv → Fin nv → ℝ) : ds T (fun x u => F u (T.turn x u)) = ds T F := r.sum_dart_turn F
theorem ds_turn2 (r : T.Regular) (F : Fin nv → Fin nv → ℝ) : ds T (fun x u => F (T.turn x u) x) = ds T F := by
  rw [← ds_turn r F, ← ds_turn r fun x u => F u (T.turn x u)]
  exact ds_congr fun x u e => by rw [(r.corner e).b.next]
theorem ds_three (r : T.Regular) (F : Fin nv → Fin nv → ℝ) : ds T (fun x u => F x u + F u (T.turn x u) + F (T.turn x u) x) = 3 * ds T F := by
  rw [ds_add, ds_add (F := F), ds_turn r, ds_turn2 r]; ring
/-- the next neighbour -/
theorem ds_next (r : T.Regular) (F : Fin nv → Fin nv → ℝ) : ds T (fun v x => F v (T.turn v x)) = ds T F := by
  rw [← ds_rev r F]; exact ds_turn2 r fun a b => F b a
theorem nbr_next (r : T.Regular) (v : Fin nv) (F : Fin nv → ℝ) : ∑ x ∈ T.nbr v, F (T.turn v x) = ∑ x ∈ T.nbr v, F x := by
  have n {x} (h : T.edge v x) : T.edge v (T.turn v x) := r.rev (r.corner h).yx
  have p {x} (h : T.edge v x) : T.edge v (T.turn x v) := (r.corner (r.rev h)).uy
  refine sum_nbij' (fun x => T.turn v x) (fun y => T.turn y v) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro x h; exact mem_nbr.mpr (n (mem_nbr.mp h))
  · intro y h; exact mem_nbr.mpr (p (mem_nbr.mp h))
  · intro x h; exact (r.corner (mem_nbr.mp h)).c.next
  · intro y h; exact (r.corner (r.rev (mem_nbr.mp h))).b.next

/-! ### Costs of the faces -/
/-- a nonnegative cost of the faces -/
structure Cost (T : Atlas nv) (p : Fin nv → Fin nv → ℝ) : Prop where
  rot : ∀ x u, T.edge x u → p u (T.turn x u) = p x u
  pos : ∀ x u, T.edge x u → 0 ≤ p x u

variable (T) (p : Fin nv → Fin nv → ℝ)
/-- the closed star of `v` -/
def st (v : Fin nv) : ℝ := ∑ x ∈ T.nbr v, p v x
/-- the faces that touch `v` or `x` -/
def Ds (v x : Fin nv) : ℝ := st T p v + st T p x - p v x - p x v
/-- the faces that touch `v` or a neighbour of `v` -/
def Rs (v : Fin nv) : ℝ := ∑ x ∈ T.nbr v, (st T p x - p (T.turn v x) x) - st T p v

variable (K B : ℝ) (g : Fin nv → ℝ) (l : Fin nv → Fin nv → ℝ) (u w : Fin nv → Fin nv → Fin nv → ℝ)
/-- the multiplier of the face between the neighbours `x` and `turn v x` in the term of `v` -/
def Hc (v x : Fin nv) : ℝ := K + g v - ∑ y ∈ T.nbr v, (g y + 2 * l v y) + (g (T.turn x v) + g (T.turn v (T.turn v x))) / 2 + l v x + l v (T.turn v x) + u v x (T.turn v x)
/-- the term of the star of `v` -/
def Ev (v : Fin nv) : ℝ := g v * Rs T p v + ∑ x ∈ T.nbr v, (l v x * Ds T p v x + B * w v x (T.turn v x) + Hc T K g l u v x * p v x)
variable {T p} {K B g l u w}

theorem Cost.rot2 (c : Cost T p) (r : T.Regular) {x u : Fin nv} (e : T.edge x u) : p (T.turn x u) x = p x u := by
  rw [← c.rot x u e, ← c.rot _ _ (r.corner e).uy, (r.corner e).b.next]

/-- **The terms of all stars together.** -/
theorem sum_Ev (r : T.Regular) (c : Cost T p) (ls : ∀ v x, l v x = l x v) (us : ∀ x y z, T.Tri x y z → u x y z + u y z x + u z x y = 0)
    (ws : ∀ x y z, T.Tri x y z → w x y z + w y z x + w z x y = 0) : ∑ v, Ev T p K B g l u w v = K * ds T p := by
  have next {F G : Fin nv → Fin nv → ℝ} (h : ∀ v x, T.edge v x → G v x = F v (T.turn v x)) : ds T G = ds T F := (ds_congr h).trans (ds_next r F)
  -- the terms with `g`
  have h1 : ∑ v, g v * ∑ x ∈ T.nbr v, st T p x = ds T fun v x => (∑ y ∈ T.nbr v, g y) * p v x := by
    rw [← ds_left g fun _ x => st T p x, ← ds_rev r, ds_left (fun v => ∑ y ∈ T.nbr v, g y) p]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_mul]; rfl
  have h2a : ds T (fun v x => g (T.turn x v) * p v x) = ds T fun v x => g v * p (T.turn v x) x := by
    rw [← ds_rev r, ← ds_turn r]
    exact ds_congr fun v x e => by rw [(r.corner e).b.next]
  have h2b : ds T (fun v x => g (T.turn v (T.turn v x)) * p v x) = ds T fun v x => g v * p (T.turn v x) x := by
    rw [← h2a, ← ds_rev r fun v x => g (T.turn x v) * p v x]
    exact next fun v x e => by rw [c.rot2 r e]
  have h2 : ∑ v, g v * ∑ x ∈ T.nbr v, p (T.turn v x) x = ds T fun v x => g v * p (T.turn v x) x := (ds_left g fun v x => p (T.turn v x) x).symm
  have h3 : ∑ v, g v * st T p v = ds T fun v x => g v * p v x := (ds_left g p).symm
  -- the terms with `l`
  have h4 : ds T (fun v x => l v x * st T p v) = ds T fun v x => (∑ y ∈ T.nbr v, l v y) * p v x := by
    rw [ds_left (fun v => ∑ y ∈ T.nbr v, l v y) p]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_mul]; rfl
  have h4' : ds T (fun v x => l v x * st T p x) = ds T fun v x => l v x * st T p v := by
    rw [← ds_rev r]; exact ds_congr fun v x _ => by rw [ls]
  have h5 : ds T (fun v x => l v x * p x v) = ds T fun v x => l v x * p v x := by
    rw [← ds_rev r]; exact ds_congr fun v x _ => by rw [ls]
  have h5' : ds T (fun v x => l v (T.turn v x) * p v x) = ds T fun v x => l v x * p v x := by
    rw [← h5]; exact next fun v x e => by rw [c.rot2 r e]
  -- the terms with `u` and `w`
  have h6 : ds T (fun v x => u v x (T.turn v x) * p v x) = 0 := by
    have a := ds_three r fun v x => u v x (T.turn v x) * p v x
    have b : ds T (fun x y => u x y (T.turn x y) * p x y + u y (T.turn x y) (T.turn y (T.turn x y)) * p y (T.turn x y)
        + u (T.turn x y) x (T.turn (T.turn x y) x) * p (T.turn x y) x) = ds T fun _ _ => 0 := ds_congr fun x y e => by
      rw [(r.corner e).b.next, (r.corner e).c.next, c.rot _ _ e, c.rot2 r e, ← add_mul, ← add_mul, us _ _ _ (r.corner e), zero_mul]
    rw [b] at a; simp [ds] at a ⊢; exact a
  have h7 : ds T (fun v x => w v x (T.turn v x)) = 0 := by
    have a := ds_three r fun v x => w v x (T.turn v x)
    have b : ds T (fun x y => w x y (T.turn x y) + w y (T.turn x y) (T.turn y (T.turn x y)) + w (T.turn x y) x (T.turn (T.turn x y) x)) = ds T fun _ _ => 0 :=
      ds_congr fun x y e => by rw [(r.corner e).b.next, (r.corner e).c.next, ws _ _ _ (r.corner e)]
    rw [b] at a; simp [ds] at a ⊢; exact a
  have e1 : ∑ v, Ev T p K B g l u w v = ∑ v, g v * ∑ x ∈ T.nbr v, st T p x - ∑ v, g v * ∑ x ∈ T.nbr v, p (T.turn v x) x - ∑ v, g v * st T p v
      + ds T fun v x => l v x * Ds T p v x + B * w v x (T.turn v x) + Hc T K g l u v x * p v x := by
    unfold ds
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    unfold Ev Rs; rw [sum_sub_distrib]; ring
  have e2 : ds T (fun v x => l v x * Ds T p v x + B * w v x (T.turn v x) + Hc T K g l u v x * p v x)
      = ds T (fun v x => l v x * st T p v) + ds T (fun v x => l v x * st T p x) - ds T (fun v x => l v x * p v x) - ds T (fun v x => l v x * p x v)
        + B * ds T (fun v x => w v x (T.turn v x)) + K * ds T p + ds T (fun v x => g v * p v x) - ds T (fun v x => (∑ y ∈ T.nbr v, g y) * p v x)
        - 2 * ds T (fun v x => (∑ y ∈ T.nbr v, l v y) * p v x) + ds T (fun v x => g (T.turn x v) * p v x) / 2 + ds T (fun v x => g (T.turn v (T.turn v x)) * p v x) / 2
        + ds T (fun v x => l v x * p v x) + ds T (fun v x => l v (T.turn v x) * p v x) + ds T (fun v x => u v x (T.turn v x) * p v x) := by
    simp only [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, ← ds_mul, ← ds_add, ← ds_sub]
    refine ds_congr fun v x _ => ?_
    unfold Ds Hc
    rw [sum_add_distrib, ← mul_sum]; ring
  rw [e1, e2, h1, h2, h3, h4', h4, h5, h5', h2a, h2b, h6, h7]; ring

/-- **A lower bound of the term of one star.** -/
theorem Ev_ge (c : Cost T p) {v : Fin nv} {R L S hm : ℝ} {D : Fin nv → ℝ} (g0 : 0 ≤ g v) (l0 : ∀ x ∈ T.nbr v, 0 ≤ l v x) (hR : R ≤ Rs T p v) (hD : ∀ x ∈ T.nbr v, D x ≤ Ds T p v x)
    (hH : ∀ x ∈ T.nbr v, hm ≤ Hc T K g l u v x) (hS : if 0 ≤ hm then S ≤ hm * L else S ≤ hm * B) (hL : L ≤ st T p v) (hB : st T p v ≤ B) :
    g v * R + ∑ x ∈ T.nbr v, (l v x * D x + B * w v x (T.turn v x)) + S ≤ Ev T p K B g l u w v := by
  have a : hm * st T p v ≤ ∑ x ∈ T.nbr v, Hc T K g l u v x * p v x := by
    unfold st; rw [mul_sum]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hH x hx) (c.pos v x (mem_nbr.mp hx))
  have b : S ≤ hm * st T p v := by
    split_ifs at hS with h
    · exact hS.trans (mul_le_mul_of_nonneg_left hL h)
    · exact hS.trans (mul_le_mul_of_nonpos_left hB (not_le.mp h).le)
  have d : ∑ x ∈ T.nbr v, (l v x * D x + B * w v x (T.turn v x)) ≤ ∑ x ∈ T.nbr v, (l v x * Ds T p v x + B * w v x (T.turn v x)) :=
    sum_le_sum fun x hx => add_le_add_left (mul_le_mul_of_nonneg_left (hD x hx) (l0 x hx)) _
  have e := mul_le_mul_of_nonneg_left hR g0
  unfold Ev; rw [sum_add_distrib (g := fun x => Hc T K g l u v x * p v x)]; linarith

/-! ### No face counts twice -/
/-- a set of darts that contains at most one dart of every face -/
theorem once (r : T.Regular) (c : Cost T p) {A : Fin nv → Fin nv → Prop} [∀ x u, Decidable (A x u)] (h : ∀ x u, T.edge x u → A x u → ¬ A u (T.turn x u)) :
    3 * ds T (fun x u => if A x u then p x u else 0) ≤ ds T p := by
  rw [← ds_three r]
  refine ds_le fun x u e => ?_
  have t := r.corner e
  have h1 := h _ _ t.xu
  have h2 := h _ _ t.uy
  have h3 := h _ _ t.yx
  rw [t.b.next] at h2; rw [t.c.next] at h3
  rw [c.rot _ _ e, c.rot2 r e]
  have := c.pos x u e
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem ds_at (v : Fin nv) : ds T (fun x u => if x = v then p x u else 0) = st T p v := by
  unfold ds st
  rw [sum_eq_single_of_mem v (mem_univ v) fun x _ h => sum_eq_zero fun u _ => by simp only [if_neg h]]
  exact sum_congr rfl fun u _ => by simp only [if_true]

theorem st_nonneg (c : Cost T p) (v : Fin nv) : 0 ≤ st T p v := sum_nonneg fun x hx => c.pos v x (mem_nbr.mp hx)

theorem st_le (r : T.Regular) (c : Cost T p) (v : Fin nv) : 3 * st T p v ≤ ds T p := by
  refine le_trans (le_of_eq ?_) (once r c (A := fun x _ => x = v) fun x u e a b => r.ne e (a.trans b.symm))
  congr 1
  exact (ds_at v).symm

/-- the faces that touch `v` or a neighbour, one dart of each -/
theorem Rs_eq (r : T.Regular) (c : Cost T p) (v : Fin nv) :
    Rs T p v = st T p v + ∑ x ∈ T.nbr v, ∑ b ∈ T.nbr x, if b ≠ v ∧ b ≠ T.turn v x ∧ b ≠ T.turn x v then p x b else 0 := by
  have key : ∀ x ∈ T.nbr v, st T p x = (∑ b ∈ T.nbr x, if b ≠ v ∧ b ≠ T.turn v x ∧ b ≠ T.turn x v then p x b else 0) + (p x v + p x (T.turn v x) + p x (T.turn x v)) := by
    intro x hx
    have e := mem_nbr.mp hx
    have n1 : v ≠ T.turn v x := (r.ne (r.corner e).yx).symm
    have n2 : v ≠ T.turn x v := r.ne (r.corner (r.rev e)).uy
    have n3 : T.turn v x ≠ T.turn x v := r.sides e
    have sub : ({v, T.turn v x, T.turn x v} : Finset (Fin nv)) ⊆ T.nbr x := by
      intro b hb
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact mem_nbr.mpr (r.rev e)
      · exact mem_nbr.mpr (r.corner e).uy
      · exact mem_nbr.mpr (r.rev (r.corner (r.rev e)).yx)
    have three : ∑ b ∈ ({v, T.turn v x, T.turn x v} : Finset (Fin nv)), p x b = p x v + p x (T.turn v x) + p x (T.turn x v) := by
      rw [sum_insert (by simp [n1, n2]), sum_insert (by simp [n3]), sum_singleton]; ring
    unfold st
    rw [← three, ← sum_sdiff sub]
    congr 1
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext b; simp only [mem_sdiff, mem_filter, mem_insert, mem_singleton, not_or]
  have a1 : ∑ x ∈ T.nbr v, p x v = st T p v := by
    rw [← nbr_next r v fun x => p x v]
    exact sum_congr rfl fun x hx => c.rot2 r (mem_nbr.mp hx)
  have a2 : ∑ x ∈ T.nbr v, p x (T.turn v x) = st T p v := sum_congr rfl fun x hx => c.rot _ _ (mem_nbr.mp hx)
  have a3 : ∑ x ∈ T.nbr v, p x (T.turn x v) = ∑ x ∈ T.nbr v, p (T.turn v x) x := by
    rw [← nbr_next r v fun x => p x (T.turn x v)]
    exact sum_congr rfl fun x hx => by rw [(r.corner (mem_nbr.mp hx)).c.next]
  unfold Rs
  rw [sum_sub_distrib, sum_congr rfl key, sum_add_distrib, sum_add_distrib, sum_add_distrib, a1, a2, a3]; ring

theorem Rs_le (r : T.Regular) (c : Cost T p) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (v : Fin nv) : 3 * Rs T p v ≤ ds T p := by
  refine le_trans (le_of_eq ?_) (once r c (A := fun x b => x = v ∨ (T.edge v x ∧ b ≠ v ∧ b ≠ T.turn v x ∧ b ≠ T.turn x v)) ?_)
  · rw [Rs_eq r c]
    congr 1
    have h0 : ds T (fun x b => if x = v ∨ (T.edge v x ∧ b ≠ v ∧ b ≠ T.turn v x ∧ b ≠ T.turn x v) then p x b else 0)
        = ds T (fun x b => if x = v then p x b else 0) + ds T fun x b => if T.edge v x ∧ b ≠ v ∧ b ≠ T.turn v x ∧ b ≠ T.turn x v then p x b else 0 := by
      rw [← ds_add]
      refine ds_congr fun x b _ => ?_
      by_cases h : x = v
      · subst h
        have : ¬ T.edge x x := fun e => r.ne e rfl
        simp [this]
      · simp [h]
    rw [h0]
    congr 1
    · exact (ds_at v).symm
    · unfold ds
      have : T.nbr v = univ.filter fun x => T.edge v x := by ext x; simp [mem_nbr]
      rw [this, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : T.edge v x
      · simp only [h, true_and, if_true]
      · simp only [h, false_and, if_false, sum_const_zero]
  · rintro x b e (rfl | ⟨a1, a2, a3, a4⟩) (b1 | ⟨b1, b2, b3, b4⟩)
    · exact r.ne e b1.symm
    · exact b3 rfl
    · exact a2 b1
    · rcases cl v x b a1 e (r.rev b1) with t | t
      · exact a3 t.a.next.symm
      · exact a4 t.b.next.symm

/-! ### The sum of all stars -/
theorem sum_st : ∑ v, st T p v = ds T p := rfl
/-- the test with the reserve: the second ring -/
theorem ring_test (r : T.Regular) (c : Cost T p) {L : Fin nv → ℝ} (hL : ∀ v, L v ≤ st T p v) {v : Fin nv} {R : ℝ} (hR : R ≤ Rs T p v) :
    R + L v - ∑ x ∈ T.nbr v, L x + ∑ x, L x ≤ ds T p := by
  have a : Rs T p v + st T p v ≤ ∑ x ∈ T.nbr v, st T p x := by
    unfold Rs; rw [sum_sub_distrib]
    have : 0 ≤ ∑ x ∈ T.nbr v, p (T.turn v x) x := sum_nonneg fun x hx => c.pos _ _ (r.rev (r.corner (mem_nbr.mp hx)).uy)
    linarith
  have b : ∑ x ∈ T.nbr v, (st T p x - L x) ≤ ∑ x, (st T p x - L x) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sub_nonneg.mpr (hL x)
  rw [sum_sub_distrib, sum_sub_distrib, sum_st] at b
  linarith [hL v]
/-- the test with the reserve: two adjacent stars -/
theorem pair_test (r : T.Regular) (c : Cost T p) {L : Fin nv → ℝ} (hL : ∀ v, L v ≤ st T p v) {v x : Fin nv} (e : T.edge v x) {D : ℝ} (hD : D ≤ Ds T p v x) :
    D - L v - L x + ∑ y, L y ≤ ds T p := by
  have b : ∑ y ∈ ({v, x} : Finset (Fin nv)), (st T p y - L y) ≤ ∑ y, (st T p y - L y) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => sub_nonneg.mpr (hL y)
  rw [sum_pair (r.ne e), sum_sub_distrib, sum_st] at b
  have := c.pos v x e
  have := c.pos x v (r.rev e)
  unfold Ds at hD; linarith

end Tammes.Star
