import Tammes.GeoInterface

/-! # Mirror image, triangulations as data, the basic inequality

`Metric.basic`: the basic inequality as a sum over darts, for arbitrary weights `w` of the vertices, `n ≥ 0` of the edges and
antisymmetric transfers `b`. `Shows T σ L`: the triangulation `T` is the list `L` of triples, up to the numbering `σ`. -/

namespace Tammes
open Finset
open scoped RealInnerProductSpace
noncomputable section
open Hull27

variable {N : ℕ}

/-- The mirror image -/
def Hull27.Atlas.flip (T : Atlas N) : Atlas N := ⟨fun x u => T.edge u x, fun x u => T.turn u x⟩

namespace Hull27.Atlas
variable {T : Atlas N} {x u y : Fin N}
@[simp] theorem flip_flip (T : Atlas N) : T.flip.flip = T := rfl
theorem Tri.xu (t : T.Tri x u y) : T.edge x u := t.a.edge
theorem Tri.uy (t : T.Tri x u y) : T.edge u y := t.b.edge
theorem Tri.yx (t : T.Tri x u y) : T.edge y x := t.c.edge
theorem Tri.flip (t : T.Tri x u y) : T.flip.Tri u x y := ⟨⟨t.xu, t.a.next⟩, ⟨t.yx, t.c.next⟩, ⟨t.uy, t.b.next⟩⟩
theorem Tri.unflip (t : T.flip.Tri x u y) : T.Tri u x y := t.flip

theorem Regular.flip (h : T.Regular) : T.flip.Regular where
  rev e := h.rev e
  ne e := (h.ne e).symm
  degree i := by
    have : T.flip.nbr i = T.nbr i := by ext u; simp only [mem_nbr]; exact ⟨h.rev, h.rev⟩
    rw [this]; exact h.degree i
  cycle u P cl x e px y f := by
    -- a set closed under the inverse rotation is closed under the rotation
    have e' : T.edge x u := h.rev e
    have f' : T.edge y u := h.rev f
    let S := {i // T.edge i u}
    let r : S → S := fun i => ⟨T.turn i u, h.rev (h.post i.2)⟩
    have rinj : Function.Injective r := fun i j e => Subtype.ext (h.inj i.2 j.2 (congrArg Subtype.val e))
    have cl' : ∀ i : S, P (r i) → P i := by
      intro i hp
      have t := (h.corner i.2)
      have : P (T.turn u (T.turn i u)) := cl _ t.b.edge hp
      rwa [t.b.next] at this
    have key : ∀ i : S, P i → P (r i) := by
      intro i hp
      obtain ⟨n, hn, hr⟩ : ∃ n, 0 < n ∧ r^[n] i = i := by
        have := Function.Injective.mem_periodicPts rinj i
        obtain ⟨n, hn, hr⟩ := this
        exact ⟨n, hn, hr⟩
      have back : ∀ k, ∀ j : S, P (r^[k] j) → P j := by
        intro k
        induction k with
        | zero => exact fun j h => h
        | succ k ih => intro j h; exact cl' j (ih (r j) (by rwa [Function.iterate_succ_apply] at h))
      refine back (n - 1) (r i) ?_
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, hr]; exact hp
    exact h.cycle u P (fun i hi pi => key ⟨i, hi⟩ pi) x e' px y f'
  pure x u e := ⟨T.turn u x, (h.corner e).flip⟩
end Hull27.Atlas

abbrev Triple (N : ℕ) := Fin N × Fin N × Fin N

/-- One triangulation as data: a list of triples of labels; `σ` numbers the points. Every triple is a triangle, every dart occurs exactly once. -/
structure Shows (T : Atlas N) (σ : Equiv.Perm (Fin N)) (L : List (Triple N)) : Prop where
  tri : ∀ f ∈ L, T.Tri (σ f.1) (σ f.2.1) (σ f.2.2)
  all : ∀ x u, T.edge x u → ((L.flatMap fun f => [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]).count (σ.symm x, σ.symm u)) = 1

theorem det3_rev (a b c : V) : det3 c b a = - det3 a b c := by unfold det3; ring
theorem det3_rot (a b c : V) : det3 b c a = det3 a b c := by unfold det3; ring

theorem angle_symm (u v w : ℝ) : angle u v w = angle u w v := by unfold angle; rw [mul_comm v w, mul_comm (1 - v ^ 2)]

namespace Metric
variable {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

theorem R_tri (M : Metric T c0 Y R g) {x u y : Fin N} (t : T.Tri x u y) : R u y = R x u := by rw [← t.a.next]; exact M.R_turn x u t.xu
theorem g_tri (M : Metric T c0 Y R g) {x u y : Fin N} (t : T.Tri x u y) : g x u + g u y + g y x = Real.pi := by
  have := M.g_sum x u t.xu; rwa [t.a.next] at this

theorem flip (r : T.Regular) (M : Metric T c0 Y R g) : Metric T.flip c0 Y (fun x u => R u x) (fun x u => g u x) where
  R_turn x u e := (M.R_tri (r.corner e).rot.rot).symm
  R_pos x u e := M.R_pos u x e
  R_lt x u e := M.R_lt u x e
  R_cos x u e := M.R_cos u x e
  g_pos x u e := M.g_pos u x e
  g_lt x u e := M.g_lt u x e
  g_sum x u e := by have := M.g_tri (r.corner e); show g u x + g (T.turn u x) u + g x (T.turn u x) = _; linarith
  prod x u e := by rw [real_inner_comm]; exact M.prod u x e
  conv x u e := M.conv u x e
  sum x := by
    rw [← M.sum x]
    have : T.flip.nbr x = T.nbr x := by ext u; simp only [Hull27.Atlas.mem_nbr]; exact ⟨r.rev, r.rev⟩
    rw [this]; exact sum_congr rfl fun u _ => add_comm _ _
  ori := by
    obtain ⟨e, he, h⟩ := M.ori
    refine ⟨-e, by rcases he with rfl | rfl <;> simp, fun x u t => ?_⟩
    have := h u x t
    show 0 < -e * det3 (Y x) (Y u) (Y (T.turn u x))
    have e1 : det3 (Y x) (Y u) (Y (T.turn u x)) = - det3 (Y u) (Y x) (Y (T.turn u x)) := by unfold det3; ring
    rw [e1]; linarith
  corner x u e := by
    have t := r.corner e
    show angle ⟪Y x, Y (T.turn u x)⟫ ⟪Y u, Y x⟫ ⟪Y u, Y (T.turn u x)⟫ = om (R u x) (g u x) + om (R (T.turn u x) u) (g (T.turn u x) u)
    have h := M.corner _ _ t.c.edge
    rw [t.c.next, t.a.next] at h
    rw [angle_symm, real_inner_comm, add_comm]; exact h
  plane x u e := by
    obtain ⟨n, h1, h2, h3, h4, h5⟩ := M.plane u x e
    exact ⟨n, h1, h3, h2, h4, h5⟩

/-- **The basic inequality**, as a sum over darts. -/
theorem basic (r : T.Regular) (M : Metric T c0 Y R g) (w : Fin N → ℝ) (n b : Fin N → Fin N → ℝ) (n0 : ∀ x u, T.edge x u → 0 ≤ n x u)
    (ns : ∀ x u, T.edge x u → n u x = n x u) (bs : ∀ x u, T.edge x u → b u x = - b x u) :
    2 * Real.pi * ∑ x, w x ≤ ∑ x, ∑ u ∈ T.nbr x, ((w x + w u + 2 * n x u) * om (R x u) (g x u) + b x u) := by
  classical
  have swap (F : Fin N → Fin N → ℝ) : ∑ x, ∑ u ∈ T.nbr x, F x u = ∑ x, ∑ u ∈ T.nbr x, F u x := by
    simp only [Atlas.nbr, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
    by_cases e : T.edge x u
    · rw [if_pos e, if_pos (r.rev e)]
    · rw [if_neg e, if_neg fun h => e (r.rev h)]
  let o := fun x u => om (R x u) (g x u)
  have h1 : 2 * Real.pi * ∑ x, w x = ∑ x, ∑ u ∈ T.nbr x, (w x + w u) * o x u := by
    have a : ∑ x, ∑ u ∈ T.nbr x, w u * o x u = ∑ x, ∑ u ∈ T.nbr x, w x * o u x := swap fun x u => w u * o x u
    simp only [add_mul, sum_add_distrib]
    rw [a, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, ← M.sum x, sum_mul]
    exact sum_congr rfl fun u _ => by simp only [o]; ring
  have h2 : ∑ x, ∑ u ∈ T.nbr x, b x u = 0 := by
    have a := swap b
    have b1 : ∑ x, ∑ u ∈ T.nbr x, b u x = - ∑ x, ∑ u ∈ T.nbr x, b x u := by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun x _ => ?_
      rw [← sum_neg_distrib]; exact sum_congr rfl fun u hu => bs x u (Hull27.Atlas.mem_nbr.mp hu)
    linarith
  have h3 : 0 ≤ ∑ x, ∑ u ∈ T.nbr x, 2 * n x u * o x u := by
    have a := swap fun x u => 2 * n x u * o x u
    have b1 : 0 ≤ ∑ x, ∑ u ∈ T.nbr x, (2 * n x u * o x u + 2 * n u x * o u x) := by
      refine sum_nonneg fun x _ => sum_nonneg fun u hu => ?_
      have e := Hull27.Atlas.mem_nbr.mp hu
      rw [ns x u e]
      have := mul_nonneg (n0 x u e) (M.conv x u e)
      simp only [o]; nlinarith
    simp only [sum_add_distrib] at b1
    linarith
  have h4 : ∑ x, ∑ u ∈ T.nbr x, ((w x + w u + 2 * n x u) * om (R x u) (g x u) + b x u)
      = ∑ x, ∑ u ∈ T.nbr x, (w x + w u) * o x u + ∑ x, ∑ u ∈ T.nbr x, 2 * n x u * o x u + ∑ x, ∑ u ∈ T.nbr x, b x u := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by simp only [o]; ring
  rw [h4, h2, ← h1]; linarith

end Metric

/-- A sum over darts is a sum over the triples of the list. -/
theorem Shows.sum {T : Atlas N} {σ : Equiv.Perm (Fin N)} {L : List (Triple N)} (S : Shows T σ L) (F : Fin N → Fin N → ℝ) :
    ∑ x, ∑ u ∈ T.nbr x, F x u = (L.map fun f => F (σ f.1) (σ f.2.1) + F (σ f.2.1) (σ f.2.2) + F (σ f.2.2) (σ f.1)).sum := by
  classical
  let D := L.flatMap fun f => [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]
  have hD : ∀ p ∈ D, T.edge (σ p.1) (σ p.2) := by
    intro p hp
    obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp hp
    have t := S.tri f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact t.xu
    · exact t.uy
    · exact t.yx
  have nd : D.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro p
    by_cases hp : p ∈ D
    · have := S.all _ _ (hD p hp)
      simp only [Equiv.symm_apply_apply] at this
      exact this.le
    · rw [List.count_eq_zero.mpr hp]; exact zero_le_one
  have e1 : (L.map fun f => F (σ f.1) (σ f.2.1) + F (σ f.2.1) (σ f.2.2) + F (σ f.2.2) (σ f.1)).sum = (D.map fun p => F (σ p.1) (σ p.2)).sum := by
    simp only [D]
    clear nd hD D S
    induction L with
    | nil => simp
    | cons f L ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_nil, List.sum_nil]; ring
  rw [e1, ← List.sum_toFinset _ nd]
  simp only [Atlas.nbr, sum_filter]
  rw [← sum_product', ← sum_filter]
  symm
  refine sum_nbij (fun p => (σ p.1, σ p.2)) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun q hq => ?_) fun _ _ => rfl
  · simp only [mem_filter, mem_product, mem_univ, true_and]; exact hD p (List.mem_toFinset.mp hp)
  · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h; exact Prod.ext h.1 h.2
  · simp only [coe_filter, mem_product, mem_univ, true_and, Set.mem_ofPred_eq] at hq
    have h := S.all _ _ hq
    refine ⟨(σ.symm q.1, σ.symm q.2), ?_, by simp⟩
    simp only [List.coe_toFinset, Set.mem_ofPred_eq]
    exact List.count_pos_iff.mp (by rw [h]; exact one_pos)

/-! ## Tiles and prices -/

/-- the inner product of the ends of a side with half central angle `g` in a tile of circumradius `R` -/
def prd (R g : ℝ) : ℝ := 1 - 2 * (Real.sin R * Real.sin g) ^ 2

/-- The admissible tiles: circumradius below `arccos c0`, half central angles with sum `π`, inner products of the sides at most `c`. -/
structure Tile (c0 c R g0 g1 g2 : ℝ) : Prop where
  R_pos : 0 < R
  R_lt : R < Real.pi / 2
  R_cos : c0 < Real.cos R
  p0 : 0 < g0
  p1 : 0 < g1
  p2 : 0 < g2
  sum : g0 + g1 + g2 = Real.pi
  s0 : prd R g0 ≤ c
  s1 : prd R g1 ≤ c
  s2 : prd R g2 ≤ c

theorem Tile.rot {c0 c R g0 g1 g2 : ℝ} (t : Tile c0 c R g0 g1 g2) : Tile c0 c R g1 g2 g0 :=
  ⟨t.R_pos, t.R_lt, t.R_cos, t.p1, t.p2, t.p0, by linarith [t.sum], t.s1, t.s2, t.s0⟩
theorem Tile.swap {c0 c R g0 g1 g2 : ℝ} (t : Tile c0 c R g0 g1 g2) : Tile c0 c R g2 g1 g0 :=
  ⟨t.R_pos, t.R_lt, t.R_cos, t.p2, t.p1, t.p0, by linarith [t.sum], t.s2, t.s1, t.s0⟩

namespace Metric
variable {T : Atlas N} {c0 c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

theorem prd_eq (M : Metric T c0 Y R g) {x u : Fin N} (e : T.edge x u) : ⟪Y x, Y u⟫ = prd (R x u) (g x u) := M.prod x u e

theorem prd_rev (r : T.Regular) (M : Metric T c0 Y R g) {x u : Fin N} (e : T.edge x u) : prd (R u x) (g u x) = prd (R x u) (g x u) := by
  rw [← M.prd_eq e, ← M.prd_eq (r.rev e), real_inner_comm]

theorem tile (r : T.Regular) (M : Metric T c0 Y R g) (s : Sep c Y) {x u y : Fin N} (t : T.Tri x u y) :
    Tile c0 c (R x u) (g x u) (g u y) (g y x) where
  R_pos := M.R_pos _ _ t.xu
  R_lt := M.R_lt _ _ t.xu
  R_cos := M.R_cos _ _ t.xu
  p0 := M.g_pos _ _ t.xu
  p1 := M.g_pos _ _ t.uy
  p2 := M.g_pos _ _ t.yx
  sum := M.g_tri t
  s0 := by rw [← M.prd_eq t.xu]; exact s.2 _ _ (r.ne t.xu)
  s1 := by rw [← M.R_tri t, ← M.prd_eq t.uy]; exact s.2 _ _ (r.ne t.uy)
  s2 := by rw [← M.R_tri t, ← M.R_tri t.rot, ← M.prd_eq t.yx]; exact s.2 _ _ (r.ne t.yx)
end Metric

theorem Hull27.Atlas.Regular.sum_dart_turn {T : Atlas N} (r : T.Regular) (F : Fin N → Fin N → ℝ) :
    ∑ x, ∑ u ∈ T.nbr x, F u (T.turn x u) = ∑ x, ∑ u ∈ T.nbr x, F x u := by
  classical
  simp only [Atlas.nbr, sum_filter]
  rw [← sum_product', ← sum_product', ← sum_filter, ← sum_filter]
  refine sum_nbij' (fun p => (p.2, T.turn p.1 p.2)) (fun p => (T.turn p.1 p.2, p.1)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp; simp only [mem_filter, mem_product, mem_univ, true_and] at hp ⊢; exact (r.corner hp).uy
  · intro p hp; simp only [mem_filter, mem_product, mem_univ, true_and] at hp ⊢; exact (r.corner hp).yx
  · intro p hp; simp only [mem_filter, mem_product, mem_univ, true_and] at hp; exact Prod.ext (r.corner hp).b.next rfl
  · intro p hp; simp only [mem_filter, mem_product, mem_univ, true_and] at hp; exact Prod.ext rfl (r.corner hp).c.next

/-- Two functions of darts that are comparable on every tile are comparable in the sum. -/
theorem Hull27.Atlas.Regular.sum_tiles {T : Atlas N} (r : T.Regular) (F C : Fin N → Fin N → ℝ)
    (h : ∀ x u y, T.Tri x u y → F x u + F u y + F y x ≤ C x u + C u y + C y x) :
    ∑ x, ∑ u ∈ T.nbr x, F x u ≤ ∑ x, ∑ u ∈ T.nbr x, C x u := by
  have three (F : Fin N → Fin N → ℝ) : ∑ x, ∑ u ∈ T.nbr x, (F x u + F u (T.turn x u) + F (T.turn x u) x) = 3 * ∑ x, ∑ u ∈ T.nbr x, F x u := by
    have a := r.sum_dart_turn F
    have b := r.sum_dart_turn fun x u => F u (T.turn x u)
    have e : ∑ x, ∑ u ∈ T.nbr x, F (T.turn x u) (T.turn u (T.turn x u)) = ∑ x, ∑ u ∈ T.nbr x, F (T.turn x u) x :=
      sum_congr rfl fun x _ => sum_congr rfl fun u hu => by rw [(r.corner (Hull27.Atlas.mem_nbr.mp hu)).b.next]
    rw [e] at b
    simp only [sum_add_distrib]; linarith
  have a : ∑ x, ∑ u ∈ T.nbr x, (F x u + F u (T.turn x u) + F (T.turn x u) x) ≤ ∑ x, ∑ u ∈ T.nbr x, (C x u + C u (T.turn x u) + C (T.turn x u) x) :=
    sum_le_sum fun x _ => sum_le_sum fun u hu => h _ _ _ (r.corner (Hull27.Atlas.mem_nbr.mp hu))
  rw [three, three] at a; linarith

/-- the function of a dart in the basic inequality: `W` is the sum of the weights of the ends, `n ≥ 0` the weight of the convexity, `b` the transfer -/
def phi (W n b R g : ℝ) : ℝ := (W + 2 * n) * om R g + b

/-- **The price theorem.** If on every tile the function of the basic inequality is at most the sum of the prices of the three corners, then the sum over the
vertices of `2 π w - (prices of the corners)` is at most `0`. `C x u` is the price of the corner at `x` in the tile on the left of `x u`. -/
theorem Metric.prices {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} (r : T.Regular) (M : Metric T c0 Y R g)
    (w : Fin N → ℝ) (n b C : Fin N → Fin N → ℝ) (n0 : ∀ x u, T.edge x u → 0 ≤ n x u) (ns : ∀ x u, T.edge x u → n u x = n x u)
    (bs : ∀ x u, T.edge x u → b u x = - b x u)
    (h : ∀ x u y, T.Tri x u y → phi (w x + w u) (n x u) (b x u) (R x u) (g x u) + phi (w u + w y) (n u y) (b u y) (R x u) (g u y)
      + phi (w y + w x) (n y x) (b y x) (R x u) (g y x) ≤ C x u + C u y + C y x) :
    ∑ x, (2 * Real.pi * w x - ∑ u ∈ T.nbr x, C x u) ≤ 0 := by
  have a := M.basic r w n b n0 ns bs
  have b := r.sum_tiles (fun x u => (w x + w u + 2 * n x u) * om (R x u) (g x u) + b x u) C fun x u y t => by
    have := h x u y t
    have e1 : R u y = R x u := M.R_tri t
    have e2 : R y x = R x u := (M.R_tri t.rot).trans e1
    simp only [phi] at this
    simp only [e1, e2]; exact this
  rw [sum_sub_distrib, ← mul_sum]; linarith

/-! ## The integer format of the tables

`x = (c0 - p) / (1 - c0) ≥ 0` for an edge with inner product `p ≤ c0`. One side of a tile has four integers `W, n, q, b` and contributes `(W + n x + q x²) om + b x`. -/

/-- the normalised coordinate of a side -/
def xs (c0 R g : ℝ) : ℝ := (c0 - prd R g) / (1 - c0)

def side (c0 : ℝ) (W n q b : ℤ) (R g : ℝ) : ℝ := (W + n * xs c0 R g + q * xs c0 R g ^ 2) * om R g + b * xs c0 R g

/-- The sum of the three sides is at most `M / 2 ^ 16` on all admissible tiles; `f = (W, n, q, b)`. -/
def TileBound (c0 : ℝ) (f0 f1 f2 : ℤ × ℤ × ℤ × ℤ) (M : ℤ) : Prop := ∀ R g0 g1 g2 : ℝ, Tile c0 c0 R g0 g1 g2 →
  side c0 f0.1 f0.2.1 f0.2.2.1 f0.2.2.2 R g0 + side c0 f1.1 f1.2.1 f1.2.2.1 f1.2.2.2 R g1 + side c0 f2.1 f2.2.1 f2.2.2.1 f2.2.2.2 R g2 ≤ M / 2 ^ 16

/-- a side in the notation of the basic inequality: `n` counts twice there -/
theorem side_eq (c0 : ℝ) (W n q b : ℤ) (R g : ℝ) :
    side c0 W n q b R g = phi W ((n * xs c0 R g + q * xs c0 R g ^ 2) / 2) (b * xs c0 R g) R g := by unfold side phi; ring

/-! ## The basic inequality for one triangulation given as data -/

/-- With arbitrary transfers `b` (not antisymmetric): the sum of `b` over all darts is on the left. -/
theorem Metric.basic' {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} (r : T.Regular) (M : Metric T c0 Y R g)
    (w : Fin N → ℝ) (n b : Fin N → Fin N → ℝ) (n0 : ∀ x u, T.edge x u → 0 ≤ n x u) (ns : ∀ x u, T.edge x u → n u x = n x u) :
    2 * Real.pi * ∑ x, w x + ∑ x, ∑ u ∈ T.nbr x, b x u ≤ ∑ x, ∑ u ∈ T.nbr x, phi (w x + w u) (n x u) (b x u) (R x u) (g x u) := by
  have a := M.basic r w n (fun _ _ => 0) n0 ns (fun _ _ _ => by simp)
  simp only [add_zero] at a
  simp only [phi, sum_add_distrib]
  linarith

/-- **One triangulation.** `n x u t`, `b x u t` are functions of the inner product `t` of the edge, in the numbering of the list. If on every triple `f` of the
list every admissible tile whose sides satisfy `P` has `phi`-sum at most `m f`, then `2 π ∑ w + ∑ (b over all darts) ≤ ∑ m f`. With antisymmetric `b` the second sum
is `0`; if `b x u + b u x` is not zero for one edge only, this is a bound for the length of that edge. -/
theorem Shows.basic {T : Atlas N} {c0 c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {σ : Equiv.Perm (Fin N)} {L : List (Triple N)}
    (S : Shows T σ L) (r : T.Regular) (M : Metric T c0 Y R g) (s : Sep c Y)
    (P : Fin N → Fin N → ℝ → Prop) (hP : ∀ x u, T.edge (σ x) (σ u) → P x u ⟪Y (σ x), Y (σ u)⟫)
    (w : Fin N → ℝ) (n b : Fin N → Fin N → ℝ → ℝ) (n0 : ∀ x u t, P x u t → 0 ≤ n x u t) (ns : ∀ x u t, n u x t = n x u t) (m : Triple N → ℝ)
    (h : ∀ f ∈ L, ∀ R g0 g1 g2 : ℝ, Tile c0 c R g0 g1 g2 → P f.1 f.2.1 (prd R g0) → P f.2.1 f.2.2 (prd R g1) → P f.2.2 f.1 (prd R g2) →
      phi (w f.1 + w f.2.1) (n f.1 f.2.1 (prd R g0)) (b f.1 f.2.1 (prd R g0)) R g0
        + phi (w f.2.1 + w f.2.2) (n f.2.1 f.2.2 (prd R g1)) (b f.2.1 f.2.2 (prd R g1)) R g1
        + phi (w f.2.2 + w f.1) (n f.2.2 f.1 (prd R g2)) (b f.2.2 f.1 (prd R g2)) R g2 ≤ m f) :
    2 * Real.pi * ∑ x, w x + (L.map fun f => b f.1 f.2.1 ⟪Y (σ f.1), Y (σ f.2.1)⟫ + b f.2.1 f.2.2 ⟪Y (σ f.2.1), Y (σ f.2.2)⟫
      + b f.2.2 f.1 ⟪Y (σ f.2.2), Y (σ f.1)⟫).sum ≤ (L.map m).sum := by
  have a := M.basic' r (fun v => w (σ.symm v)) (fun x u => n (σ.symm x) (σ.symm u) ⟪Y x, Y u⟫) (fun x u => b (σ.symm x) (σ.symm u) ⟪Y x, Y u⟫)
    (fun x u e => n0 _ _ _ (by simpa using hP (σ.symm x) (σ.symm u) (by simpa using e)))
    (fun x u _ => by rw [ns, real_inner_comm])
  rw [S.sum, S.sum, Equiv.sum_comp σ.symm w] at a
  simp only [Equiv.symm_apply_apply] at a
  refine a.trans (List.sum_le_sum fun f hf => ?_)
  have t := S.tri f hf
  have q0 := M.prd_eq t.xu
  have q1 := M.prd_eq t.uy
  have q2 := M.prd_eq t.yx
  have e1 := M.R_tri t
  have e2 := (M.R_tri t.rot).trans e1
  rw [e1] at q1
  rw [e2] at q2
  have := h f hf _ _ _ _ (M.tile r s t) (q0 ▸ hP _ _ t.xu) (q1 ▸ hP _ _ t.uy) (q2 ▸ hP _ _ t.yx)
  simp only [e1, e2, q0, q1, q2]
  exact this

end
end Tammes
