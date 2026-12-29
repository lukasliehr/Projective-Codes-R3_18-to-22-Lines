import Tammes.MainHull
import Tammes.GeoCount

/-! # No separating triangles: every 3-cycle of edges is a face, if all degrees are at least 4

A local argument. Take three edges `x u, u z, z x` that do not bound a face, with `det ≥ 0`, and the sum of the three angles as small as possible.
At each corner the tiles between the two sides form a chain of at least two tiles. If there are exactly two at `u`, with the common side `u y`, then `x y z` is a
smaller triangle of the same kind (the angle sum drops by the two spherical excesses). So there are at least three tiles at each corner and the angles are at
least `3 a1 > π/2`. By the cosine law the three inner products are negative; then the first and the last tile of a chain have a long side and their angles are so
large that the sum contradicts the cosine law again. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Tammes
open Hull27
variable {N : ℕ}

namespace Turn

/-! ## Directions around a unit vector `u` -/

/-- the inner product of the parts of `a`, `b` orthogonal to `u` -/
def cs (u a b : V) : ℝ := ⟪a, b⟫ - ⟪u, a⟫ * ⟪u, b⟫

theorem inner_c (a b : V) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem unit_c {u : V} (h : ‖u‖ = 1) : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
  rw [← inner_c, real_inner_self_eq_norm_sq, h, one_pow]

private theorem bc (u0 u1 u2 a0 a1 a2 b0 b1 b2 : ℝ) (h : u0 * u0 + u1 * u1 + u2 * u2 = 1) :
    (a0 * b0 + a1 * b1 + a2 * b2) - (u0 * a0 + u1 * a1 + u2 * a2) * (u0 * b0 + u1 * b1 + u2 * b2) =
      (u1 * a2 - u2 * a1) * (u1 * b2 - u2 * b1) + (u2 * a0 - u0 * a2) * (u2 * b0 - u0 * b2) + (u0 * a1 - u1 * a0) * (u0 * b1 - u1 * b0) := by
  linear_combination (-(a0 * b0 + a1 * b1 + a2 * b2)) * h

theorem cos_add {u x p q : V} (h : ‖u‖ = 1) : cs u p p * cs u x q = cs u x p * cs u p q - det3 x u p * det3 p u q := by
  have n := unit_c h
  simp only [cs, inner_c, det3, bc _ _ _ _ _ _ _ _ _ n]
  linear_combination (-(x 0 * (u 1 * p 2 - p 1 * u 2) - x 1 * (u 0 * p 2 - p 0 * u 2) + x 2 * (u 0 * p 1 - p 0 * u 1)) *
    (p 0 * (u 1 * q 2 - q 1 * u 2) - p 1 * (u 0 * q 2 - q 0 * u 2) + p 2 * (u 0 * q 1 - q 0 * u 1))) * n

theorem sin_add {u x p q : V} (h : ‖u‖ = 1) : cs u p p * det3 x u q = det3 x u p * cs u p q + cs u x p * det3 p u q := by
  have n := unit_c h
  simp only [cs, inner_c, det3, bc _ _ _ _ _ _ _ _ _ n]
  ring

theorem gram {u x p : V} (h : ‖u‖ = 1) : cs u x x * cs u p p = cs u x p ^ 2 + det3 x u p ^ 2 := by
  have a := cos_add (x := x) (p := p) (q := x) h
  have b : cs u p x = cs u x p := by unfold cs; rw [real_inner_comm]; ring
  have c : det3 p u x = -det3 x u p := by unfold det3; ring
  rw [b, c] at a; linarith

theorem cs_self {u a : V} (ha : ‖a‖ = 1) : cs u a a = 1 - ⟪u, a⟫ ^ 2 := by
  unfold cs; rw [real_inner_self_eq_norm_sq, ha]; ring

/-- the length of the part of `a` orthogonal to `u` -/
def rr (u a : V) : ℝ := √(cs u a a)

/-- the direction of `q` is the direction of `x` turned by `S` (`e` is the orientation) -/
structure Dir (e : ℝ) (u x q : V) (S : ℝ) : Prop where
  c : cs u x q = rr u x * rr u q * Real.cos S
  s : e * det3 x u q = rr u x * rr u q * Real.sin S

theorem Dir.zero {e : ℝ} {u x : V} (h : 0 ≤ cs u x x) : Dir e u x x 0 := by
  constructor
  · rw [Real.cos_zero, mul_one]; exact (Real.mul_self_sqrt h).symm
  · rw [Real.sin_zero, mul_zero]; unfold det3; ring

theorem Dir.add {e : ℝ} (he : e ^ 2 = 1) {u x p q : V} {S A : ℝ} (hu : ‖u‖ = 1) (hp : 0 < cs u p p) (a : Dir e u x p S) (b : Dir e u p q A) :
    Dir e u x q (S + A) := by
  have r : rr u p * rr u p = cs u p p := Real.mul_self_sqrt hp.le
  constructor
  · refine mul_left_cancel₀ hp.ne' ?_
    rw [cos_add hu, Real.cos_add, a.c, b.c, ← r]
    linear_combination (-(e * det3 p u q)) * a.s - (rr u x * rr u p * Real.sin S) * b.s + (det3 x u p * det3 p u q) * he
  · refine mul_left_cancel₀ hp.ne' ?_
    have := sin_add (x := x) (p := p) (q := q) hu
    rw [Real.sin_add, ← r]
    rw [← r] at this
    linear_combination e * this + cs u p q * a.s + (rr u x * rr u p * Real.sin S) * b.c + (e * det3 p u q) * a.c + (rr u x * rr u p * Real.cos S) * b.s

/-- the angle at `u` between `a` and `b` -/
def ang (u a b : V) : ℝ := angle ⟪a, b⟫ ⟪u, a⟫ ⟪u, b⟫

theorem ang_comm (u a b : V) : ang u a b = ang u b a := by
  unfold ang angle; rw [real_inner_comm a b, mul_comm ⟪u, a⟫, mul_comm (1 - ⟪u, a⟫ ^ 2)]

theorem cs_nonneg {u a : V} (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) : 0 ≤ cs u a a := by
  rw [cs_self ha]
  have h := abs_real_inner_le_norm u a
  rw [hu, ha, one_mul] at h
  have := (sq_le_one_iff_abs_le_one _).mpr h
  linarith

theorem ang_eq {u a b : V} (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ang u a b = Real.arccos (cs u a b / (rr u a * rr u b)) := by
  unfold ang angle rr
  rw [← cs_self ha, ← cs_self hb, Real.sqrt_mul (cs_nonneg hu ha)]
  rfl

theorem Dir.ang {e : ℝ} {u a b : V} {S : ℝ} (d : Dir e u a b S) (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (a0 : 0 < cs u a a) (b0 : 0 < cs u b b)
    (S0 : 0 ≤ S) (S1 : S ≤ Real.pi) : Turn.ang u a b = S := by
  have h : 0 < rr u a * rr u b := mul_pos (Real.sqrt_pos.mpr a0) (Real.sqrt_pos.mpr b0)
  rw [ang_eq hu ha hb, d.c, mul_div_cancel_left₀ _ h.ne', Real.arccos_cos S0 S1]

/-- the angle of a positively oriented triangle -/
theorem Dir.face {e : ℝ} (he : e ^ 2 = 1) {u a b : V} (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (d : 0 < e * det3 a u b) :
    Dir e u a b (Turn.ang u a b) ∧ 0 < cs u a a ∧ 0 < cs u b b ∧ 0 < Turn.ang u a b := by
  have a0 := cs_nonneg hu ha
  have b0 := cs_nonneg hu hb
  have g := gram (x := a) (p := b) hu
  have D : 0 < det3 a u b ^ 2 := by have := pow_pos d 2; rwa [mul_pow, he, one_mul] at this
  have P : 0 < cs u a a * cs u b b := by rw [g]; positivity
  have a1 : 0 < cs u a a := lt_of_le_of_ne a0 fun h => by rw [← h, zero_mul] at P; exact P.false
  have b1 : 0 < cs u b b := lt_of_le_of_ne b0 fun h => by rw [← h, mul_zero] at P; exact P.false
  have h : 0 < rr u a * rr u b := mul_pos (Real.sqrt_pos.mpr a1) (Real.sqrt_pos.mpr b1)
  have h2 : (rr u a * rr u b) ^ 2 = cs u a a * cs u b b := by
    rw [mul_pow]; unfold rr; rw [Real.sq_sqrt a0, Real.sq_sqrt b0]
  set t := cs u a b / (rr u a * rr u b) with ht
  have tc : cs u a b = rr u a * rr u b * t := by rw [ht, mul_comm, div_mul_cancel₀ _ h.ne']
  have tt : 1 - t ^ 2 = (e * det3 a u b / (rr u a * rr u b)) ^ 2 := by
    rw [ht, div_pow, div_pow, h2, mul_pow, he, one_mul]
    field_simp
    linarith
  have t1 : t ^ 2 ≤ 1 := by have := sq_nonneg (e * det3 a u b / (rr u a * rr u b)); linarith
  have t2 := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp t1)
  have s : Real.sin (Turn.ang u a b) = e * det3 a u b / (rr u a * rr u b) := by
    rw [ang_eq hu ha hb, Real.sin_arccos, tt, Real.sqrt_sq (div_nonneg d.le h.le)]
  refine ⟨⟨?_, ?_⟩, a1, b1, ?_⟩
  · rw [ang_eq hu ha hb, Real.cos_arccos t2.1 t2.2, tc]
  · rw [s, mul_comm (rr u a * rr u b), div_mul_cancel₀ _ h.ne']
  · have n : 0 ≤ Turn.ang u a b := Real.arccos_nonneg _
    refine lt_of_le_of_ne n fun z => ?_
    rw [← z, Real.sin_zero] at s
    have := div_pos d h
    linarith

end Turn

/-! ## The tiles around a vertex -/

namespace IsHull
open Turn Hull27.Atlas
variable {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- the angle at `u` of the tile on the left of `x u` -/
def crn (T : Atlas N) (R g : Fin N → Fin N → ℝ) (u x : Fin N) : ℝ := om (R x u) (g x u) + om (R u (T.turn x u)) (g u (T.turn x u))

/-- the neighbour of `u` after `k` steps from `x` -/
def orb (T : Atlas N) (u x : Fin N) (k : ℕ) : Fin N := (fun w => T.turn w u)^[k] x

@[simp] theorem orb_zero {u x : Fin N} : orb T u x 0 = x := rfl
theorem orb_succ {u x : Fin N} (k : ℕ) : orb T u x (k + 1) = T.turn (orb T u x k) u := Function.iterate_succ_apply' _ _ _
theorem orb_add {u x : Fin N} (k l : ℕ) : orb T u x (k + l) = orb T u (orb T u x l) k := Function.iterate_add_apply _ _ _ _
theorem orb_one {u x : Fin N} : orb T u x 1 = T.turn x u := rfl

theorem orb_edge (r : T.Regular) {u x : Fin N} (e : T.edge x u) (k : ℕ) : T.edge (orb T u x k) u := by
  induction k with
  | zero => exact e
  | succ k ih => rw [orb_succ]; exact r.rev (r.post ih)

theorem orb_all (r : T.Regular) {u x z : Fin N} (e : T.edge x u) (f : T.edge z u) : ∃ k, orb T u x k = z :=
  r.cycle u (fun w => ∃ k, orb T u x k = w) (fun _ _ ⟨k, h⟩ => ⟨k + 1, by rw [orb_succ, h]⟩) x e ⟨0, rfl⟩ z f

/-- the first time that `z` is reached -/
theorem orb_first (r : T.Regular) {u x z : Fin N} (e : T.edge x u) (f : T.edge z u) (ne : x ≠ z) :
    ∃ m, orb T u x (m + 1) = z ∧ Set.InjOn (orb T u x) (Set.Iic (m + 1)) := by
  have h := orb_all r e f
  obtain ⟨m, hm⟩ : ∃ m, Nat.find h = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => ne (by have := Nat.find_spec h; rwa [h0] at this)
  have sp := Nat.find_spec h
  rw [hm] at sp
  have key : ∀ i j, i < j → j ≤ m + 1 → orb T u x i ≠ orb T u x j := by
    intro i j ij hj q
    have a : orb T u x (m + 1 - j + i) = z := by
      rw [orb_add, q, ← orb_add, Nat.sub_add_cancel hj, sp]
    have := Nat.find_min' h a
    omega
  refine ⟨m, sp, fun i hi j hj q => ?_⟩
  rcases lt_trichotomy i j with l | l | l
  · exact absurd q (key i j l hj)
  · exact l
  · exact absurd q.symm (key j i l hi)

section
variable (H : IsHull T c0 Y R g) (s : OnSphere Y) {e : ℝ} (he : e = 1 ∨ e = -1) (ori : ∀ x u, T.edge x u → 0 < e * det3 (Y x) (Y u) (Y (T.turn x u)))
include H s he ori

theorem crn_dir {x u : Fin N} (h : T.edge x u) : Dir e (Y u) (Y x) (Y (T.turn x u)) (crn T R g u x) ∧ 0 < cs (Y u) (Y x) (Y x) ∧ 0 < crn T R g u x := by
  have a := Dir.face (by rcases he with rfl | rfl <;> norm_num) (s u) (s x) (s (T.turn x u)) (ori x u h)
  have b : Turn.ang (Y u) (Y x) (Y (T.turn x u)) = crn T R g u x := H.corner x u h
  rw [b] at a
  exact ⟨a.1, a.2.1, a.2.2.2⟩

theorem orb_dir {x u : Fin N} (h : T.edge x u) (k : ℕ) : Dir e (Y u) (Y x) (Y (orb T u x k)) (∑ i ∈ range k, crn T R g u (orb T u x i)) := by
  induction k with
  | zero => simpa using Dir.zero (H.crn_dir s he ori h).2.1.le
  | succ k ih =>
    have a := H.crn_dir s he ori (orb_edge H.reg h k)
    rw [sum_range_succ, orb_succ]
    exact ih.add (by rcases he with rfl | rfl <;> norm_num) (s u) a.2.1 a.1

omit s he ori in
theorem crn_sum (u : Fin N) : ∑ x ∈ T.nbr u, crn T R g u x = 2 * Real.pi := by
  unfold crn
  rw [sum_add_distrib, H.reg.sum_turn u fun w => om (R u w) (g u w), add_comm, ← sum_add_distrib]
  exact H.sum u

/-- a part of the tiles at `u` has an angle at most `2 π` -/
theorem orb_le {x u : Fin N} (h : T.edge x u) {k : ℕ} (inj : Set.InjOn (orb T u x) (Set.Iio k)) (t : Finset (Fin N)) (ht : t ⊆ T.nbr u)
    (dis : ∀ i < k, orb T u x i ∉ t) : (∑ i ∈ range k, crn T R g u (orb T u x i)) + ∑ w ∈ t, crn T R g u w ≤ 2 * Real.pi := by
  rw [← H.crn_sum u, ← sum_image (g := orb T u x) (fun i hi j hj q => inj (by simpa using hi) (by simpa using hj) q), ← sum_union]
  · refine sum_le_sum_of_subset_of_nonneg (union_subset (fun w hw => ?_) ht) fun w hw _ => (H.crn_dir s he ori (H.reg.rev (mem_nbr.mp hw))).2.2.le
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    exact mem_nbr.mpr (H.reg.rev (orb_edge H.reg h i))
  · refine disjoint_left.mpr fun w hw => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    exact dis i (mem_range.mp hi)

/-- the angle at `u` between two edges, seen as a chain of tiles -/
theorem chain {x u z : Fin N} (h : T.edge x u) (k : T.edge z u) (ne : x ≠ z) (d : 0 ≤ e * det3 (Y x) (Y u) (Y z)) :
    ∃ m, orb T u x (m + 1) = z ∧ Set.InjOn (orb T u x) (Set.Iic (m + 1)) ∧
      ang (Y u) (Y x) (Y z) = ∑ i ∈ range (m + 1), crn T R g u (orb T u x i) ∧ ang (Y u) (Y x) (Y z) ≤ Real.pi := by
  obtain ⟨m, hm, inj⟩ := orb_first H.reg h k ne
  have D := H.orb_dir s he ori h (m + 1)
  rw [hm] at D
  have pos : ∀ i, 0 < crn T R g u (orb T u x i) := fun i => (H.crn_dir s he ori (orb_edge H.reg h i)).2.2
  have S0 : 0 < ∑ i ∈ range (m + 1), crn T R g u (orb T u x i) := sum_pos (fun i _ => pos i) ⟨0, by simp⟩
  have cz := H.crn_dir s he ori k
  have cx := H.crn_dir s he ori h
  have S2 := H.orb_le s he ori h (k := m + 1) (inj.mono fun i hi => (Set.mem_Iio.mp hi).le) {z} (by simpa using H.reg.rev k) (fun i hi q => by
    rw [mem_singleton, ← hm] at q
    have := inj (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr le_rfl) q
    omega)
  rw [sum_singleton] at S2
  generalize hS : ∑ i ∈ range (m + 1), crn T R g u (orb T u x i) = S at *
  have S1 : S ≤ Real.pi := by
    by_contra q
    have a : 0 < Real.sin (S - Real.pi) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [cz.2.2])
    rw [Real.sin_sub_pi] at a
    have b : 0 < rr (Y u) (Y x) * rr (Y u) (Y z) := mul_pos (Real.sqrt_pos.mpr cx.2.1) (Real.sqrt_pos.mpr cz.2.1)
    rw [D.s] at d
    nlinarith
  have A := D.ang (s u) (s x) (s z) cx.2.1 cz.2.1 S0.le S1
  exact ⟨m, hm, inj, A.trans hS.symm, A ▸ S1⟩

/-- the chain from `x` to `z` without its first or its last tile; the number of tiles is two or at least three -/
theorem split {x u y w z : Fin N} (h : T.Arc x u y) (k : T.Arc w u z) (ne : x ≠ z) (nyz : y ≠ z) (d : 0 ≤ e * det3 (Y x) (Y u) (Y z)) :
    (0 < e * det3 (Y y) (Y u) (Y z) ∧ ang (Y u) (Y y) (Y z) = ang (Y u) (Y x) (Y z) - crn T R g u x) ∧
    (0 < e * det3 (Y x) (Y u) (Y w) ∧ ang (Y u) (Y x) (Y w) = ang (Y u) (Y x) (Y z) - crn T R g u w) ∧
    ((T.turn y u = z ∧ ang (Y u) (Y x) (Y z) = crn T R g u x + crn T R g u y) ∨
      ∃ v, T.edge v u ∧ crn T R g u x + crn T R g u v + crn T R g u w ≤ ang (Y u) (Y x) (Y z)) := by
  have r := H.reg
  have hz : T.edge z u := by have := r.rev (r.post k.edge); rwa [k.next] at this
  have hy : T.edge y u := by have := r.rev (r.post h.edge); rwa [h.next] at this
  obtain ⟨m, hm, inj, A, le⟩ := H.chain s he ori h.edge hz ne d
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero fun m0 => nyz (by rw [← hm, m0, ← h.next]; rfl)
  have shift i : orb T u x (i + 1) = orb T u y i := by rw [orb_add, orb_one, h.next]
  have hw : orb T u x (n + 1) = w := r.inj (orb_edge r h.edge _) k.edge (by rw [k.next, ← orb_succ, hm])
  have pos {v} (hv : T.edge v u) : 0 < crn T R g u v := (H.crn_dir s he ori hv).2.2
  have cc {v} (hv : T.edge v u) : 0 < cs (Y u) (Y v) (Y v) := (H.crn_dir s he ori hv).2.1
  have sg {a b : Fin N} {S : ℝ} (ha : T.edge a u) (hb : T.edge b u) (D : Dir e (Y u) (Y a) (Y b) S) (S0 : 0 < S) (S1 : S < Real.pi) :
      0 < e * det3 (Y a) (Y u) (Y b) ∧ ang (Y u) (Y a) (Y b) = S :=
    ⟨by rw [D.s]; exact mul_pos (mul_pos (Real.sqrt_pos.mpr (cc ha)) (Real.sqrt_pos.mpr (cc hb))) (Real.sin_pos_of_pos_of_lt_pi S0 S1),
      D.ang (s u) (s a) (s b) (cc ha) (cc hb) S0.le S1.le⟩
  refine ⟨?_, ?_, ?_⟩
  · have D := H.orb_dir s he ori hy (n + 1)
    rw [← shift, hm] at D
    have q : ∑ i ∈ range (n + 1), crn T R g u (orb T u y i) = ang (Y u) (Y x) (Y z) - crn T R g u x := by
      rw [A, sum_range_succ' _ (n + 1), orb_zero, add_sub_cancel_right]; simp only [shift]
    have S0 : 0 < ∑ i ∈ range (n + 1), crn T R g u (orb T u y i) := sum_pos (fun i _ => pos (orb_edge r hy i)) ⟨0, by simp⟩
    rw [q] at D S0
    exact sg hy hz D S0 (by linarith [pos h.edge])
  · have D := H.orb_dir s he ori h.edge (n + 1)
    rw [hw] at D
    have q : ∑ i ∈ range (n + 1), crn T R g u (orb T u x i) = ang (Y u) (Y x) (Y z) - crn T R g u w := by
      rw [A, sum_range_succ _ (n + 1), hw, add_sub_cancel_right]
    have S0 : 0 < ∑ i ∈ range (n + 1), crn T R g u (orb T u x i) := sum_pos (fun i _ => pos (orb_edge r h.edge i)) ⟨0, by simp⟩
    rw [q] at D S0
    exact sg h.edge k.edge D S0 (by linarith [pos k.edge])
  · rcases n with _ | n
    · left
      refine ⟨by rw [← hm, orb_succ, orb_one, h.next], ?_⟩
      rw [A, sum_range_succ, sum_range_one, orb_zero, orb_one, h.next]
    · right
      refine ⟨y, hy, ?_⟩
      rw [A, sum_range_succ, hw, sum_range_succ', sum_range_succ', orb_zero, zero_add, orb_one, h.next]
      have : 0 ≤ ∑ i ∈ range n, crn T R g u (orb T u x (i + 1 + 1)) := sum_nonneg fun i _ => (pos (orb_edge r h.edge _)).le
      linarith

/-- two more tiles on the other side -/
theorem other {x y z u : Fin N} (hx : T.edge x y) (h : T.Arc z y u) (k : T.Arc u y x) (ne : x ≠ z) (d : 0 ≤ e * det3 (Y x) (Y y) (Y z)) :
    ang (Y y) (Y x) (Y z) + crn T R g y z + crn T R g y u ≤ 2 * Real.pi := by
  have r := H.reg
  obtain ⟨m, hm, inj, A, _⟩ := H.chain s he ori hx h.edge ne d
  have zu : z ≠ u := fun q => r.back h.edge (by rw [h.next, q])
  have := H.orb_le s he ori hx (k := m + 1) (inj.mono fun i hi => (Set.mem_Iio.mp hi).le) {z, u}
    (by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl
        · exact mem_nbr.mpr (r.rev h.edge)
        · exact mem_nbr.mpr (r.rev k.edge)) (fun i hi q => by
      simp only [mem_insert, mem_singleton] at q
      rcases q with q | q
      · rw [← hm] at q
        have := inj (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr le_rfl) q
        omega
      · have a : orb T y x (i + 1) = orb T y x 0 := by rw [orb_succ, q, k.next, orb_zero]
        have := inj (Set.mem_Iic.mpr hi) (Set.mem_Iic.mpr (Nat.zero_le _)) a
        omega)
  rw [sum_pair zu, ← A] at this
  linarith
end

/-! ## The bounds for tiles -/

/-- What is needed from the tile bounds: the spherical excess is positive; every angle is at least `a1`; an angle with a side of inner product `p` is at least
`l (c0 - p) / (1 - c0) - b`. -/
structure _root_.Tammes.CliqueTiles (c0 a1 l b : ℝ) : Prop where
  ex : ∀ R g0 g1 g2, Tile c0 c0 R g0 g1 g2 → Real.pi / 2 < om R g0 + om R g1 + om R g2
  lo : ∀ R g0 g1 g2, Tile c0 c0 R g0 g1 g2 → a1 ≤ om R g0 + om R g1
  si : ∀ R g0 g1 g2, Tile c0 c0 R g0 g1 g2 → l * xs c0 R g0 - b ≤ om R g0 + om R g1

/-- the numerical conditions; they hold for 15, 16, 17, 18, 20 points -/
structure _root_.Tammes.CliqueNum (c0 a1 l b : ℝ) : Prop where
  c00 : 0 ≤ c0
  c01 : c0 < 1
  lo : 35 / 100 ≤ c0 ^ 2
  sl : 1 - c0 ≤ l
  a : 57 / 100 ≤ a1
  ab : 10472 / 10000 ≤ a1 + (l * (c0 / (1 - c0)) - b)

theorem crn_tri (H : IsHull T c0 Y R g) {x u y : Fin N} (t : T.Tri x u y) : crn T R g u x = om (R x u) (g x u) + om (R x u) (g u y) := by
  unfold crn; rw [t.a.next, H.R_tri t]

section
variable (H : IsHull T c0 Y R g) (S : Sep c0 Y) {a1 l b : ℝ} (B : CliqueTiles c0 a1 l b)
include H S B
theorem crn_lo {x u : Fin N} (h : T.edge x u) : a1 ≤ crn T R g u x := by
  have t := H.reg.corner h
  rw [H.crn_tri t]; exact B.lo _ _ _ _ (H.toMetric.tile H.reg S t)

theorem crn_first {x u : Fin N} (h : T.edge x u) : l * ((c0 - ⟪Y u, Y x⟫) / (1 - c0)) - b ≤ crn T R g u x := by
  have t := H.reg.corner h
  rw [H.crn_tri t, real_inner_comm, H.prd_eq h]; exact B.si _ _ _ _ (H.toMetric.tile H.reg S t)

theorem crn_last {x u y : Fin N} (h : T.Arc x u y) : l * ((c0 - ⟪Y u, Y y⟫) / (1 - c0)) - b ≤ crn T R g u x := by
  have t := H.reg.corner h.edge
  rw [h.next] at t
  rw [H.crn_tri t, H.prd_eq t.uy, H.R_tri t, add_comm]
  exact B.si _ _ _ _ (H.toMetric.tile H.reg S t).rot.rot.swap

theorem crn_ex {x u y : Fin N} (t : T.Tri x u y) : Real.pi < crn T R g u x + crn T R g y u + crn T R g x y := by
  rw [H.crn_tri t, H.crn_tri t.rot, H.crn_tri t.rot.rot, H.R_tri t.rot, H.R_tri t]
  linarith [B.ex _ _ _ _ (H.toMetric.tile H.reg S t)]
end

/-! ## The smallest bad triangle -/

/-- three edges that do not bound a tile on their left, not negatively oriented -/
structure Bad (T : Atlas N) (Y : Fin N → V) (e : ℝ) (x u z : Fin N) : Prop where
  xu : T.edge x u
  uz : T.edge u z
  zx : T.edge z x
  no : ¬ T.Tri x u z
  d : 0 ≤ e * det3 (Y x) (Y u) (Y z)

theorem Bad.rot {e : ℝ} {x u z : Fin N} (h : Bad T Y e x u z) : Bad T Y e u z x :=
  ⟨h.uz, h.zx, h.xu, fun t => h.no t.rot.rot, by have := h.d; rwa [← Half.det3_rot] at this⟩

def size (Y : Fin N → V) (x u z : Fin N) : ℝ := ang (Y u) (Y x) (Y z) + ang (Y z) (Y u) (Y x) + ang (Y x) (Y z) (Y u)

theorem size_rot (x u z : Fin N) : size Y u z x = size Y x u z := by unfold size; ring

theorem shrink (H : IsHull T c0 Y R g) (S : Sep c0 Y) {a1 l b : ℝ} (B : CliqueTiles c0 a1 l b) (deg : ∀ v, 4 ≤ (T.nbr v).card)
    {e : ℝ} (he : e = 1 ∨ e = -1) (ori : ∀ x u, T.edge x u → 0 < e * det3 (Y x) (Y u) (Y (T.turn x u))) {x u z : Fin N} (h : Bad T Y e x u z)
    (two : T.turn (T.turn x u) u = z) : ∃ y, Bad T Y e x y z ∧ size Y x y z < size Y x u z := by
  have r := H.reg
  have s := S.1
  have t1 := r.corner h.xu
  generalize hy : T.turn x u = y at t1 two
  have t2 := r.corner (r.rev t1.uy)
  rw [two] at t2
  have yz : y ≠ z := fun q => h.no (q ▸ t1)
  have xz : x ≠ z := (r.ne h.zx).symm
  have xy : x ≠ y := r.ne (r.rev t1.yx)
  have ux : u ≠ x := (r.ne h.xu).symm
  have uz : u ≠ z := r.ne h.uz
  have at_u : ang (Y u) (Y x) (Y z) = crn T R g u x + crn T R g u y := by
    obtain ⟨m, hm, inj, A, _⟩ := H.chain s he ori h.xu (r.rev h.uz) xz h.d
    have o2 : orb T u x 2 = z := by rw [orb_succ, orb_one, hy, two]
    have : m = 1 := by
      rcases m with _ | _ | m
      · exact absurd (by rw [← hm, ← hy]; rfl) yz
      · rfl
      · have := inj (Set.mem_Iic.mpr (by omega : 2 ≤ m + 1 + 1 + 1)) (Set.mem_Iic.mpr le_rfl) (o2.trans hm.symm)
        omega
    subst this
    rw [A, sum_range_succ, sum_range_one, orb_zero, orb_one, hy]
  obtain ⟨w, hw⟩ := r.pre h.zx
  have at_z := (H.split s he ori t2.b hw ux (Ne.symm xy) h.rot.d).1
  have at_x := (H.split s he ori (r.corner h.zx).a t1.c uz.symm (fun q => h.rot.rot.no (q ▸ r.corner h.zx)) h.rot.rot.d).2.1
  have dn : 0 < e * det3 (Y x) (Y y) (Y z) := by have := at_z.1; rwa [Half.det3_rot] at this
  have at_y := H.other s he ori (r.rev t1.yx) t2.c t1.b xz dn.le
  refine ⟨y, ⟨r.rev t1.yx, r.rev t2.yx, h.zx, fun t => ?_, dn.le⟩, ?_⟩
  · have three : T.nbr y ⊆ {x, z, u} := fun j hj => r.cycle y (· ∈ ({x, z, u} : Finset (Fin N))) (fun i _ hi => by
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl
      · right; left; exact t.a.next
      · right; right; exact t2.c.next
      · left; exact t1.b.next) x (r.rev t1.yx) (by simp) j (r.rev (mem_nbr.mp hj))
    have := (deg y).trans ((card_le_card three).trans card_le_three)
    omega
  · have e1 := H.crn_ex S B t1
    have e2 := H.crn_ex S B t2
    unfold size
    rw [at_u, at_z.2, at_x.2]
    linarith

/-! ## The numbers -/

theorem cos_big {d A : ℝ} (d0 : 0 < d) (d1 : d ≤ 1) (h : 1.5708 + d ≤ A) (h1 : A ≤ Real.pi) : Real.cos A ≤ -(d - d ^ 3 / 6) := by
  have p := Real.pi_lt_d4
  have a : Real.cos A ≤ Real.cos (d + Real.pi / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) h1 (by norm_num at h p ⊢; linarith)
  rw [Real.cos_add_pi_div_two] at a
  linarith [Real.sin_gt_sub_cube d0]

theorem root_lo {m P Q : ℝ} (h : 0 ≤ 1 - m ^ 2) (p : P ^ 2 ≤ m ^ 2) (q : Q ^ 2 ≤ m ^ 2) : 1 - m ^ 2 ≤ √((1 - P ^ 2) * (1 - Q ^ 2)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]
  exact mul_le_mul (by linarith) (by linarith) h (by linarith)

/-- the largest of three inner products is not positive -/
theorem max_neg {m k P Q W : ℝ} (h : 0 ≤ 1 - m ^ 2) (k0 : 0 ≤ k) (q0 : m ^ 2 < k * (1 - m ^ 2)) (p : -m < P) (q : -m < Q) (P1 : P < 1)
    (c : W - P * Q ≤ -k * √((1 - P ^ 2) * (1 - Q ^ 2))) (pw : P ≤ W) (qw : Q ≤ W) : W ≤ 0 := by
  by_contra w
  push_neg at w
  have s := Real.sqrt_nonneg ((1 - P ^ 2) * (1 - Q ^ 2))
  have ks := mul_nonneg k0 s
  have pq : 0 < P * Q := by linarith
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos pq with ⟨a, b⟩ | ⟨a, b⟩
  · nlinarith
  · have r := root_lo h (P := P) (Q := Q) (by nlinarith) (by nlinarith)
    have := mul_le_mul_of_nonneg_left r k0
    nlinarith

/-- the corner opposite to the largest inner product `W`: the bounds for its angle contradict the cosine law -/
theorem numbers_max {a s P Q W A : ℝ} (ab : 10472 / 10000 ≤ a + s) (hP : -(3 / 10) < P) (hQ : -(3 / 10) < Q) (P0 : P ≤ 0) (Q0 : Q ≤ 0)
    (PW : P ≤ W) (QW : Q ≤ W) (hA : A ≤ Real.pi) (cA : W - P * Q = √((1 - P ^ 2) * (1 - Q ^ 2)) * Real.cos A)
    (h3 : 3 * a ≤ A) (big : a + (s - P) + (s - Q) ≤ A) : False := by
  have p := Real.pi_lt_d4
  obtain ⟨t, ht⟩ : ∃ t, t = -(P + Q) / 2 := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by linarith
  have t1 : t ≤ 3 / 10 := by linarith
  have A1 : Real.pi / 2 + 3 / 2 * t < A := by norm_num at p; linarith
  have c1 : Real.cos A < Real.cos (3 / 2 * t + Real.pi / 2) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hA (by linarith)
  rw [Real.cos_add_pi_div_two] at c1
  have s1 : 10 / 7 * t ≤ Real.sin (3 / 2 * t) := by
    rcases t0.eq_or_lt with h | h
    · rw [← h]; simp
    · have a := Real.sin_gt_sub_cube (x := 3 / 2 * t) (by linarith)
      have b : t ^ 2 ≤ 9 / 100 := by nlinarith
      have c := mul_le_mul_of_nonneg_left b t0
      nlinarith
  have r : 91 / 100 ≤ √((1 - P ^ 2) * (1 - Q ^ 2)) := by
    have := root_lo (m := 3 / 10) (P := P) (Q := Q) (by norm_num) (by nlinarith) (by nlinarith)
    norm_num at this ⊢; exact this
  have pq : P * Q ≤ t ^ 2 := by rw [ht]; nlinarith [sq_nonneg (P - Q)]
  have tt : t ^ 2 ≤ 3 / 10 * t := by nlinarith
  have c2 : Real.cos A < -(10 / 7 * t) := by linarith
  have u : √((1 - P ^ 2) * (1 - Q ^ 2)) * Real.cos A < 91 / 100 * -(10 / 7 * t) :=
    calc _ < √((1 - P ^ 2) * (1 - Q ^ 2)) * -(10 / 7 * t) := mul_lt_mul_of_pos_left c2 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonpos_right r (by linarith)
  linarith

/-- the cosine law with the bounds for the three angles is contradictory -/
theorem numbers {a s P Q W A B C : ℝ} (ab : 10472 / 10000 ≤ a + s) (a0 : 57 / 100 ≤ a)
    (hP : -(3 / 10) < P) (hQ : -(3 / 10) < Q) (hW : -(3 / 10) < W) (P1 : P < 1) (Q1 : Q < 1) (W1 : W < 1)
    (hA : A ≤ Real.pi) (hB : B ≤ Real.pi) (hC : C ≤ Real.pi)
    (cA : W - P * Q = √((1 - P ^ 2) * (1 - Q ^ 2)) * Real.cos A) (cB : P - Q * W = √((1 - Q ^ 2) * (1 - W ^ 2)) * Real.cos B)
    (cC : Q - W * P = √((1 - W ^ 2) * (1 - P ^ 2)) * Real.cos C) (A3 : 3 * a ≤ A) (B3 : 3 * a ≤ B) (C3 : 3 * a ≤ C)
    (bA : P ≤ 0 → Q ≤ 0 → a + (s - P) + (s - Q) ≤ A) (bB : Q ≤ 0 → W ≤ 0 → a + (s - Q) + (s - W) ≤ B)
    (bC : W ≤ 0 → P ≤ 0 → a + (s - W) + (s - P) ≤ C) : False := by
  have M : (0 : ℝ) ≤ 1 - (3 / 10) ^ 2 := by norm_num
  have q0 : (3 / 10 : ℝ) ^ 2 < 13 / 100 * (1 - (3 / 10) ^ 2) := by norm_num
  have k0 : (0 : ℝ) ≤ 13 / 100 := by norm_num
  have cs {X : ℝ} (h : 3 * a ≤ X) (hX : X ≤ Real.pi) : Real.cos X ≤ -(13 / 100) := by
    have := cos_big (d := 1392 / 10000) (by norm_num) (by norm_num) (by linarith) hX
    norm_num at this ⊢; linarith
  have up {X r : ℝ} (r0 : 0 ≤ r) (h : 3 * a ≤ X) (hX : X ≤ Real.pi) : r * Real.cos X ≤ -(13 / 100) * r := by
    rw [mul_comm (-(13 / 100) : ℝ)]; exact mul_le_mul_of_nonneg_left (cs h hX) r0
  have eA := cA.trans_le (up (Real.sqrt_nonneg _) A3 hA)
  have eB := cB.trans_le (up (Real.sqrt_nonneg _) B3 hB)
  have eC := cC.trans_le (up (Real.sqrt_nonneg _) C3 hC)
  have mx : (P ≤ W ∧ Q ≤ W) ∨ (Q ≤ P ∧ W ≤ P) ∨ (W ≤ Q ∧ P ≤ Q) := by
    rcases le_total P W with h1 | h1
    · rcases le_total Q W with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h2, h1.trans h2⟩)
    · rcases le_total P Q with h2 | h2
      · exact Or.inr (Or.inr ⟨h1.trans h2, h2⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
  rcases mx with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
  · have n := max_neg M k0 q0 hP hQ P1 eA x y
    exact numbers_max ab hP hQ (x.trans n) (y.trans n) x y hA cA A3 (bA (x.trans n) (y.trans n))
  · have n := max_neg M k0 q0 hQ hW Q1 eB x y
    exact numbers_max ab hQ hW (x.trans n) (y.trans n) x y hB cB B3 (bB (x.trans n) (y.trans n))
  · have n := max_neg M k0 q0 hW hP W1 eC x y
    exact numbers_max ab hW hP (x.trans n) (y.trans n) x y hC cC C3 (bC (x.trans n) (y.trans n))

/-- **Every 3-cycle of edges is a tile**, if all degrees are at least 4. -/
theorem clique (H : IsHull T c0 Y R g) (S : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card) {a1 l b : ℝ} (B : CliqueTiles c0 a1 l b)
    (n : CliqueNum c0 a1 l b) (x u y : Fin N) (h1 : T.edge x u) (h2 : T.edge u y) (h3 : T.edge y x) : T.Tri x u y ∨ T.Tri y u x := by
  obtain ⟨e, he, ori⟩ := H.ori
  have r := H.reg
  have s := S.1
  -- no bad triangle
  have key : ∀ x u z, ¬ Bad T Y e x u z := by
    by_contra q
    push_neg at q
    obtain ⟨x0, u0, z0, h0⟩ := q
    obtain ⟨⟨x, u, z⟩, hp, least⟩ := (univ.filter fun p : Fin N × Fin N × Fin N => Bad T Y e p.1 p.2.1 p.2.2).exists_min_image
      (fun p => size Y p.1 p.2.1 p.2.2) ⟨(x0, u0, z0), by simpa using h0⟩
    simp only [mem_filter, mem_univ, true_and, Prod.forall] at hp least
    -- the three corners
    have at_corner {x u z : Fin N} (h : Bad T Y e x u z) (sz : ∀ a b c, Bad T Y e a b c → size Y x u z ≤ size Y a b c) :
        a1 + (l * ((c0 - ⟪Y u, Y x⟫) / (1 - c0)) - b) + (l * ((c0 - ⟪Y u, Y z⟫) / (1 - c0)) - b) ≤ ang (Y u) (Y x) (Y z) ∧
        3 * a1 ≤ ang (Y u) (Y x) (Y z) ∧ ang (Y u) (Y x) (Y z) ≤ Real.pi ∧
        ⟪Y x, Y z⟫ - ⟪Y u, Y x⟫ * ⟪Y u, Y z⟫ = √((1 - ⟪Y u, Y x⟫ ^ 2) * (1 - ⟪Y u, Y z⟫ ^ 2)) * Real.cos (ang (Y u) (Y x) (Y z)) := by
      obtain ⟨w, hw⟩ := r.pre h.uz
      have xz : x ≠ z := (r.ne h.zx).symm
      have yz : T.turn x u ≠ z := fun q => h.no (q ▸ r.corner h.xu)
      have sp := (H.split s he ori ⟨h.xu, rfl⟩ hw xz yz h.d).2.2
      have ch := H.chain s he ori h.xu (r.rev h.uz) xz h.d
      rcases sp with ⟨two, _⟩ | ⟨v, hv, le⟩
      · obtain ⟨y, hy, lt⟩ := shrink H S B deg he ori h two
        exact absurd (sz _ _ _ hy) (not_le.mpr lt)
      · have f1 := H.crn_first S B h.xu
        have f2 := H.crn_last S B hw
        have g1 := H.crn_lo S B h.xu
        have g2 := H.crn_lo S B hv
        have g3 := H.crn_lo S B hw.edge
        obtain ⟨m, hm, _, A, le'⟩ := ch
        have D := H.orb_dir s he ori h.xu (m + 1)
        rw [hm, ← A] at D
        refine ⟨by linarith, by linarith, le', ?_⟩
        have := D.c
        rw [rr, rr, ← Real.sqrt_mul (cs_nonneg (s u) (s x)), cs_self (s x), cs_self (s z)] at this
        exact this
    have c1 := at_corner hp least
    have c2 := at_corner hp.rot fun a b c h => by rw [size_rot]; exact least a b c h
    have c3 := at_corner hp.rot.rot fun a b c h => by rw [size_rot, size_rot]; exact least a b c h
    have lo {a b : Fin N} (h : T.edge a b) : -(3 / 10) < ⟪Y a, Y b⟫ := by linarith [H.prod_lo n.c00 h, n.lo]
    have hi {a b : Fin N} (h : T.edge a b) : ⟪Y a, Y b⟫ < 1 := (S.2 _ _ (r.ne h)).trans_lt n.c01
    -- a side with a product `p ≤ 0`: the slope of the bound is at least 1
    have sl {p : ℝ} (hp : p ≤ 0) : (l * (c0 / (1 - c0)) - b) - p ≤ l * ((c0 - p) / (1 - c0)) - b := by
      have c1 : 0 < 1 - c0 := by linarith [n.c01]
      have e : l * ((c0 - p) / (1 - c0)) = l * (c0 / (1 - c0)) + l / (1 - c0) * -p := by field_simp; ring
      have f : 1 ≤ l / (1 - c0) := (one_le_div c1).mpr n.sl
      nlinarith
    have c2' := c2.2.2.2
    have c3' := c3.2.2.2
    have b2 := c2.1
    have b3 := c3.1
    rw [real_inner_comm (Y u) (Y z), real_inner_comm (Y x) (Y z)] at c2' b2
    rw [real_inner_comm (Y u) (Y x)] at c3' b3
    rw [real_inner_comm (Y u) (Y z)] at c3'
    exact numbers n.ab n.a (lo (r.rev hp.xu)) (lo hp.uz) (lo (r.rev hp.zx)) (hi (r.rev hp.xu)) (hi hp.uz) (hi (r.rev hp.zx))
      c1.2.2.1 c2.2.2.1 c3.2.2.1 c1.2.2.2 c2' c3' c1.2.1 c2.2.1 c3.2.1 (fun p q => by linarith [sl p, sl q, c1.1])
      (fun p q => by linarith [sl p, sl q]) (fun p q => by linarith [sl p, sl q])
  by_cases t : T.Tri x u y
  · exact Or.inl t
  by_cases t' : T.Tri y u x
  · exact Or.inr t'
  exfalso
  rcases le_total 0 (e * det3 (Y x) (Y u) (Y y)) with d | d
  · exact key x u y ⟨h1, h2, h3, t, d⟩
  · exact key y u x ⟨r.rev h2, r.rev h1, r.rev h3, t', by
      have : det3 (Y y) (Y u) (Y x) = -det3 (Y x) (Y u) (Y y) := by unfold det3; ring
      rw [this]; linarith⟩

end IsHull

/-- the three bounds in the integer format of the tables -/
theorem CliqueTiles.of {c0 : ℝ} {W0 W1 W2 b2 M0 M1 M2 : ℤ} (w0 : 0 < W0) (w1 : 0 < W1) (w2 : 0 < W2) (m0 : 102945 * W0 ≤ M0)
    (h0 : TileBound c0 (-W0, 0, 0, 0) (-W0, 0, 0, 0) (-W0, 0, 0, 0) (-M0)) (h1 : TileBound c0 (-W1, 0, 0, 0) (-W1, 0, 0, 0) (0, 0, 0, 0) (-M1))
    (h2 : TileBound c0 (-W2, 0, 0, b2) (-W2, 0, 0, 0) (0, 0, 0, 0) M2) :
    CliqueTiles c0 (M1 / (65536 * W1)) (b2 / W2) (M2 / (65536 * W2)) := by
  have r0 : (0 : ℝ) < W0 := by exact_mod_cast w0
  have r1 : (0 : ℝ) < W1 := by exact_mod_cast w1
  have r2 : (0 : ℝ) < W2 := by exact_mod_cast w2
  refine ⟨fun R g0 g1 g2 t => ?_, fun R g0 g1 g2 t => ?_, fun R g0 g1 g2 t => ?_⟩
  · have a := h0 _ _ _ _ t
    have p := Real.pi_lt_d4
    have m : 102945 * (W0 : ℝ) ≤ M0 := by exact_mod_cast m0
    simp only [side] at a
    push_cast at a
    refine lt_of_mul_lt_mul_left (a := (W0 : ℝ)) ?_ r0.le
    have := mul_lt_mul_of_pos_left p r0
    norm_num at a this ⊢
    linarith
  · have a := h1 _ _ _ _ t
    simp only [side] at a
    push_cast at a
    rw [div_le_iff₀ (by positivity)]
    norm_num at a ⊢
    linarith
  · have a := h2 _ _ _ _ t
    simp only [side] at a
    push_cast at a
    refine le_of_mul_le_mul_left (a := (W2 : ℝ)) ?_ r2
    have e : (W2 : ℝ) * (b2 / W2 * xs c0 R g0 - M2 / (65536 * W2)) = b2 * xs c0 R g0 - M2 / 65536 := by field_simp
    rw [e]
    norm_num at a ⊢
    linarith

end Tammes
#print axioms Tammes.IsHull.clique
