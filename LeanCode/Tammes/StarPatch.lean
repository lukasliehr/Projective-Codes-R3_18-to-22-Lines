import Tammes.StarCost

/-! # Lower bounds for the cost of one star, two adjacent stars, a star with its second ring

Every face gets one bound `FB`; the ends of an edge in its two faces cancel except for the weight times `Ω` (`rho_pair`), and the sum of `Ω` around a vertex is `2 π`.
`lk T v u i`: the neighbours of `v` from `u` on, in the order of `turn v`. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Tammes.Star
open Hull27 Hull27.Atlas
variable {nv : ℕ} {T : Atlas nv}

/-! ### The neighbours in order -/
def lk (T : Atlas nv) (v u : Fin nv) (i : ℕ) : Fin nv := (Wide.flip T).ringAt v u i
section
variable (r : T.Regular) {v u : Fin nv} (e : T.edge v u)
@[simp] theorem lk_zero : lk T v u 0 = u := rfl
theorem lk_succ (i : ℕ) : lk T v u (i + 1) = T.turn v (lk T v u i) := ringAt_succ (T := Wide.flip T) i
include r e
theorem lk_edge (i : ℕ) : T.edge v (lk T v u i) := ringAt_edge (T := Wide.flip T) (Wide.flip_regular r r.pure) e i
theorem lk_card (i : ℕ) : lk T v u (i + (T.nbr v).card) = lk T v u i := ringAt_add_card (T := Wide.flip T) (Wide.flip_regular r r.pure) e i
theorem lk_card0 : lk T v u (T.nbr v).card = u := by have := lk_card r e 0; rwa [Nat.zero_add] at this
theorem lk_inj {i j : ℕ} (hi : i < (T.nbr v).card) (hj : j < (T.nbr v).card) (h : lk T v u i = lk T v u j) : i = j :=
  ringAt_injOn (T := Wide.flip T) (Wide.flip_regular r r.pure) e (mem_coe.mpr (mem_range.mpr hi)) (mem_coe.mpr (mem_range.mpr hj)) h
theorem sum_lk (F : Fin nv → ℝ) : ∑ x ∈ T.nbr v, F x = ∑ i ∈ range (T.nbr v).card, F (lk T v u i) := sum_ring (T := Wide.flip T) (Wide.flip_regular r r.pure) e F
theorem lk_tri (i : ℕ) : T.Tri v (lk T v u i) (lk T v u (i + 1)) := by rw [lk_succ]; exact r.corner (lk_edge r e i)
omit e in
theorem turn_inj {b b' : Fin nv} (h : T.edge v b) (h' : T.edge v b') (q : T.turn v b = T.turn v b') : b = b' := by
  rw [← (r.corner h).c.next, q, (r.corner h').c.next]
/-- the neighbour before `v` around `u` is the second neighbour of `v` -/
theorem lk_last : lk T u v ((T.nbr u).card - 1) = lk T v u 1 := by
  have d := r.degree u
  have e' := r.rev e
  have t := lk_tri r e 0
  have h : lk T v u 1 ∈ T.nbr u := mem_nbr.mpr t.uy
  rw [show T.nbr u = (range (T.nbr u).card).image (lk T u v) from (ringAt_image (T := Wide.flip T) (Wide.flip_regular r r.pure) e').symm] at h
  obtain ⟨k, hk, h⟩ := mem_image.mp h
  have hk := mem_range.mp hk
  have n : lk T u v (k + 1) = v := by rw [lk_succ, h]; exact t.b.next
  by_contra no
  have : k + 1 < (T.nbr u).card := by
    by_contra c
    have : k = (T.nbr u).card - 1 := by omega
    exact no (by rw [← this, h])
  have := lk_inj r e' this (by omega) (j := 0) n
  omega
/-- the first neighbour after `v` around the next vertex -/
theorem lk_one : lk T (T.turn v u) v 1 = u := by rw [lk_succ]; exact (r.corner e).c.next
end

theorem shift {d : ℕ} (F : ℕ → ℝ) (h : F d = F 0) : ∑ i ∈ range d, F (i + 1) = ∑ i ∈ range d, F i := by
  have a := sum_range_succ F d
  have b := sum_range_succ' F d
  linarith

theorem split (f h : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range (n + 1), (f i + h i) = ∑ i ∈ range n, (f i + h (i + 1)) + f n + h 0 := by
  rw [sum_add_distrib, sum_add_distrib, sum_range_succ, sum_range_succ' h]; ring

variable {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {S q b e an : ℤ} {lo : Fin nv → ℝ} {Y : Fin nv → V} (H : Hyp T c0 Y R g q e lo)

local notation "P" => cost T c0 R g S q b e an lo
local notation "ρ" => rho c0 R g q
local notation "Ω" x:max u:max => oo R g x u + oo R g u x
local notation "κ" => kap T R g an lo
local notation "tau" => 2 * (2 ^ 16 * Real.pi)

/-- the constant that a low marked vertex of degree `d` gives -/
def lw (e an : ℤ) (l : ℝ) (d : ℕ) : ℝ := e * (l * (2 * (2 ^ 16 * Real.pi) - an * d))

include H
/-! ### One star -/
theorem Hyp.L_ge (v : Fin nv) {m : ℤ} {E : Ed} (h1 : 0 ≤ E.1) (h2 : 0 ≤ E.2.1) {M : ℤ}
    (h : FB c0 e an (sd (m - 2 * S) E) (sd (0 - 2 * S) (0, q, 0)) (sd (m - 2 * S) E.rev) false true true M) :
    m * tau - lw e an (lo v) (T.nbr v).card - (T.nbr v).card * (b + M) ≤ st T P v := by
  have r := H.r
  have a : ∀ x ∈ T.nbr v, ρ m E v x + ρ m E.rev (T.turn v x) v - e * κ v x - (b + M) ≤ P v x := fun x hx => by
    have t := r.corner (mem_nbr.mp hx)
    have := H.face_ge (b := b) (an := an) t h
    have := H.rho_free t.uy
    simp only [if_true, if_false, mul_zero, sub_zero, Bool.false_eq_true] at *
    linarith
  have s := sum_le_sum a
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at s
  rw [H.kap_sum, nbr_next r v fun x => ρ m E.rev x v, ← sum_add_distrib] at s
  have p : m * tau ≤ ∑ x ∈ T.nbr v, (ρ m E v x + ρ m E.rev x v) := by
    rw [← H.ang v, mul_sum]
    exact sum_le_sum fun x hx => H.rho_pair (mem_nbr.mp hx) h1 h2
  unfold st lw; linarith

/-! ### Two adjacent stars -/
/-- the faces of a star without two adjacent ones: `U k` the edge to the neighbour `k`, `M k` the bound of the face between `k` and `k + 1` -/
theorem Hyp.fan {v u : Fin nv} (k0 : T.edge v u) {m : ℤ} {U : ℕ → Ed} {M : ℕ → ℤ} {a c : ℕ}
    (h : ∀ k, a ≤ k → k < a + c → FB c0 e an (sd (m - 2 * S) (U k)) (sd (0 - 2 * S) (0, q, 0)) (sd (m - 2 * S) (U (k + 1)).rev) false true true (M k)) :
    ∑ k ∈ range c, (ρ m (U (a + k)) v (lk T v u (a + k)) + ρ m (U (a + k + 1)).rev (lk T v u (a + k + 1)) v - e * κ v (lk T v u (a + k)) - (b + M (a + k)))
      ≤ ∑ k ∈ range c, P v (lk T v u (a + k)) := by
  refine sum_le_sum fun k hk => ?_
  have hk := mem_range.mp hk
  have t := lk_tri H.r k0 (a + k)
  have := H.face_ge (b := b) (an := an) t (h (a + k) (by omega) (by omega))
  have := H.rho_free t.uy
  simp only [if_true, if_false, mul_zero, sub_zero, Bool.false_eq_true] at *
  linarith

/-- all edges at `v` except the one to `u`, with the corners -/
theorem Hyp.round {v u : Fin nv} (k0 : T.edge v u) {n : ℕ} (hd : (T.nbr v).card = n + 2) {m : ℤ} {U : ℕ → Ed} (hU : ∀ k, 1 ≤ k → k < n + 2 → 0 ≤ (U k).1 ∧ 0 ≤ (U k).2.1) :
    m * (tau - Ω v u) - lw e an (lo v) (n + 2) ≤
      ∑ k ∈ range n, (ρ m (U (1 + k)) v (lk T v u (1 + k)) + ρ m (U (1 + k + 1)).rev (lk T v u (1 + k + 1)) v - e * κ v (lk T v u (1 + k)))
        + ρ m (U (n + 1)) v (lk T v u (n + 1)) + ρ m (U 1).rev (lk T v u 1) v - e * κ v (lk T v u (n + 1)) - e * κ v u := by
  have a1 := H.ang v
  have a2 := H.kap_sum (an := an) v
  rw [sum_lk H.r k0, hd] at a1 a2
  rw [sum_range_succ'] at a1
  rw [sum_range_succ', sum_range_succ] at a2
  have p : ∑ i ∈ range (n + 1), (m : ℝ) * (Ω v (lk T v u (i + 1))) ≤ ∑ i ∈ range (n + 1), (ρ m (U (i + 1)) v (lk T v u (i + 1)) + ρ m (U (i + 1)).rev (lk T v u (i + 1)) v) :=
    sum_le_sum fun i hi => H.rho_pair (lk_edge H.r k0 _) (hU _ (by omega) (by have := mem_range.mp hi; omega)).1 (hU _ (by omega) (by have := mem_range.mp hi; omega)).2
  rw [← mul_sum, split (fun i => ρ m (U (i + 1)) v (lk T v u (i + 1))) (fun i => ρ m (U (i + 1)).rev (lk T v u (i + 1)) v)] at p
  simp only [Nat.add_comm 1]
  rw [sum_sub_distrib, ← mul_sum]
  unfold lw
  rw [← a2]
  simp only [lk_zero, zero_add] at a1 p ⊢
  rw [← a1, add_sub_cancel_right]
  linarith

/-- **Two adjacent stars.** `V k`, `U k`: the edges at `v`, `x`, from the other centre on -/
theorem Hyp.D_ge {v x : Fin nv} (k0 : T.edge v x) {n k : ℕ} (hv : (T.nbr v).card = n + 2) (hx : (T.nbr x).card = k + 2) {m0 m1 : ℤ} {E : Ed} {V U : ℕ → Ed} {M0 M1 : ℤ} {MV MU : ℕ → ℤ}
    (hE : 0 ≤ E.1 ∧ 0 ≤ E.2.1) (hV : ∀ i, 1 ≤ i → i < n + 2 → 0 ≤ (V i).1 ∧ 0 ≤ (V i).2.1) (hU : ∀ i, 1 ≤ i → i < k + 2 → 0 ≤ (U i).1 ∧ 0 ≤ (U i).2.1)
    (f0 : FB c0 e an (sd (m1 - 2 * S) (U (k + 1))) (sd (m0 - 2 * S) (V 1).rev) (sd (m0 + m1 - 2 * S) E) false true false M0)
    (f1 : FB c0 e an (sd (m0 - 2 * S) (V (n + 1))) (sd (m1 - 2 * S) (U 1).rev) (sd (m0 + m1 - 2 * S) E.rev) false true false M1)
    (fV : ∀ i, 1 ≤ i → i < 1 + n → FB c0 e an (sd (m0 - 2 * S) (V i)) (sd (0 - 2 * S) (0, q, 0)) (sd (m0 - 2 * S) (V (i + 1)).rev) false true true (MV i))
    (fU : ∀ i, 1 ≤ i → i < 1 + k → FB c0 e an (sd (m1 - 2 * S) (U i)) (sd (0 - 2 * S) (0, q, 0)) (sd (m1 - 2 * S) (U (i + 1)).rev) false true true (MU i)) :
    (m0 + m1) * tau - lw e an (lo v) (n + 2) - lw e an (lo x) (k + 2) - (b + M0) - (b + M1) - ∑ i ∈ range n, ((b : ℝ) + MV (1 + i)) - ∑ i ∈ range k, ((b : ℝ) + MU (1 + i)) ≤ Ds T P v x := by
  have r := H.r
  have k1 := r.rev k0
  have a := H.fan (b := b) (an := an) k0 fV
  have c := H.fan (b := b) (an := an) k1 fU
  have s1 : st T P v = P v x + ∑ i ∈ range n, P v (lk T v x (1 + i)) + P v (lk T v x (n + 1)) := by
    unfold st; rw [sum_lk r k0, hv, sum_range_succ, sum_range_succ']; simp only [Nat.add_comm 1, lk_zero]; ring
  have s2 : st T P x = P x v + ∑ i ∈ range k, P x (lk T x v (1 + i)) + P x (lk T x v (k + 1)) := by
    unfold st; rw [sum_lk r k1, hx, sum_range_succ, sum_range_succ']; simp only [Nat.add_comm 1, lk_zero]; ring
  have l1 : lk T v x (n + 1) = lk T x v 1 := by have := lk_last r k1; rwa [hv] at this
  have l2 : lk T x v (k + 1) = lk T v x 1 := by have := lk_last r k0; rwa [hx] at this
  have l3 : lk T v x (n + 1 + 1) = x := by have := lk_card0 r k0; rwa [hv] at this
  have l4 : lk T x v (k + 1 + 1) = v := by have := lk_card0 r k1; rwa [hx] at this
  have t1 := lk_tri r k0 (n + 1)
  have t2 := lk_tri r k1 (k + 1)
  rw [l3] at t1; rw [l4] at t2
  have g1 := H.face_ge (b := b) (an := an) t1 f1
  have g0 := H.face_ge (b := b) (an := an) t2 f0
  have p := H.rho_pair k0 (m := m0 + m1) hE.1 hE.2
  have q1 := H.round (an := an) k0 hv (m := m0) hV
  have q2 := H.round (an := an) k1 hx (m := m1) hU
  simp only [if_true, if_false, mul_zero, sub_zero, Bool.false_eq_true] at g0 g1
  rw [sum_sub_distrib] at a c
  unfold Ds
  rw [s1, s2]
  rw [← l1] at q2
  rw [← l2] at q1
  push_cast at p ⊢
  linarith

/-! ### A star with its second ring -/
omit H in
theorem st_rev {p : Fin nv → Fin nv → ℝ} (r : T.Regular) (c : ∀ x u, T.edge x u → p u (T.turn x u) = p x u) (v : Fin nv) : ∑ x ∈ T.nbr v, p x v = st T p v := by
  rw [← nbr_next r v fun x => p x v]
  exact sum_congr rfl fun x hx => by
    have e := mem_nbr.mp hx
    show p (T.turn v x) v = p v x
    have := c _ _ (r.corner e).uy
    rw [(r.corner e).b.next] at this
    rw [this, c _ _ e]

omit H in
/-- the cost of a star with its second ring as a sum over the faces -/
theorem Rs_sum {p : Fin nv → Fin nv → ℝ} (r : T.Regular) (c : ∀ x u, T.edge x u → p u (T.turn x u) = p x u) {v u : Fin nv} (k0 : T.edge v u) {n : ℕ → ℕ}
    (hn : ∀ i, (T.nbr (lk T v u i)).card = n i + 4) : Rs T p v = ∑ i ∈ range (T.nbr v).card, (p v (lk T v u i) + p (lk T v u (i + 1)) (lk T v u i)
      + ∑ j ∈ range (n i), p (lk T v u i) (lk T (lk T v u i) v (2 + j))) := by
  have key (i : ℕ) : st T p (lk T v u i) = p (lk T v u i) v + p (lk T v u i) (lk T (lk T v u i) v 1) + ∑ j ∈ range (n i), p (lk T v u i) (lk T (lk T v u i) v (2 + j))
      + p (lk T v u (i + 1)) (lk T v u i) + p v (lk T v u i) := by
    have e := lk_edge r k0 i
    have e' := r.rev e
    have t := lk_tri r e' (n i + 2)
    have l : lk T (lk T v u i) v (n i + 2 + 1) = lk T v u (i + 1) := by
      have l := lk_last r e
      rw [hn i, show n i + 4 - 1 = n i + 2 + 1 by omega] at l
      rw [l, lk_succ, lk_zero, ← lk_succ]
    have a1 : p (lk T v u i) (lk T (lk T v u i) v (n i + 2 + 1)) = p v (lk T v u i) := by rw [l, lk_succ]; exact c _ _ e
    have a2 : p (lk T v u i) (lk T (lk T v u i) v (n i + 2)) = p (lk T v u (i + 1)) (lk T v u i) := by
      rw [l] at t
      have := c _ _ t.yx
      rw [t.c.next] at this
      exact this
    unfold st
    rw [sum_lk r e', hn i, show n i + 4 = n i + 2 + 1 + 1 by ring, sum_range_succ, a1, sum_range_succ, a2, sum_range_succ', sum_range_succ', lk_zero]
    rw [sum_congr rfl fun j _ => by rw [show j + 1 + 1 = 2 + j by ring]]
    ring
  have s := shift (d := (T.nbr v).card) (fun i => p (lk T v u i) (lk T (lk T v u i) v 1)) (by rw [lk_card0 r k0]; rfl)
  have w : ∀ i, p (lk T v u (i + 1)) (lk T (lk T v u (i + 1)) v 1) = p (lk T v u (i + 1)) (lk T v u i) := fun i => by
    have := lk_one r (lk_edge r k0 i)
    rw [← lk_succ] at this; rw [this]
  simp only [w] at s
  have a := st_rev r c v
  rw [sum_lk r k0] at a
  unfold Rs
  rw [sum_lk r k0, ← a]
  simp only [key, ← lk_succ, sum_add_distrib, sum_sub_distrib]
  rw [s]; ring

/-- the edges at a neighbour of the centre, with the corners; the three edges to the centre and to the two next neighbours are missing -/
theorem Hyp.round3 {v u : Fin nv} (k0 : T.edge v u) {n : ℕ} (hd : (T.nbr v).card = n + 4) {m : ℤ} {U : ℕ → Ed} (hU : ∀ k, k < n + 1 → 0 ≤ (U k).1 ∧ 0 ≤ (U k).2.1) :
    m * (tau - Ω v u - Ω v (lk T v u 1) - Ω v (lk T v u (n + 3))) - lw e an (lo v) (n + 4) ≤
      ∑ k ∈ range n, (ρ m (U k) v (lk T v u (2 + k)) + ρ m (U (k + 1)).rev (lk T v u (2 + k + 1)) v - e * κ v (lk T v u (2 + k)))
        + ρ m (U n) v (lk T v u (n + 2)) + ρ m (U 0).rev (lk T v u 2) v - e * κ v (lk T v u (n + 2)) - e * κ v (lk T v u (n + 3)) - e * κ v (lk T v u 1) - e * κ v u := by
  have a1 := H.ang v
  have a2 := H.kap_sum (an := an) v
  rw [sum_lk H.r k0, hd, sum_range_succ, sum_range_succ', sum_range_succ'] at a1 a2
  rw [sum_range_succ] at a2
  have p : ∑ i ∈ range (n + 1), (m : ℝ) * (Ω v (lk T v u (i + 1 + 1))) ≤ ∑ i ∈ range (n + 1), (ρ m (U i) v (lk T v u (i + 1 + 1)) + ρ m (U i).rev (lk T v u (i + 1 + 1)) v) :=
    sum_le_sum fun i hi => H.rho_pair (lk_edge H.r k0 _) (hU _ (mem_range.mp hi)).1 (hU _ (mem_range.mp hi)).2
  rw [← mul_sum, split (fun i => ρ m (U i) v (lk T v u (i + 1 + 1))) (fun i => ρ m (U i).rev (lk T v u (i + 1 + 1)) v)] at p
  have c2 (k : ℕ) : 2 + k = k + 1 + 1 := by ring
  simp only [c2]
  rw [sum_sub_distrib, ← mul_sum]
  unfold lw
  rw [← a2]
  simp only [lk_zero, zero_add] at a1 p ⊢
  rw [← a1]
  linarith

/-- **A star with its second ring.** `d` neighbours `x i` of degrees `n i + 4`; `W i` the edges from the centre, `Z i` between `x i` and `x (i + 1)`, `U i j` the other edges at `x i`;
`MC i` the bound of the face at the centre, `MO i` of the face opposite to the centre, `MF i j` of the faces that touch only `x i`. -/
theorem Hyp.R_ge {v u : Fin nv} (k0 : T.edge v u) {d : ℕ} (hd : (T.nbr v).card = d) {n : ℕ → ℕ} (hn : ∀ i, (T.nbr (lk T v u i)).card = n i + 4)
    {m0 : ℤ} {m : ℕ → ℤ} {W Z : ℕ → Ed} {U : ℕ → ℕ → Ed} {MC MO : ℕ → ℤ} {MF : ℕ → ℕ → ℤ} (pm : m d = m 0) (pW : W d = W 0) (pU : U d = U 0)
    (hW : ∀ i < d, 0 ≤ (W i).1 ∧ 0 ≤ (W i).2.1) (hZ : ∀ i < d, 0 ≤ (Z i).1 ∧ 0 ≤ (Z i).2.1) (hU : ∀ i < d, ∀ k, k < n i + 1 → 0 ≤ (U i k).1 ∧ 0 ≤ (U i k).2.1)
    (fC : ∀ i < d, FB c0 e an (sd (m0 + m i - 2 * S) (W i)) (sd (m i + m (i + 1) - 2 * S) (Z i)) (sd (m0 + m (i + 1) - 2 * S) (W (i + 1)).rev) false false false (MC i))
    (fO : ∀ i < d, FB c0 e an (sd (m i + m (i + 1) - 2 * S) (Z i).rev) (sd (m i - 2 * S) (U i (n i))) (sd (m (i + 1) - 2 * S) (U (i + 1) 0).rev) false false true (MO i))
    (fF : ∀ i < d, ∀ j < n i, FB c0 e an (sd (m i - 2 * S) (U i j)) (sd (0 - 2 * S) (0, q, 0)) (sd (m i - 2 * S) (U i (j + 1)).rev) false true true (MF i j)) :
    (m0 + ∑ i ∈ range d, (m i : ℝ)) * tau - lw e an (lo v) d - ∑ i ∈ range d, lw e an (lo (lk T v u i)) (n i + 4)
      - ∑ i ∈ range d, ((b + MC i) + (b + MO i) + ∑ j ∈ range (n i), ((b : ℝ) + MF i j)) ≤ Rs T P v := by
  have r := H.r
  have rot : ∀ x u, T.edge x u → P u (T.turn x u) = P x u := fun x u h => by unfold cost; rw [(r.corner h).b.next]; ring
  let x := lk T v u
  let c := fun i => lk T (x i) v
  have xe (i : ℕ) : T.edge v (x i) := lk_edge r k0 i
  -- the part of the face sum with the index `i` and the part with the index `i + 1`
  let A : ℕ → ℝ := fun i => ρ (m0 + m i) (W i) v (x i) + ∑ j ∈ range (n i), (ρ (m i) (U i j) (x i) (c i (2 + j)) + ρ (m i) (U i (j + 1)).rev (c i (2 + j + 1)) (x i) - e * κ (x i) (c i (2 + j)))
    + ρ (m i) (U i (n i)) (x i) (c i (n i + 2)) - e * κ v (x i) - e * κ (x i) (c i (n i + 2)) - e * κ (x i) (c i (n i + 3)) + m i * (Ω (x i) (c i (n i + 3)))
  let C : ℕ → ℝ := fun i => ρ (m0 + m i) (W i).rev (x i) v + ρ (m i) (U i 0).rev (c i 2) (x i) - e * κ (x i) (c i 1) - e * κ (x i) v + m i * (Ω (x i) (c i 1))
  have xd : x d = x 0 := by show lk T v u d = u; rw [← hd]; exact lk_card0 r k0
  have Cd : C d = C 0 := by simp only [C, c]; rw [xd, pm, pW, pU]
  have step : ∀ i ∈ range d, A i + C (i + 1) - ((b + MC i) + (b + MO i) + ∑ j ∈ range (n i), ((b : ℝ) + MF i j))
      ≤ P v (x i) + P (x (i + 1)) (x i) + ∑ j ∈ range (n i), P (x i) (c i (2 + j)) := by
    intro i hi
    have hi := mem_range.mp hi
    have e' := r.rev (xe i)
    have last : c i (n i + 3) = x (i + 1) := by
      have := lk_last r (xe i)
      rw [hn i, lk_succ, lk_zero, show n i + 4 - 1 = n i + 3 by omega, ← lk_succ] at this
      exact this
    have one : c (i + 1) 1 = x i := by
      have := lk_one r (xe i)
      rw [show T.turn v (x i) = x (i + 1) from (lk_succ i).symm] at this; exact this
    have tO : T.Tri (x (i + 1)) (x i) (c i (n i + 2)) := by
      have := lk_tri r e' (n i + 2)
      rw [show lk T (x i) v (n i + 2 + 1) = x (i + 1) from last] at this
      exact this.rot.rot
    have two : c (i + 1) 2 = c i (n i + 2) := by
      show lk T (x (i + 1)) v (1 + 1) = _
      rw [lk_succ, show lk T (x (i + 1)) v 1 = x i from one]; exact tO.a.next
    have g1 := H.face_ge (b := b) (an := an) (lk_tri r k0 i) (fC i hi)
    have g2 := H.face_ge (b := b) (an := an) tO (w0 := m i + m (i + 1)) (w1 := m i) (w2 := m (i + 1)) (fO i hi)
    have g3 := H.fan (b := b) (an := an) e' (m := m i) (U := fun k => U i (k - 2)) (M := fun k => MF i (k - 2)) (a := 2) (c := n i) fun k k1 k2 => by
      have := fF i hi (k - 2) (by omega)
      rwa [show k - 2 + 1 = k + 1 - 2 by omega] at this
    have z := H.rho_pair (lk_tri r k0 i).uy (m := m i + m (i + 1)) (hZ i hi).1 (hZ i hi).2
    simp only [if_true, if_false, mul_zero, sub_zero, Bool.false_eq_true, Nat.add_sub_cancel_left, show ∀ k, 2 + k + 1 - 2 = k + 1 from fun k => by omega] at g1 g2 g3
    rw [sum_sub_distrib] at g3
    simp only [A, C]
    rw [last, one, two]
    simp only [x, c] at g1 g2 g3 z ⊢
    push_cast at z ⊢
    linarith
  have fin : ∀ i ∈ range d, m0 * (Ω v (x i)) + m i * tau - lw e an (lo (x i)) (n i + 4) - e * κ v (x i) ≤ A i + C i := by
    intro i hi
    have hi := mem_range.mp hi
    have s := H.rho_pair (xe i) (m := m0 + m i) (hW i hi).1 (hW i hi).2
    have t := H.round3 (an := an) (r.rev (xe i)) (hn i) (m := m i) (hU i hi)
    simp only [A, C]
    simp only [c]
    push_cast at s
    linarith
  have s1 := sum_le_sum step
  have s2 := sum_le_sum fin
  rw [sum_sub_distrib, sum_add_distrib, shift C Cd, ← sum_add_distrib] at s1
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul] at s2
  have a1 := H.ang v
  have a2 := H.kap_sum (an := an) v
  rw [sum_lk r k0, hd] at a1 a2
  rw [Rs_sum r rot k0 hn, hd]
  refine le_trans ?_ s1
  rw [← sum_add_distrib, a1, a2] at s2
  simp only [sum_add_distrib] at s2 ⊢
  unfold lw at s2 ⊢
  simp only [x] at s2
  linarith

end Tammes.Star
