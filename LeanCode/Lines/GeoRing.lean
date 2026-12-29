import Lines.GeoPath
import Tammes.DegCase
import Tammes.DegHub

/-! # The price of a ring of edges

`Ring T C`: every label of `C` has exactly two neighbours in `C`, and no tile has its three vertices in `C`; for example the cycle `x_0, ..., x_(k-1), τ x_0, ..., τ x_(k-1)` of a shortest antipodal
path. Tiles with two vertices in `C` are marked. `ring_le`: the sum over the vertices with weights `w`, corner prices `p` (`r` at the four marked corners of a label of `C`), convexity `n x + q x²`
by labels, and `L x` on the edges of the ring. `no_ring`: the inequalities between integers that exclude a ring with a given sum of the lengths. -/

namespace Lines
open Tammes Hull27 Hull27.Atlas
/-- weights, prices of the corners, prices of the marked corners, convexity, the multiplier of the ring -/
structure RingData where
  w : ℕ → ℤ
  p : ℕ → ℤ
  r : ℕ → ℤ
  n : ℕ → ℕ → ℤ
  q : ℕ → ℕ → ℤ
  L : ℤ

namespace RingData
/-- the star of a vertex outside the ring, and on the ring, in units of `2⁻¹⁶ 10⁻⁶` -/
def st0 (D : RingData) (lam : ℤ) (l d : ℕ) : ℤ := D.w l * piHi + (-(d * D.p l) + lam * (6 - d)) * 10 ^ 6
def st1 (D : RingData) (lam : ℤ) (l d : ℕ) : ℤ := D.w l * piHi + (-((d - 4) * D.p l + 4 * D.r l) + lam * (6 - d)) * 10 ^ 6

/-- the inequalities between integers: degrees `lo` to `hi`, labels `l0 d` outside the ring and `l1 d` on it, `c` labels on the ring, `E` the sum of the coordinates of its darts -/
def Num (D : RingData) (N lo hi c : ℕ) (L0 L1 : List ℕ) (l0 l1 : ℕ → ℕ) (lam m0 m1 E : ℤ) : Prop :=
  0 ≤ D.L ∧ (∀ d ≤ hi, lo ≤ d → l0 d ∈ L0 ∧ D.w (l0 d) ≤ 0 ∧ m0 * 10 ^ 6 ≤ D.st0 lam (l0 d) d) ∧
    (∀ d ≤ hi, lo ≤ d → 4 ≤ d → l1 d ∈ L1 ∧ D.w (l1 d) ≤ 0 ∧ m1 * 10 ^ 6 ≤ D.st1 lam (l1 d) d) ∧
    12 * lam * 10 ^ 6 < ((N - c) * m0 + c * m1) * 10 ^ 6 + D.L * E
set_option synthInstance.maxSize 2000 in
instance (D : RingData) (N lo hi c : ℕ) (L0 L1 : List ℕ) (l0 l1 : ℕ → ℕ) (lam m0 m1 E : ℤ) : Decidable (D.Num N lo hi c L0 L1 l0 l1 lam m0 m1 E) := by unfold Num; infer_instance

end RingData
end Lines

noncomputable section
namespace Lines
open Finset Tammes Hull27 Hull27.Atlas
open scoped Classical RealInnerProductSpace
variable {n N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

structure Ring (T : Atlas N) (C : Finset (Fin N)) : Prop where
  two : ∀ x ∈ C, ∑ u ∈ T.nbr x, (if u ∈ C then 1 else 0 : ℕ) = 2
  no : ∀ x u y, T.Tri x u y → x ∈ C → u ∈ C → y ∉ C

namespace RingData
variable (D : RingData)
def sd (i j : ℕ) : ℤ × ℤ × ℤ × ℤ := (D.w i + D.w j, D.n i j, D.q i j, 0)
def ordRow (i j k : ℕ) : CertK.Row := (D.sd i j, D.sd j k, D.sd k i, D.p i + D.p j + D.p k)
/-- a tile with the marked edge `i j` -/
def edgRow (i j k : ℕ) : CertK.Row := ((D.w i + D.w j, D.n i j, D.q i j, D.L), D.sd j k, D.sd k i, D.r i + D.r j + D.p k)

structure Sym : Prop where
  n : ∀ i j, D.n i j = D.n j i
  q : ∀ i j, D.q i j = D.q j i
  n0 : ∀ i j, 0 ≤ D.n i j
  q0 : ∀ i j, 0 ≤ D.q i j

variable {D}

/-- the coordinate of an edge -/
theorem x_eq (M : Metric T c0 Y R g) {x u : Fin N} (e : T.edge x u) : xs c0 (R x u) (g x u) = (c0 - ⟪Y x, Y u⟫) / (1 - c0) := by
  unfold xs; rw [M.prd_eq e]

theorem count4 (r : T.Regular) {C : Finset (Fin N)} (K : Ring T C) {x : Fin N} (hx : x ∈ C) (a b : ℝ) :
    ∑ u ∈ T.nbr x, (if u ∈ C ∨ T.turn x u ∈ C then a else b) = 4 * a + ((T.nbr x).card - 4) * b := by
  have t : ∀ f : Fin N → ℝ, ∑ u ∈ T.nbr x, f (T.turn x u) = ∑ u ∈ T.nbr x, f u := fun f => by
    rw [← r.sum_turn x fun u => f (T.turn x u)]
    refine sum_congr rfl fun u hu => ?_
    rw [(r.corner (r.rev (mem_nbr.mp hu))).b.next]
  have two : ∑ u ∈ T.nbr x, (if u ∈ C then (1 : ℝ) else 0) = 2 := by
    have := K.two x hx
    have h := congrArg (Nat.cast : ℕ → ℝ) this
    push_cast at h; exact h
  have two' := (t fun u => if u ∈ C then (1 : ℝ) else 0).trans two
  have e : ∀ u ∈ T.nbr x, (if u ∈ C ∨ T.turn x u ∈ C then a else b) = b + (a - b) * ((if u ∈ C then (1 : ℝ) else 0) + if T.turn x u ∈ C then (1 : ℝ) else 0) := fun u hu => by
    by_cases h : u ∈ C
    · have := K.no _ _ _ (r.corner (mem_nbr.mp hu)) hx h
      simp [h, this]
    · by_cases k : T.turn x u ∈ C <;> simp [h, k]
  rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, sum_add_distrib, two, two', sum_const, nsmul_eq_mul]
  ring

/-- **The sum over the vertices** with a marked ring -/
theorem ring_le (D : RingData) (S : D.Sym) (H : IsHull T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) {C : Finset (Fin N)} (K : Ring T C) (l : Fin N → ℕ)
    (ord : ∀ x u y, T.Tri x u y → ¬ (x ∈ C ∧ u ∈ C) → ¬ (u ∈ C ∧ y ∈ C) → ¬ (y ∈ C ∧ x ∈ C) → Holds c0 (D.ordRow (l x) (l u) (l y)))
    (edg : ∀ x u y, T.Tri x u y → x ∈ C → u ∈ C → Holds c0 (D.edgRow (l x) (l u) (l y))) :
    ∑ v, (2 * Real.pi * (D.w (l v) : ℝ) - if v ∈ C then 4 * ((D.r (l v) : ℝ) / 2 ^ 16) + ((T.nbr v).card - 4) * ((D.p (l v) : ℝ) / 2 ^ 16) else (T.nbr v).card * ((D.p (l v) : ℝ) / 2 ^ 16))
      + D.L * ∑ x ∈ C, ∑ u ∈ T.nbr x, (if u ∈ C then (c0 - ⟪Y x, Y u⟫) / (1 - c0) else 0) ≤ 0 := by
  have r := H.sphere.toRegular
  have M := H.toMetric
  have cv : (0 : ℝ) < 1 - c0 := by linarith
  let X : Fin N → Fin N → ℝ := fun x u => xs c0 (R x u) (g x u)
  have xe {x u} (e : T.edge x u) : 0 ≤ X x u := by
    have := s.2 _ _ (r.ne e)
    rw [M.prd_eq e] at this
    exact div_nonneg (by linarith) cv.le
  have xr {x u} (e : T.edge x u) : X u x = X x u := by simp only [X, xs, M.prd_rev r e]
  let pr : Fin N → Fin N → ℝ := fun x u => (if x ∈ C ∧ (u ∈ C ∨ T.turn x u ∈ C) then (D.r (l x) : ℝ) / 2 ^ 16 else (D.p (l x) : ℝ) / 2 ^ 16) - if x ∈ C ∧ u ∈ C then D.L * X x u else 0
  let ph : Fin N → Fin N → ℝ → ℝ := fun x u R' => phi (D.w (l x) + D.w (l u)) ((D.n (l x) (l u) * X x u + D.q (l x) (l u) * X x u ^ 2) / 2) 0 R' (g x u)
  have a := M.prices r (fun v => (D.w (l v) : ℝ)) (fun x u => (D.n (l x) (l u) * X x u + D.q (l x) (l u) * X x u ^ 2) / 2) (fun _ _ => 0) pr
    (fun x u e => by
      have a := xe e
      have b : (0 : ℝ) ≤ D.n (l x) (l u) := by exact_mod_cast S.n0 _ _
      have c : (0 : ℝ) ≤ D.q (l x) (l u) := by exact_mod_cast S.q0 _ _
      positivity)
    (fun x u e => by simp only [xr e, S.n (l u), S.q (l u)]) (fun _ _ _ => by simp) (by
      -- a tile whose first edge is marked
      have first : ∀ x u y, T.Tri x u y → x ∈ C → u ∈ C → ph x u (R x u) + ph u y (R x u) + ph y x (R x u) ≤ pr x u + pr u y + pr y x := by
        intro x u y t hx hu
        have hy := K.no x u y t hx hu
        have tl := edg x u y t hx hu _ _ _ _ (M.tile r s t)
        have e1 := M.R_tri t
        have e2 := (M.R_tri t.rot).trans e1
        unfold RingData.edgRow RingData.sd at tl
        rw [side_eq, side_eq, side_eq] at tl
        simp only [ph, pr, X, t.a.next, t.b.next, t.c.next, hx, hu, hy, e1, e2, true_and, or_true, false_and, and_false, or_false, if_true, if_false]
        unfold phi at tl ⊢
        push_cast at tl ⊢
        simp only [zero_mul] at tl
        linarith
      intro x u y t
      show ph x u (R x u) + ph u y (R x u) + ph y x (R x u) ≤ pr x u + pr u y + pr y x
      have e1 := M.R_tri t
      have e2 := (M.R_tri t.rot).trans e1
      by_cases h1 : x ∈ C ∧ u ∈ C
      · exact first x u y t h1.1 h1.2
      by_cases h2 : u ∈ C ∧ y ∈ C
      · have := first u y x t.rot h2.1 h2.2; rw [e1] at this; linarith
      by_cases h3 : y ∈ C ∧ x ∈ C
      · have := first y x u t.rot.rot h3.1 h3.2; rw [e2] at this; linarith
      have tl := ord x u y t h1 h2 h3 _ _ _ _ (M.tile r s t)
      have k1 : ¬ (x ∈ C ∧ (u ∈ C ∨ y ∈ C)) := by tauto
      have k2 : ¬ (u ∈ C ∧ (y ∈ C ∨ x ∈ C)) := by tauto
      have k3 : ¬ (y ∈ C ∧ (x ∈ C ∨ u ∈ C)) := by tauto
      unfold RingData.ordRow RingData.sd at tl
      rw [side_eq, side_eq, side_eq] at tl
      simp only [ph, pr, X, t.a.next, t.b.next, t.c.next, h1, h2, h3, k1, k2, k3, e1, e2, if_false]
      unfold phi at tl ⊢
      push_cast at tl ⊢
      simp only [zero_mul] at tl
      linarith)
  -- the sum over the neighbours
  have b : ∀ v, ∑ u ∈ T.nbr v, pr v u = (if v ∈ C then 4 * ((D.r (l v) : ℝ) / 2 ^ 16) + ((T.nbr v).card - 4) * ((D.p (l v) : ℝ) / 2 ^ 16) else (T.nbr v).card * ((D.p (l v) : ℝ) / 2 ^ 16))
      - if v ∈ C then D.L * ∑ u ∈ T.nbr v, (if u ∈ C then (c0 - ⟪Y v, Y u⟫) / (1 - c0) else 0) else 0 := fun v => by
    by_cases hv : v ∈ C
    · simp only [pr, hv, true_and, if_true, sum_sub_distrib]
      rw [count4 r K hv, mul_sum]
      congr 1
      refine sum_congr rfl fun u hu => ?_
      by_cases h : u ∈ C
      · simp only [h, if_true]; rw [← x_eq M (mem_nbr.mp hu)]
      · simp only [h, if_false, mul_zero]
    · simp only [pr, hv, false_and, if_false, sub_zero, sum_const, nsmul_eq_mul]
  simp only [b] at a
  rw [mul_sum, ← sum_ite_mem_eq C]
  refine le_trans (le_of_eq ?_) a
  rw [← sum_add_distrib]
  exact sum_congr rfl fun v _ => by ring

/-! ## The numbers -/

/-- weights and prices from lists, `n`, `q` as upper triangular tables -/
def of (w p r : List ℤ) (n q : List (List ℕ)) (L : ℤ) : RingData where
  w i := w.getD i 0
  p i := p.getD i 0
  r i := r.getD i 0
  n i j := (((n.getD (min i j) []).getD (max i j) 0 : ℕ) : ℤ)
  q i j := (((q.getD (min i j) []).getD (max i j) 0 : ℕ) : ℤ)
  L := L
theorem of_sym (w p r : List ℤ) (n q : List (List ℕ)) (L : ℤ) : (of w p r n q L).Sym where
  n i j := by simp only [of, min_comm i j, max_comm i j]
  q i j := by simp only [of, min_comm i j, max_comm i j]
  n0 _ _ := Int.natCast_nonneg _
  q0 _ _ := Int.natCast_nonneg _

/-- the tiles: `L0` the labels outside the ring, `L1` those on the ring -/
def rows (D : RingData) (L0 L1 : List ℕ) : List CertK.Row :=
  (L0.flatMap fun i => L0.flatMap fun j => L0.filterMap fun k => if (Nat.ble i j && Nat.ble j k) = true then some (D.ordRow i j k) else none) ++
  ((L1.flatMap fun c => L0.flatMap fun j => L0.filterMap fun k => if Nat.ble j k = true then some (D.ordRow c j k) else none) ++
   L1.flatMap fun i => L1.flatMap fun j => if Nat.ble i j = true then L0.map fun k => D.edgRow i j k else [])

theorem sd_symm (S : D.Sym) (i j : ℕ) : D.sd i j = D.sd j i := by unfold sd; rw [S.n i j, S.q i j, add_comm (D.w i)]
theorem ord_rot {i j k : ℕ} (h : Holds c0 (D.ordRow i j k)) : Holds c0 (D.ordRow j k i) := by
  have := TileBound.rot' h
  unfold Holds ordRow at *; rwa [show D.p j + D.p k + D.p i = D.p i + D.p j + D.p k by ring]
theorem ord_swap (S : D.Sym) {i j k : ℕ} (h : Holds c0 (D.ordRow i j k)) : Holds c0 (D.ordRow k j i) := by
  have := TileBound.swap' h
  unfold Holds ordRow at *
  rw [sd_symm S k j, sd_symm S j i, sd_symm S i k, show D.p k + D.p j + D.p i = D.p i + D.p j + D.p k by ring]
  exact TileBound.rot' this
theorem edg_swap (S : D.Sym) {i j k : ℕ} (h : Holds c0 (D.edgRow i j k)) : Holds c0 (D.edgRow j i k) := by
  have := TileBound.swap' h
  unfold Holds edgRow at *
  rw [sd_symm S i k, sd_symm S k j, S.n j i, S.q j i, add_comm (D.w j), show D.r j + D.r i + D.p k = D.r i + D.r j + D.p k by ring]
  exact TileBound.rot' (TileBound.rot' this)

section
variable {L0 L1 : List ℕ} (S : D.Sym) (h : ∀ r ∈ D.rows L0 L1, Holds c0 r)
include S h

theorem ord0 {i j k : ℕ} (hi : i ∈ L0) (hj : j ∈ L0) (hk : k ∈ L0) : Holds c0 (D.ordRow i j k) := by
  let Q : ℕ → ℕ → ℕ → Prop := fun i j k => i ∈ L0 → j ∈ L0 → k ∈ L0 → Holds c0 (D.ordRow i j k)
  refine of_sorted3 (Q := Q) (fun i j k q a b c => ord_rot (q c a b)) (fun i j k q a b c => ord_swap S (q c b a)) (fun i j k ij jk a b c => ?_) i j k hi hj hk
  refine h _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, a, List.mem_flatMap.mpr ⟨j, b, List.mem_filterMap.mpr ⟨k, c, ?_⟩⟩⟩))
  rw [if_pos]; rw [Bool.and_eq_true]; exact ⟨Nat.ble_eq.mpr ij, Nat.ble_eq.mpr jk⟩

theorem ord1 {c j k : ℕ} (hc : c ∈ L1) (hj : j ∈ L0) (hk : k ∈ L0) : Holds c0 (D.ordRow c j k) := by
  have q : ∀ j ∈ L0, ∀ k ∈ L0, j ≤ k → Holds c0 (D.ordRow c j k) := fun j hj k hk jk =>
    h _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, List.mem_flatMap.mpr ⟨j, hj, List.mem_filterMap.mpr ⟨k, hk, by rw [if_pos (Nat.ble_eq.mpr jk)]⟩⟩⟩)))
  rcases le_total j k with a | a
  · exact q j hj k hk a
  · exact ord_rot (ord_rot (ord_swap S (q k hk j hj a)))

theorem edg1 {i j k : ℕ} (hi : i ∈ L1) (hj : j ∈ L1) (hk : k ∈ L0) : Holds c0 (D.edgRow i j k) := by
  have q : ∀ i ∈ L1, ∀ j ∈ L1, i ≤ j → Holds c0 (D.edgRow i j k) := fun i hi j hj ij =>
    h _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, List.mem_flatMap.mpr ⟨j, hj, by
      rw [if_pos (Nat.ble_eq.mpr ij)]; exact List.mem_map.mpr ⟨k, hk, rfl⟩⟩⟩)))
  rcases le_total i j with a | a
  · exact q i hi j hj a
  · exact edg_swap S (q j hj i hi a)

end

theorem star_le {w m Q : ℤ} (w0 : w ≤ 0) (h : m * 10 ^ 6 ≤ w * piHi + Q * 10 ^ 6) : (m : ℝ) / 2 ^ 16 ≤ 2 * Real.pi * w + (Q : ℝ) / 2 ^ 16 := by
  have a := two_pi_ge w0
  have h' : (m : ℝ) * 10 ^ 6 ≤ w * piHi + Q * 10 ^ 6 := by exact_mod_cast h
  have e := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h' (by norm_num : (0 : ℝ) ≤ 10 ^ 6)) (by norm_num : (0 : ℝ) ≤ 2 ^ 16)
  have e1 : (m : ℝ) * 10 ^ 6 / 10 ^ 6 / 2 ^ 16 = m / 2 ^ 16 := by ring
  have e2 : ((w : ℝ) * piHi + Q * 10 ^ 6) / 10 ^ 6 / 2 ^ 16 = w * piHi / 10 ^ 6 / 2 ^ 16 + Q / 2 ^ 16 := by ring
  rw [e1, e2] at e
  linarith

/-- **No ring** with the sum `E / (2¹⁶ 10⁶)` of the coordinates of its darts -/
theorem no_ring (D : RingData) (S : D.Sym) (h1 : c0 < 1) {L0 L1 : List ℕ} (h : ∀ r ∈ D.rows L0 L1, Holds c0 r) {lo hi c : ℕ} {l0 l1 : ℕ → ℕ} {lam m0 m1 E : ℤ}
    (num : D.Num N lo hi c L0 L1 l0 l1 lam m0 m1 E) (H : IsHull T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ hi)
    {C : Finset (Fin N)} (K : Ring T C) (hc : C.card = c)
    (sum : (E : ℝ) / 10 ^ 6 / 2 ^ 16 ≤ ∑ x ∈ C, ∑ u ∈ T.nbr x, (if u ∈ C then (c0 - ⟪Y x, Y u⟫) / (1 - c0) else 0)) : False := by
  obtain ⟨L0', low, ring, tot⟩ := num
  have r := H.sphere.toRegular
  have d4 : ∀ v ∈ C, 4 ≤ (T.nbr v).card := fun v hv => by
    have a := count4 r K hv 1 0
    have b : ∑ u ∈ T.nbr v, (if u ∈ C ∨ T.turn v u ∈ C then (1 : ℝ) else 0) ≤ ∑ _u ∈ T.nbr v, (1 : ℝ) := sum_le_sum fun u _ => by split_ifs <;> norm_num
    rw [a, sum_const, nsmul_eq_mul] at b
    have : (4 : ℝ) ≤ (T.nbr v).card := by linarith
    exact_mod_cast this
  let l : Fin N → ℕ := fun v => if v ∈ C then l1 (T.nbr v).card else l0 (T.nbr v).card
  have lC {v} (hv : v ∈ C) : l v ∈ L1 := by simp only [l, if_pos hv]; exact (ring _ (deg v).2 (deg v).1 (d4 v hv)).1
  have lO {v} (hv : v ∉ C) : l v ∈ L0 := by simp only [l, if_neg hv]; exact (low _ (deg v).2 (deg v).1).1
  have a := D.ring_le S H s h1 K l (fun x u y t n1 n2 n3 => by
      by_cases hx : x ∈ C
      · exact ord1 S h (lC hx) (lO fun k => n1 ⟨hx, k⟩) (lO fun k => n3 ⟨k, hx⟩)
      by_cases hu : u ∈ C
      · exact ord_rot (ord_rot (ord1 S h (lC hu) (lO fun k => n2 ⟨hu, k⟩) (lO hx)))
      by_cases hy : y ∈ C
      · exact ord_rot (ord1 S h (lC hy) (lO hx) (lO hu))
      exact ord0 S h (lO hx) (lO hu) (lO hy))
    fun x u y t hx hu => edg1 S h (lC hx) (lC hu) (lO (K.no x u y t hx hu))
  have le : ∀ v, (if v ∈ C then (m1 : ℝ) / 2 ^ 16 - (m0 : ℝ) / 2 ^ 16 else 0) + (m0 : ℝ) / 2 ^ 16 ≤ 2 * Real.pi * (D.w (l v) : ℝ)
      - (if v ∈ C then 4 * ((D.r (l v) : ℝ) / 2 ^ 16) + ((T.nbr v).card - 4) * ((D.p (l v) : ℝ) / 2 ^ 16) else (T.nbr v).card * ((D.p (l v) : ℝ) / 2 ^ 16))
      + (lam : ℝ) / 2 ^ 16 * (6 - (T.nbr v).card) := by
    intro v
    by_cases hv : v ∈ C
    · obtain ⟨-, w0, m⟩ := ring _ (deg v).2 (deg v).1 (d4 v hv)
      have k := star_le w0 m
      simp only [l, if_pos hv]
      push_cast at k ⊢
      refine le_trans (le_of_eq (by ring)) (k.trans (le_of_eq (by ring)))
    · obtain ⟨-, w0, m⟩ := low _ (deg v).2 (deg v).1
      have k := star_le w0 m
      simp only [l, if_neg hv]
      push_cast at k ⊢
      refine le_trans (le_of_eq (by ring)) (k.trans (le_of_eq (by ring)))
  have b := sum_le_sum fun v (_ : v ∈ univ) => le v
  have dg := H.darts
  have b' : ∑ v, (lam : ℝ) / 2 ^ 16 * (6 - ((T.nbr v).card : ℝ)) = 12 * ((lam : ℝ) / 2 ^ 16) := by
    rw [← mul_sum, sum_sub_distrib, dg]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [sum_add_distrib, sum_add_distrib, b', sum_ite_mem, univ_inter, sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, hc] at b
  have e := mul_le_mul_of_nonneg_left sum (show (0 : ℝ) ≤ D.L by exact_mod_cast L0')
  have t : (12 : ℝ) * lam * 10 ^ 6 < ((N - c) * m0 + c * m1) * 10 ^ 6 + D.L * E := by exact_mod_cast tot
  have t' := div_lt_div_of_pos_right (div_lt_div_of_pos_right t (by norm_num : (0 : ℝ) < 10 ^ 6)) (by norm_num : (0 : ℝ) < 2 ^ 16)
  have e1 : (12 : ℝ) * lam * 10 ^ 6 / 10 ^ 6 / 2 ^ 16 = 12 * ((lam : ℝ) / 2 ^ 16) := by ring
  have e2 : (((N : ℝ) - c) * m0 + c * m1) * 10 ^ 6 = (c * (m1 - m0) + N * m0) * 10 ^ 6 := by ring
  rw [e1, e2] at t'
  have e3 : ((c * ((m1 : ℝ) - m0) + N * m0) * 10 ^ 6 + D.L * E) / 10 ^ 6 / 2 ^ 16 = c * ((m1 : ℝ) / 2 ^ 16 - m0 / 2 ^ 16) + N * (m0 / 2 ^ 16) + D.L * (E / 10 ^ 6 / 2 ^ 16) := by ring
  rw [e3] at t'
  linarith

end RingData
end Lines
