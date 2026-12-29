import Tammes.CertRowK
import Tammes.CertRowLane
import Tammes.CertBlkOne
import Tammes.CertBlkK
import Tammes.MainTree

/-! # Soundness of the certificates as rows of packed fields

`Row.one_sound`: an accepted row (`Tammes/CertRowK.lean`) excludes its box. A face is reduced to `Blk.face_ok` of `Tammes/CertBlk.lean`: the four numbers and three signs of an edge
are written as one number `Eo` of the old format. -/

noncomputable section
namespace Tammes.CertK.Row
open FaceK (force and2)
open Blk (Sd Bk ins Good eW eb en eq bit ab sW sq sb co dir eid nth pos sideOK Ct)

/-! ### An edge as a number of the old format -/
/-- the edge at the place `p` -/
def Eo (C : Rw) (p : ℕ) : ℕ :=
  vW C.W p + 131072 * (vb C.b p + 16384 * ((if sg C.W p = true then 0 else 1) + 2 * ((if sg C.b p = true then 0 else 1) + 2 * ((if sg C.q p = true then 0 else 1)
    + 2 * (vb C.n p + 16384 * vb C.q p)))))
theorem and_mod17 (x : ℕ) : x &&& 131071 = x % 131072 := Nat.and_two_pow_sub_one_eq_mod x 17
theorem and_mod14 (x : ℕ) : x &&& 16383 = x % 16384 := Nat.and_two_pow_sub_one_eq_mod x 14
theorem and_mod15 (x : ℕ) : x &&& 32767 = x % 32768 := Nat.and_two_pow_sub_one_eq_mod x 15
theorem and_mod20 (x : ℕ) : x &&& 1048575 = x % 1048576 := Nat.and_two_pow_sub_one_eq_mod x 20
theorem and_mod35 (x : ℕ) : x &&& 34359738367 = x % 34359738368 := Nat.and_two_pow_sub_one_eq_mod x 35
theorem vW_lt (W i : ℕ) : vW W i < 131072 := by show _ &&& 131071 < _; rw [and_mod17]; exact Nat.mod_lt _ (by norm_num)
theorem vb_lt (W i : ℕ) : vb W i < 16384 := by show _ &&& 16383 < _; rw [and_mod14]; exact Nat.mod_lt _ (by norm_num)
theorem bit_iff (E i : ℕ) : bit E (2 ^ i) = true ↔ E / 2 ^ i % 2 = 1 := by
  show Nat.beq (E &&& 2 ^ i) (2 ^ i) = true ↔ _
  rw [Nat.beq_eq, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.two_pow_pos i
  by_cases h : E / 2 ^ i % 2 = 1 <;> simp [h]; omega
section
variable (C : Rw) (p : ℕ)
theorem eW_Eo : eW (Eo C p) = vW C.W p := by
  show _ &&& 131071 = _; rw [and_mod17]; have := vW_lt C.W p; unfold Eo; omega
theorem eb_Eo : eb (Eo C p) = vb C.b p := by
  show (_ >>> 17) &&& 16383 = _; rw [and_mod14, Nat.shiftRight_eq_div_pow]; have := vW_lt C.W p; have := vb_lt C.b p; unfold Eo; omega
theorem en_Eo : en (Eo C p) = vb C.n p := by
  show (_ >>> 34) &&& 16383 = _; rw [and_mod14, Nat.shiftRight_eq_div_pow]; have := vW_lt C.W p; have := vb_lt C.b p; have := vb_lt C.n p; unfold Eo; split_ifs <;> omega
theorem eq_Eo : eq (Eo C p) = vb C.q p := by
  show (_ >>> 48) = _; rw [Nat.shiftRight_eq_div_pow]; have := vW_lt C.W p; have := vb_lt C.b p; have := vb_lt C.n p; unfold Eo; split_ifs <;> omega
theorem bW_Eo : bit (Eo C p) 2147483648 = !sg C.W p := by
  rw [Bool.eq_iff_iff, show (2147483648 : ℕ) = 2 ^ 31 by norm_num, bit_iff]
  have := vW_lt C.W p; have := vb_lt C.b p; unfold Eo; cases sg C.W p <;> simp <;> omega
theorem bb_Eo : bit (Eo C p) 4294967296 = !sg C.b p := by
  rw [Bool.eq_iff_iff, show (4294967296 : ℕ) = 2 ^ 32 by norm_num, bit_iff]
  have := vW_lt C.W p; have := vb_lt C.b p; unfold Eo; cases sg C.b p <;> simp <;> split_ifs <;> omega
theorem bq_Eo : bit (Eo C p) 8589934592 = !sg C.q p := by
  rw [Bool.eq_iff_iff, show (8589934592 : ℕ) = 2 ^ 33 by norm_num, bit_iff]
  have := vW_lt C.W p; have := vb_lt C.b p; unfold Eo; cases sg C.q p <;> simp <;> split_ifs <;> omega
theorem ab_Eo : ab (Eo C p) = (vW C.W p + vb C.b p) + (vb C.n p + vb C.q p) := by
  show (eW _ + eb _) + (en _ + eq _) = _; rw [eW_Eo, eb_Eo, en_Eo, eq_Eo]
end

/-! ### Faces -/
/-- a direction as a number -/
def dn (o : Bool) : ℕ := Bool.rec 0 1 o
theorem side_val (C : Rw) (p : ℕ) (o : Bool) (f : (Sd → ℕ) → Bool) : ∃ h : Sd → ℕ, side C p o f = f h ∧ ∀ T, h T =
    eW (Eo C p) * (if bit (Eo C p) 2147483648 = true then T.AU else T.AL) + eb (Eo C p) * (if (Nat.beq (dn o) 1 = true ↔ bit (Eo C p) 4294967296 = true) then T.XU else T.XL)
      + en (Eo C p) * T.NU + eq (Eo C p) * (if bit (Eo C p) 8589934592 = true then T.QU else T.QL) := by
  rw [eW_Eo, eb_Eo, en_Eo, eq_Eo, bW_Eo, bb_Eo, bq_Eo]
  unfold side uP uN ub
  cases o <;> cases sg C.W p <;> cases sg C.b p <;> cases sg C.q p <;>
    exact ⟨_, rfl, fun T => by simp [v0, v1, v2, v3, v4, v5, v6, v7, dn, add_assoc]⟩

variable {c0 : ℝ}
theorem face_sound {m : ℕ} {l d : List ℕ} {L : List Bk} (H : Good c0 m l d L) {C : Rw} {t : Fr} {A M x0 x1 x2 : ℕ} (h0 : x0 < 16777216) (h1 : x1 < 16777216) (h2 : x2 < 16777216)
    (hA : A = ab (Eo C t.i) + (ab (Eo C t.j) + ab (Eo C t.l))) (a : A ≤ 65535) (b : 17179869184 ≤ M + 262144 * A) (h : face C t (51539607551 - (M + 262144 * A)) x0 x1 x2 L = true) :
    BoxBound c0 x0 x1 x2 (co (Eo C t.i) (dn t.o)) (co (Eo C t.j) (dn t.p)) (co (Eo C t.l) (dn t.r)) ((M : ℤ) - 17179869184) := by
  subst hA
  refine Blk.face_ok H h0 h1 h2 ?_
  unfold Blk.face
  simp only [fast_force, and2_iff]
  refine ⟨Nat.ble_eq_true_of_le a, Nat.ble_eq_true_of_le b, ?_⟩
  unfold face at h
  obtain ⟨g0, e0, k0⟩ := side_val C t.i t.o fun g0 => side C t.j t.p fun g1 => side C t.l t.r fun g2 =>
    loop g0 g1 g2 (51539607551 - (M + 262144 * (ab (Eo C t.i) + (ab (Eo C t.j) + ab (Eo C t.l))))) x0 x1 x2 L
  obtain ⟨g1, e1, k1⟩ := side_val C t.j t.p fun g1 => side C t.l t.r fun g2 =>
    loop g0 g1 g2 (51539607551 - (M + 262144 * (ab (Eo C t.i) + (ab (Eo C t.j) + ab (Eo C t.l))))) x0 x1 x2 L
  obtain ⟨g2, e2, k2⟩ := side_val C t.l t.r fun g2 =>
    loop g0 g1 g2 (51539607551 - (M + 262144 * (ab (Eo C t.i) + (ab (Eo C t.j) + ab (Eo C t.l))))) x0 x1 x2 L
  rw [e0, e1, e2] at h
  obtain ⟨g0', e0', k0'⟩ := Blk.side_spec (Eo C t.i) (dn t.o) fun g0 => Blk.side (Eo C t.j) (dn t.p) fun g1 => Blk.side (Eo C t.l) (dn t.r) fun g2 =>
    Blk.loop (fun k => Nat.add (g0 k.a) (Nat.add (g1 k.b) (g2 k.c))) (Nat.sub 51539607551 (Nat.add M (Nat.mul 262144 (Nat.add (ab (Eo C t.i)) (Nat.add (ab (Eo C t.j)) (ab (Eo C t.l))))))) x0 x1 x2 L
  obtain ⟨g1', e1', k1'⟩ := Blk.side_spec (Eo C t.j) (dn t.p) fun g1 => Blk.side (Eo C t.l) (dn t.r) fun g2 =>
    Blk.loop (fun k => Nat.add (g0' k.a) (Nat.add (g1 k.b) (g2 k.c))) (Nat.sub 51539607551 (Nat.add M (Nat.mul 262144 (Nat.add (ab (Eo C t.i)) (Nat.add (ab (Eo C t.j)) (ab (Eo C t.l))))))) x0 x1 x2 L
  obtain ⟨g2', e2', k2'⟩ := Blk.side_spec (Eo C t.l) (dn t.r) fun g2 =>
    Blk.loop (fun k => Nat.add (g0' k.a) (Nat.add (g1' k.b) (g2 k.c))) (Nat.sub 51539607551 (Nat.add M (Nat.mul 262144 (Nat.add (ab (Eo C t.i)) (Nat.add (ab (Eo C t.j)) (ab (Eo C t.l))))))) x0 x1 x2 L
  rw [e0', e1', e2']
  obtain rfl : g0' = g0 := funext fun T => (k0' T).trans (k0 T).symm
  obtain rfl : g1' = g1 := funext fun T => (k1' T).trans (k1 T).symm
  obtain rfl : g2' = g2 := funext fun T => (k2' T).trans (k2 T).symm
  exact h

/-- the tables of `T` -/
def T8.L (T : T8) : List (List Bk) := [T.a, T.b, T.c, T.d, T.e, T.f, T.g, T.h]
theorem pick_spec {T : T8} {B : ℕ} {f : List Bk → Bool} (h : pick T B f = true) : ∃ L ∈ T.L, f L = true := by
  unfold pick at h; unfold T8.L
  cases e1 : b0 B 1099511627776 <;> cases e2 : b0 B 2199023255552 <;> cases e3 : b0 B 4398046511104 <;> rw [e1, e2, e3] at h <;> exact ⟨_, by simp, h⟩

/-! ### The box -/
theorem fs_salt (Z s u : ℕ) : fs (salt Z s) (64 + 24 * u) = fld Z u := by
  show ((Z <<< 64 + (s &&& 18446744073709551615)) >>> (64 + 24 * u)) &&& 16777215 = (Z >>> (24 * u)) % 16777216
  have h : s &&& 18446744073709551615 < 2 ^ 64 := Nat.and_lt_two_pow _ (by norm_num)
  rw [Nat.shiftRight_add, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow _ 64, add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt h, zero_add]
  exact Nat.and_two_pow_sub_one_eq_mod _ 24

/-! ### The numerals of a triangulation -/
theorem lanes_eq (b c : ℕ) : ∀ n, lanes b c n = lan b n fun _ => c
  | 0 => rfl
  | n + 1 => by show c + 2 ^ b * lanes b c n = c + 2 ^ b * _; rw [lanes_eq b c n]
theorem mu_eq (u : ℕ) : ∀ EL : List (ℕ × ℕ), mu u EL = lan 20 EL.length fun i => ind (nth (0, 0) EL i).1 u + ind (nth (0, 0) EL i).2 u
  | [] => rfl
  | p :: l => by show (ind p.1 u + ind p.2 u) + 2 ^ 20 * mu u l = (ind p.1 u + ind p.2 u) + 2 ^ 20 * _; rw [mu_eq u l]; rfl
theorem pz_eq : ∀ EL : List (ℕ × ℕ), mkPZ EL = lan 20 EL.length fun i => 64 + 24 * ix (nth (0, 0) EL i).1 (nth (0, 0) EL i).2
  | [] => rfl
  | p :: l => by show (64 + 24 * ix p.1 p.2) + 2 ^ 20 * mkPZ l = (64 + 24 * ix p.1 p.2) + 2 ^ 20 * _; rw [pz_eq l]; rfl
theorem ind_eq (x u : ℕ) : ind x u = if x = u then 1 else 0 := by
  unfold ind
  cases e : Nat.beq x u with
  | true => rw [if_pos (Nat.eq_of_beq_eq_true e)]
  | false => rw [if_neg (Nat.ne_of_beq_eq_false e)]
theorem ix_lt {x y : ℕ} (hx : x < 32) (hy : y < 32) : ix x y < 1024 := by
  unfold ix
  cases Nat.blt x y with
  | true =>
    show y * (y - 1) / 2 + x < 1024
    have : y * (y - 1) ≤ 31 * 30 := Nat.mul_le_mul (by omega) (by omega)
    omega
  | false =>
    show x * (x - 1) / 2 + y < 1024
    have : x * (x - 1) ≤ 31 * 30 := Nat.mul_le_mul (by omega) (by omega)
    omega

/-! ### Weights -/
/-- the weight of a vertex `+ 2^14` -/
def wt (w x : ℕ) : ℕ := (w >>> (20 * x)) &&& 32767
theorem wt_lt (w x : ℕ) : wt w x < 32768 := by unfold wt; rw [and_mod15]; exact Nat.mod_lt _ (by norm_num)
theorem sumV_eq (EL : List (ℕ × ℕ)) : ∀ (n a w : ℕ), sumV (mus EL a n) w = ∑ k ∈ Finset.range n, wt w k * mu (a + k) EL
  | 0, _, _ => rfl
  | n + 1, a, w => by
    have e : sumV (mus EL a (n + 1)) w = (w &&& 32767) * mu a EL + sumV (mus EL (a + 1) n) (w >>> 20) := rfl
    rw [e, sumV_eq EL n, Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold wt; rw [← Nat.shiftRight_add, show 20 + 20 * k = 20 * (k + 1) by ring, show a + 1 + k = a + (k + 1) by ring]
theorem sum_ind {w x N : ℕ} (h : x < N) : ∑ k ∈ Finset.range N, wt w k * ind x k = wt w x := by
  simp only [ind_eq, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr h)]
theorem sumV_lan {EL : List (ℕ × ℕ)} {N : ℕ} (h : ∀ i < EL.length, (nth (0, 0) EL i).1 < N ∧ (nth (0, 0) EL i).2 < N) (w : ℕ) :
    sumV (mus EL 0 N) w = lan 20 EL.length fun i => wt w (nth (0, 0) EL i).1 + wt w (nth (0, 0) EL i).2 := by
  rw [sumV_eq]
  simp only [zero_add, mu_eq, lan_mul]
  rw [← lan_two EL.length N fun k i => wt w k * (ind (nth (0, 0) EL i).1 k + ind (nth (0, 0) EL i).2 k)]
  refine lan_congr fun i hi => ?_
  simp only [mul_add, Finset.sum_add_distrib]
  rw [sum_ind (h i hi).1, sum_ind (h i hi).2]

/-! ### Edges -/
theorem sg_iff (W i : ℕ) : sg W i = false ↔ (W >>> i).testBit 19 = true := by
  have e : sg W i = Nat.beq ((W >>> i) &&& 2 ^ 19) 0 := rfl
  rw [e, Nat.and_two_pow]
  cases (W >>> i).testBit 19 <;> decide
/-- `|W|` where `W` is not negative -/
def pw (W i : ℕ) : ℕ := if sg W i = true then 0 else vW W i
theorem posW_eq (W n : ℕ) : posW W (lan 20 n fun _ => 1) = lan 20 n fun i => pw W (20 * i) := by
  show W &&& (131071 * ((W >>> 19) &&& lan 20 n fun _ => 1)) = _
  have le (i : ℕ) : (W >>> 19 >>> (20 * i)) &&& 1 ≤ 1 := Nat.and_le_right
  rw [lan_and _ fun _ _ => by norm_num, lan_mul, lan_and _ fun i _ => by have := le i; omega]
  refine lan_congr fun i _ => ?_
  have e : (W >>> 19 >>> (20 * i)) &&& 1 = ((W >>> (20 * i)).testBit 19).toNat := by
    rw [← Nat.shiftRight_add, add_comm, Nat.shiftRight_add, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow _ 19]
    rcases Nat.mod_two_eq_zero_or_one (W >>> (20 * i) / 2 ^ 19) with h | h <;> rw [h] <;> rfl
  rw [e]; unfold pw
  have s := sg_iff W (20 * i)
  cases c : (W >>> (20 * i)).testBit 19 with
  | true => rw [if_neg (by rw [s.mpr c]; decide)]; rfl
  | false =>
    rw [if_pos (by cases d : sg W (20 * i) with
      | true => rfl
      | false => rw [s.mp d] at c; exact absurd c (by decide))]
    exact Nat.and_zero _
theorem pw_le (W i : ℕ) : pw W i ≤ vW W i := by unfold pw; split_ifs <;> omega

variable {C : Rw} {EL : List (ℕ × ℕ)} {N F : ℕ}
/-- the lane `2^19 + n0` -/
def dg (C : Rw) (EL : List (ℕ × ℕ)) (i : ℕ) : ℕ := 2 * pw C.W (20 * i) + 557056 - (vW C.W (20 * i) + (wt C.w (nth (0, 0) EL i).1 + wt C.w (nth (0, 0) EL i).2))
theorem dg_le (C : Rw) (EL : List (ℕ × ℕ)) (i : ℕ) : vW C.W (20 * i) + (wt C.w (nth (0, 0) EL i).1 + wt C.w (nth (0, 0) EL i).2) ≤ 2 * pw C.W (20 * i) + 557056 := by
  have := vW_lt C.W (20 * i); have := wt_lt C.w (nth (0, 0) EL i).1; have := wt_lt C.w (nth (0, 0) EL i).2; omega
theorem dg_lt (C : Rw) (EL : List (ℕ × ℕ)) (i : ℕ) : dg C EL i < 2 ^ 20 := by
  have := vW_lt C.W (20 * i); have := pw_le C.W (20 * i); unfold dg; omega
theorem n0s_eq (h : ∀ i < EL.length, (nth (0, 0) EL i).1 < N ∧ (nth (0, 0) EL i).2 < N) : n0s C (mkMr N F EL) = lan 20 EL.length (dg C EL) := by
  show (2 * posW C.W (lanes 20 1 EL.length) + 557056 * lanes 20 1 EL.length) - ((C.W &&& (131071 * lanes 20 1 EL.length)) + sumV (mus EL 0 N) C.w) = _
  rw [lanes_eq, posW_eq, sumV_lan h, lan_mul, lan_mul, lan_mul, lan_and _ fun _ _ => by norm_num, lan_add, lan_add, lan_sub fun i _ => ?_]
  · exact lan_congr fun i _ => rfl
  · exact dg_le C EL i
theorem dg_val (i : ℕ) : ((dg C EL i : ℕ) : ℤ) = 524288 + (sW (Eo C (20 * i)) - ((wt C.w (nth (0, 0) EL i).1 : ℤ) - 16384) - ((wt C.w (nth (0, 0) EL i).2 : ℤ) - 16384)) := by
  have h := dg_le C EL i
  unfold dg; rw [Nat.cast_sub h]; unfold sW pw; rw [bW_Eo, eW_Eo]
  cases sg C.W (20 * i) <;> simp <;> ring
theorem bitX_spec {p : ℕ} : ∀ {X : List ℕ}, (bitX X).testBit p = true → ∃ i ∈ X, p = i + 19
  | [], h => by have h : (0 : ℕ).testBit p = true := h; simp at h
  | i :: X, h => by
    have h : ((2 ^ 19) <<< i ||| bitX X).testBit p = true := h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, Nat.testBit_two_pow] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨i, List.mem_cons_self .., by simp at h1 h2; omega⟩
    · obtain ⟨j, hj, e⟩ := bitX_spec h
      exact ⟨j, List.mem_cons_of_mem _ hj, e⟩
theorem pol_spec {m n q t : ℕ} {s : Bool} {z : ℤ} (hm : (m : ℤ) = 524288 + z) (h : pol m n q t s = true) :
    0 ≤ z * 1048576 + (n : ℤ) * (1024 * (t : ℤ)) + (if s = true then -(q : ℤ) else q) * ((t : ℤ) * t) := by
  cases s with
  | false =>
    have h : 549755813888 ≤ 1048576 * m + (1024 * n * t + q * (t * t)) := Nat.le_of_ble_eq_true h
    zify at h; rw [hm] at h; rw [if_neg (by decide)]; linarith
  | true =>
    have h : 549755813888 + q * (t * t) ≤ 1048576 * m + 1024 * n * t := Nat.le_of_ble_eq_true h
    zify at h; rw [hm] at h; rw [if_pos rfl]; linarith

/-- the multiplier of the edge number `i` is not negative on its interval -/
theorem edges_spec (h32 : N ≤ 32) (hE : ∀ i < EL.length, (nth (0, 0) EL i).1 < N ∧ (nth (0, 0) EL i).2 < N) {Z s0 : ℕ} (h : edges C (mkMr N F EL) (salt Z s0) = true) (i : ℕ) (hi : i < EL.length) :
    polyOK (sW (Eo C (20 * i)) - ((wt C.w (nth (0, 0) EL i).1 : ℤ) - 16384) - ((wt C.w (nth (0, 0) EL i).2 : ℤ) - 16384)) (en (Eo C (20 * i))) (sq (Eo C (20 * i)))
      (fld Z (ix (nth (0, 0) EL i).1 (nth (0, 0) EL i).2)) = true := by
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  have h1 : ((n0s C (mkMr N F EL) &&& C.q) &&& (524288 * lanes 20 1 EL.length)) ||| bitX C.X = 524288 * lanes 20 1 EL.length := Nat.eq_of_beq_eq_true h1
  rw [n0s_eq hE, lanes_eq, lan_mul] at h1
  have b := congrArg (fun a => a.testBit (20 * i + 19)) h1
  simp only [Nat.testBit_or, Nat.testBit_and, lan_bit (fun _ _ => by norm_num : ∀ j < EL.length, 524288 * 1 < 2 ^ 20) hi (show 19 < 20 by norm_num),
    lan_bit (fun j _ => dg_lt C EL j) hi (show 19 < 20 by norm_num)] at b
  simp only [show (524288 * 1).testBit 19 = true by decide, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true] at b
  have e := dg_val (C := C) (EL := EL) i
  refine decide_eq_true ⟨.inl (Int.natCast_nonneg _), ?_⟩
  rcases b with ⟨b1, b2⟩ | b
  · have b1 : 524288 ≤ dg C EL i := by
      have := dg_lt C EL i
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff] at b1; omega
    have b2 : sg C.q (20 * i) = false := (sg_iff _ _).mpr (by rw [Nat.testBit_shiftRight]; exact b2)
    have q0 : 0 ≤ Blk.sq (Eo C (20 * i)) := by unfold Blk.sq; rw [bq_Eo, b2, if_pos (show (!false) = true from rfl)]; exact Int.natCast_nonneg _
    have n0 : 0 ≤ sW (Eo C (20 * i)) - ((wt C.w (nth (0, 0) EL i).1 : ℤ) - 16384) - ((wt C.w (nth (0, 0) EL i).2 : ℤ) - 16384) := by omega
    have n1 : (0 : ℤ) ≤ en (Eo C (20 * i)) := Int.natCast_nonneg _
    constructor <;> positivity
  · obtain ⟨j, hj, ej⟩ := bitX_spec b
    obtain rfl : j = 20 * i := by omega
    have all : ∀ X : List ℕ, (List.rec (motive := fun _ => Bool) true (fun i _ ih => and2 (endE C (mkMr N F EL) (salt Z s0) i) ih) X : Bool) = true → ∀ j ∈ X, endE C (mkMr N F EL) (salt Z s0) j = true := by
      intro X hX
      induction X with
      | nil => intro j hj; simp at hj
      | cons a X ih =>
        obtain ⟨a1, a2⟩ := and2_iff.mp hX
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact a1
        · exact ih a2 j hj
    have a := all _ h2 _ hj
    have a : pol2 C ((n0s C (mkMr N F EL) >>> (20 * i)) &&& 1048575) (fs (salt Z s0) ((mkPZ EL >>> (20 * i)) &&& 1048575)) (20 * i) = true := a
    have hx := ix_lt (lt_of_lt_of_le (hE i hi).1 h32) (lt_of_lt_of_le (hE i hi).2 h32)
    have pl : ∀ k < EL.length, 64 + 24 * ix (nth (0, 0) EL k).1 (nth (0, 0) EL k).2 < 2 ^ 20 := fun k hk => by
      have := ix_lt (lt_of_lt_of_le (hE k hk).1 h32) (lt_of_lt_of_le (hE k hk).2 h32); omega
    rw [n0s_eq hE, pz_eq, and_mod20, and_mod20, show (1048576 : ℕ) = 2 ^ 20 by norm_num, lan_get (fun j _ => dg_lt C EL j) hi, lan_get pl hi, fs_salt] at a
    obtain ⟨a1, a2⟩ := and2_iff.mp a
    have a1 := pol_spec e a1
    have a2 := pol_spec e a2
    have q : Blk.sq (Eo C (20 * i)) = if sg C.q (20 * i) = true then -(vb C.q (20 * i) : ℤ) else vb C.q (20 * i) := by unfold Blk.sq; rw [bq_Eo, eq_Eo]; cases sg C.q (20 * i) <;> rfl
    rw [q, en_Eo]
    exact ⟨a1, a2⟩

/-! ### The sum -/
theorem total_spec {n s a : ℕ} {w : ℤ} (hw : (a : ℤ) = w + 16384 * N) (h : tot n s a (Nat.mul N 16384) = true) : gapOK w ((s : ℤ) - 17179869184 * n) = true := by
  refine decide_eq_true ?_
  unfold tot at h
  cases e : Nat.ble a (Nat.mul N 16384) with
  | true =>
    rw [e] at h
    have e : a ≤ N * 16384 := Nat.le_of_ble_eq_true e
    have h := Nat.le_of_ble_eq_true h
    simp only [Nat.succ_eq_add_one, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le e
    rw [hx, Nat.add_sub_cancel_left] at h
    split_ifs with c <;> omega
  | false =>
    rw [e] at h
    have e : N * 16384 < a := by
      by_contra c
      have : Nat.ble a (Nat.mul N 16384) = true := Nat.ble_eq_true_of_le (not_lt.mp c)
      rw [this] at e; exact absurd e (by decide)
    have h := Nat.le_of_ble_eq_true h
    simp only [Nat.succ_eq_add_one, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le e.le
    rw [hx, Nat.add_sub_cancel_left] at h
    split_ifs with c <;> omega
theorem mf_lt (M p : ℕ) : mf M p < 34359738368 := by show _ &&& 34359738367 < _; rw [and_mod35]; exact Nat.mod_lt _ (by norm_num)
/-- `+ 2^34`, over the faces -/
theorem sum_faces (h32 : N ≤ 32) : (C.M &&& lanes 48 34359738367 (2 * N - 4)) % 281474976710655 = ∑ k ∈ Finset.range (2 * N - 4), mf C.M (48 * k) := by
  rw [lanes_eq, lan_and _ fun _ _ => by norm_num, show (281474976710655 : ℕ) = 2 ^ 48 - 1 by norm_num]
  refine lan_sum (lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ 34359738368 fun k _ => (mf_lt C.M (48 * k)).le) ?_)
  rw [Finset.card_range, smul_eq_mul]
  have : (2 * N - 4) * 34359738368 ≤ 60 * 34359738368 := Nat.mul_le_mul_right _ (by omega)
  omega
theorem sum_wts (h32 : N ≤ 32) : (C.w &&& lanes 20 32767 N) % 1048575 = ∑ k ∈ Finset.range N, wt C.w k := by
  rw [lanes_eq, lan_and _ fun _ _ => by norm_num, show (1048575 : ℕ) = 2 ^ 20 - 1 by norm_num]
  refine lan_sum (lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ 32767 fun k _ => Nat.le_of_lt_succ (wt_lt C.w k)) ?_)
  rw [Finset.card_range, smul_eq_mul]
  have : N * 32767 ≤ 32 * 32767 := Nat.mul_le_mul_right _ h32
  omega

/-! ### All faces -/
theorem absS_get {n i : ℕ} (hi : i < n) : (absS C (lanes 20 1 n) >>> (20 * i)) &&& 1048575 = ab (Eo C (20 * i)) := by
  have e : absS C (lanes 20 1 n) = lan 20 n fun i => ab (Eo C (20 * i)) := by
    show ((C.W &&& (131071 * lanes 20 1 n)) + (C.b &&& (16383 * lanes 20 1 n))) + ((C.n &&& (16383 * lanes 20 1 n)) + (C.q &&& (16383 * lanes 20 1 n))) = _
    rw [lanes_eq, lan_mul, lan_mul, lan_and _ fun _ _ => by norm_num, lan_and _ fun _ _ => by norm_num, lan_and _ fun _ _ => by norm_num, lan_and _ fun _ _ => by norm_num, lan_add, lan_add, lan_add]
    exact lan_congr fun i _ => (ab_Eo C (20 * i)).symm
  rw [e, and_mod20, show (1048576 : ℕ) = 2 ^ 20 by norm_num]
  refine lan_get (fun j _ => ?_) hi
  rw [ab_Eo]; have := vW_lt C.W (20 * j); have := vb_lt C.b (20 * j); have := vb_lt C.n (20 * j); have := vb_lt C.q (20 * j); omega

variable (C EL) in
/-- the number of the edge -/
def Ev (x y : ℕ) : ℕ := Eo C (20 * eid EL x y)
variable (C) in
def wv (x : ℕ) : ℤ := (wt C.w x : ℤ) - 16384
variable (C EL) in
def n0v (x y : ℕ) : ℤ := sW (Ev C EL x y) - wv C x - wv C y
variable (C EL) in
def nv (x y : ℕ) : ℤ := (en (Ev C EL x y) : ℤ)
variable (C EL) in
def qv (x y : ℕ) : ℤ := Blk.sq (Ev C EL x y)
variable (C EL) in
def bv (x y : ℕ) : ℤ := sb (Ev C EL x y) (Blk.dir x y)
theorem Ev_comm (x y : ℕ) : Ev C EL y x = Ev C EL x y := by unfold Ev; rw [Blk.eid_comm]
theorem bv_anti (x y : ℕ) (h : x ≠ y) : bv C EL y x = - bv C EL x y := by
  unfold bv sb
  rw [Ev_comm, Blk.dir_of, Blk.dir_of]
  rcases lt_or_gt_of_ne h with c | c
  · rw [if_neg (show ¬ y < x by omega), if_pos c, show Nat.beq 0 1 = false from rfl, show Nat.beq 1 1 = true from rfl]
    cases bit (Ev C EL x y) 4294967296 <;> simp
  · rw [if_pos c, if_neg (show ¬ x < y by omega), show Nat.beq 0 1 = false from rfl, show Nat.beq 1 1 = true from rfl]
    cases bit (Ev C EL x y) 4294967296 <;> simp
theorem co_eq (x y : ℕ) : co (Ev C EL x y) (Blk.dir x y) = (wv C x + wv C y + n0v C EL x y, nv C EL x y, qv C EL x y, bv C EL x y) := by
  unfold n0v; rw [show wv C x + wv C y + (sW (Ev C EL x y) - wv C x - wv C y) = sW (Ev C EL x y) by ring]; rfl
theorem fs_lt (Y u : ℕ) : fs Y u < 16777216 := by show _ &&& 16777215 < 2 ^ 24; exact Nat.and_lt_two_pow _ (by norm_num)

variable (C EL) in
/-- the three sides of the triple `t` are bounded by `M` -/
def Bd (c0 : ℝ) (Z : ℕ) (t : ℕ × ℕ × ℕ) (M : ℤ) : Prop :=
  BoxBound c0 (fld Z (ix t.1 t.2.1)) (fld Z (ix t.2.1 t.2.2)) (fld Z (ix t.2.2 t.1)) (co (Ev C EL t.1 t.2.1) (Blk.dir t.1 t.2.1)) (co (Ev C EL t.2.1 t.2.2) (Blk.dir t.2.1 t.2.2))
    (co (Ev C EL t.2.2 t.1) (Blk.dir t.2.2 t.1)) M
theorem stF_sound {T : T8} (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) {Z s0 k : ℕ} {t : ℕ × ℕ × ℕ} (e1 : eid EL t.1 t.2.1 < EL.length) (e2 : eid EL t.2.1 t.2.2 < EL.length)
    (e3 : eid EL t.2.2 t.1 < EL.length) (h : stF T C (absS C (lanes 20 1 EL.length)) (salt Z s0) (mkFr EL k t) = true) : Bd C EL c0 Z t ((mf C.M (48 * k) : ℤ) - 17179869184) := by
  have hA : Af (absS C (lanes 20 1 EL.length)) (mkFr EL k t) = ab (Eo C (20 * eid EL t.1 t.2.1)) + (ab (Eo C (20 * eid EL t.2.1 t.2.2)) + ab (Eo C (20 * eid EL t.2.2 t.1))) := by
    rw [← absS_get e1, ← absS_get e2, ← absS_get e3]; rfl
  obtain ⟨a, h⟩ := and2_iff.mp h
  obtain ⟨b, h⟩ := and2_iff.mp h
  unfold fields at h
  simp only [fast_force] at h
  obtain ⟨L, hL, h⟩ := pick_spec h
  obtain ⟨m, l, d, G⟩ := HT L hL
  have r := face_sound G (C := C) (t := mkFr EL k t) (M := mf C.M (48 * k)) (fs_lt _ _) (fs_lt _ _) (fs_lt _ _) hA (Nat.le_of_ble_eq_true a) (Nat.le_of_ble_eq_true b) h
  have f1 : fs (salt Z s0) (mkFr EL k t).u = fld Z (ix t.1 t.2.1) := fs_salt _ _ _
  have f2 : fs (salt Z s0) (mkFr EL k t).v = fld Z (ix t.2.1 t.2.2) := fs_salt _ _ _
  have f3 : fs (salt Z s0) (mkFr EL k t).w = fld Z (ix t.2.2 t.1) := fs_salt _ _ _
  rw [f1, f2, f3] at r
  exact r
/-- the bounds of the faces from the number `k` on -/
def Ml (C : Rw) : ℕ → List (ℕ × ℕ × ℕ) → List ℤ
  | _, [] => []
  | k, _ :: l => ((mf C.M (48 * k) : ℤ) - 17179869184) :: Ml C (k + 1) l
theorem Ml_len : ∀ (k : ℕ) (l : List (ℕ × ℕ × ℕ)), (Ml C k l).length = l.length
  | _, [] => rfl
  | k, _ :: l => by simp [Ml, Ml_len (k + 1) l]
theorem Ml_sum : ∀ (k : ℕ) (l : List (ℕ × ℕ × ℕ)), (Ml C k l).sum = ((∑ j ∈ Finset.range l.length, mf C.M (48 * (k + j)) : ℕ) : ℤ) - 17179869184 * l.length
  | _, [] => by simp [Ml]
  | k, _ :: l => by
    rw [Ml, List.sum_cons, Ml_sum (k + 1) l, List.length_cons, Finset.sum_range_succ']
    simp only [show ∀ j, k + 1 + j = k + (j + 1) by intro j; omega, add_zero]
    push_cast; ring
theorem faces_spec {T : T8} (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) {Z s0 : ℕ} : ∀ (l : List (ℕ × ℕ × ℕ)) (k : ℕ),
    (∀ t ∈ l, eid EL t.1 t.2.1 < EL.length ∧ eid EL t.2.1 t.2.2 < EL.length ∧ eid EL t.2.2 t.1 < EL.length) →
    faces T C (salt Z s0) (mkG EL k l) (absS C (lanes 20 1 EL.length)) = true → ∀ p ∈ l.zip (Ml C k l), Bd C EL c0 Z p.1 p.2
  | [], _, _, _, p, hp => by simp at hp
  | t :: l, k, e, h, p, hp => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    rw [Ml, List.zip_cons_cons] at hp
    obtain ⟨a, b, c⟩ := e t (List.mem_cons_self ..)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact stF_sound HT a b c h1
    · exact faces_spec HT l (k + 1) (fun t ht => e t (List.mem_cons_of_mem _ ht)) h2 p hp

theorem nth_mem {α : Type} {z : α} : ∀ {l : List α} {i : ℕ}, i < l.length → nth z l i ∈ l
  | [], _, h => by simp at h
  | a :: l, 0, _ => List.mem_cons_self ..
  | a :: l, i + 1, h => List.mem_cons_of_mem _ (nth_mem (l := l) (i := i) (by simpa using h))

/-- **A certificate excludes a box.** -/
theorem one_sound (h0 : 0 ≤ c0) (h1 : c0 < 1) {T : T8} (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) {N : ℕ} [NeZero N] {F : ℕ} {EL : List (ℕ × ℕ)} {P : Mr} (hP : P = mkMr N F EL)
    (ok : mapOK N F EL = true) {C : Rw} {Z s0 : ℕ} (h : one T P C (salt Z s0) = true) (Y : Fin N → V) (s : Equiv.Perm (Fin N)) (sep : Sep c0 Y) :
    ¬ ∃ (A : Hull27.Atlas N) (R g : Fin N → Fin N → ℝ), A.Regular ∧ Metric A c0 Y R g ∧ Shows A s (triples N F) ∧ InX c0 (triples N F) Z (Y ∘ s) := by
  subst hP
  obtain ⟨hS, h⟩ := and2_iff.mp h
  obtain ⟨hE, hF⟩ := and2_iff.mp h
  rw [fast_force] at hF
  obtain ⟨h32, ok⟩ := and2_iff.mp ok
  have h32 : N ≤ 32 := Nat.le_of_ble_eq_true h32
  obtain ⟨lb, ok⟩ := and2_iff.mp ok
  have ok := List.all_eq_true.mp ok
  simp only [and2_iff] at ok
  change ∀ t ∈ dec (2 * N - 4) F, _ at ok
  have lb : ∀ i < EL.length, (nth (0, 0) EL i).1 < N ∧ (nth (0, 0) EL i).2 < N := fun i hi => by
    have := List.all_eq_true.mp lb _ (nth_mem (z := (0, 0)) hi)
    rw [and2_iff] at this
    exact ⟨by simpa using this.1, by simpa using this.2⟩
  have fv {x : ℕ} (hx : x < N) : ((fin N x : Fin N) : ℕ) = x := Nat.mod_eq_of_lt hx
  have ln : (dec (2 * N - 4) F).length = 2 * N - 4 := Blk.dec_len _ _
  have hE := edges_spec h32 lb hE
  have hF : ∀ p ∈ (dec (2 * N - 4) F).zip (Ml C 0 (dec (2 * N - 4) F)), Bd C EL c0 Z p.1 p.2 :=
    faces_spec HT _ 0 (fun t ht => by
      obtain ⟨o1, o2, o3⟩ := ok t ht
      exact ⟨by simpa using (and2_iff.mp o1).2, by simpa using (and2_iff.mp o2).2, by simpa using (and2_iff.mp o3).2⟩) hF
  refine box_out h0 h1 (w := wv C) (n0 := n0v C EL) (n := nv C EL) (q := qv C EL) (b := bv C EL) (fun x u => by unfold n0v; rw [Ev_comm]; ring)
    (fun x u => by unfold nv; rw [Ev_comm]) (fun x u => by unfold qv; rw [Ev_comm]) bv_anti (M := Ml C 0 (dec (2 * N - 4) F)) (by rw [Ml_len, triples, List.length_map]) ?_ ?_ ?_ Y s sep
  · intro p hp
    rw [triples, List.zip_map_left] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨o1, o2, o3⟩ := ok _ (List.of_mem_zip hq).1
    have o1 := (and2_iff.mp o1).1; have o2 := (and2_iff.mp o2).1; have o3 := (and2_iff.mp o3).1
    have b := hF q hq
    unfold Bd at b
    rw [co_eq, co_eq, co_eq] at b
    simp only [Prod.map_fst, Prod.map_snd, id, fv (Blk.side_nth EL o1).1, fv (Blk.side_nth EL o2).1, fv (Blk.side_nth EL o3).1]
    exact b
  · intro t ht p hp lt
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    obtain ⟨o1, o2, o3⟩ := ok q hq
    have key : ∀ x y, sideR N EL x y = true → x < y → polyOK (n0v C EL x y) (nv C EL x y) (qv C EL x y) (fld Z (ix x y)) = true := by
      intro x y o c
      obtain ⟨o, l⟩ := and2_iff.mp o
      obtain ⟨-, e⟩ := Blk.side_nth EL o
      rw [min_eq_left c.le, max_eq_right c.le] at e
      have := hE (eid EL x y) (by simpa using l)
      rw [e] at this
      exact this
    have v1 := fv (Blk.side_nth EL (and2_iff.mp o1).1).1; have v2 := fv (Blk.side_nth EL (and2_iff.mp o2).1).1; have v3 := fv (Blk.side_nth EL (and2_iff.mp o3).1).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp only [v1, v2, v3] at lt ⊢
    · exact key _ _ o1 lt
    · exact key _ _ o2 lt
    · exact key _ _ o3 lt
  · have hS : tot (2 * N - 4) ((C.M &&& lanes 48 34359738367 (2 * N - 4)) % 281474976710655) ((C.w &&& lanes 20 32767 N) % 1048575) (Nat.mul N 16384) = true := hS
    rw [sum_faces h32, sum_wts h32] at hS
    have := total_spec (N := N) (w := ∑ x ∈ Finset.range N, wv C x) (by
      unfold wv; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]; push_cast; ring) hS
    rw [Ml_sum, ln]
    simpa only [zero_add] using this

/-! ### Chains of boxes -/
section
variable {N : ℕ} {one : Rw → ℕ → Bool}
theorem run_cons (st : St) (A : List ℕ) (l : List St) (n F X X' : ℕ) : run one N n F A (st :: l) X X' =
    and2 (and2 (Nat.blt st.cut 4096) (and2 (Nat.blt st.u N) (and2 (Nat.blt st.v N) (dartF st.u st.v n F))))
     (Bool.rec (motive := fun _ => Bool)
      (and2 (one st.C (salt (put X (ix st.u st.v) (Bool.rec (motive := fun _ => Nat) (low (fld X (ix st.u st.v)) st.cut) (high (fld X (ix st.u st.v)) st.cut) (Nat.beq st.s 1))) (Nat.add st.cut (Nat.mul 4096 (ix st.u st.v)))))
        (run one N n F A l (putO X n F st.u st.v (Bool.rec (motive := fun _ => Nat) (high (fld X (ix st.u st.v)) st.cut) (low (fld X (ix st.u st.v)) st.cut) (Nat.beq st.s 1)) A) X'))
      (and2 (one st.C (salt (putO X n F st.u st.v (Bool.rec (motive := fun _ => Nat) (low (fld X (ix st.u st.v)) st.cut) (high (fld X (ix st.u st.v)) st.cut) (Nat.beq st.s 1)) A) (Nat.add st.cut (Nat.mul 4096 (ix st.u st.v)))))
        (run one N n F A l (put X (ix st.u st.v) (Bool.rec (motive := fun _ => Nat) (high (fld X (ix st.u st.v)) st.cut) (low (fld X (ix st.u st.v)) st.cut) (Nat.beq st.s 1))) X'))
      (Nat.beq st.g 1)) := by
  unfold run; simp -implicitDefEqProofs only [force_id]

open Hull27
variable [NeZero N] {F : ℕ}
/-- a certificate for the whole box -/
theorem empty {c0 : ℝ} (one_ok : ∀ C Z s0, one C (salt Z s0) = true → ∀ (Y : Fin N → V) s, Sep c0 Y → ¬ Rz c0 (triples N F) Z Y s) {C : Rw} {X s0 : ℕ} (h : one C (salt X s0) = true) :
    Into c0 (triples N F) X [] := .empty (one_ok C X s0 h)
end
end Tammes.CertK.Row
#print axioms Tammes.CertK.Row.one_sound
