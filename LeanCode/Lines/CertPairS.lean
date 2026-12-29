import Lines.CertPairK
import Tammes.CertRow

/-! # What an accepted paired certificate says about its numbers

The lanes of `Lines/CertPairK.lean` read as integers: `faces_spec` (the bounds of the faces), `edges_spec` (the multipliers of the convexity are not negative), `total_spec` (the sum). The proofs follow
`Tammes/CertRow.lean`; new are the two lanes of `b` for an edge, the terms `a x` at the ends of the intervals and the path rows. -/

noncomputable section
namespace Lines.Pair
open Tammes Tammes.CertK Tammes.CertK.Row
open Tammes.FaceK (force and2)
open Tammes.CertK.Blk (Sd Bk ins Good eW eb en eq bit ab sW sq sb co nth pos blt_no)
attribute [-simp] Finset.sum_boole

/-! ### A side as a number of the old format -/
/-- `W`, `n`, `q` at the place `i`, `b` at the place `j` -/
def Ep (C : Rw) (i j : ℕ) : ℕ := Eo ⟨C.w, C.W >>> i, C.b >>> j, C.n >>> i, C.q >>> i, C.M, C.X⟩ 0
theorem vW0 (W i : ℕ) : vW (W >>> i) 0 = vW W i := by unfold vW; rfl
theorem vb0 (W i : ℕ) : vb (W >>> i) 0 = vb W i := by unfold vb; rfl
theorem sg0 (W i : ℕ) : sg (W >>> i) 0 = sg W i := by unfold sg; rfl
section
variable (C : Rw) (i j : ℕ)
theorem eW_Ep : eW (Ep C i j) = vW C.W i := (eW_Eo _ 0).trans (vW0 _ _)
theorem eb_Ep : eb (Ep C i j) = vb C.b j := (eb_Eo _ 0).trans (vb0 _ _)
theorem en_Ep : en (Ep C i j) = vb C.n i := (en_Eo _ 0).trans (vb0 _ _)
theorem eq_Ep : eq (Ep C i j) = vb C.q i := (eq_Eo _ 0).trans (vb0 _ _)
theorem bW_Ep : bit (Ep C i j) 2147483648 = !sg C.W i := (bW_Eo _ 0).trans (congrArg _ (sg0 _ _))
theorem bb_Ep : bit (Ep C i j) 4294967296 = !sg C.b j := (bb_Eo _ 0).trans (congrArg _ (sg0 _ _))
theorem bq_Ep : bit (Ep C i j) 8589934592 = !sg C.q i := (bq_Eo _ 0).trans (congrArg _ (sg0 _ _))
theorem ab_Ep : ab (Ep C i j) = (vW C.W i + vb C.b j) + (vb C.n i + vb C.q i) := by
  show (eW _ + eb _) + (en _ + eq _) = _; rw [eW_Ep, eb_Ep, en_Ep, eq_Ep]
end
/-- a signed number of a lane -/
def zW (W i : ℕ) : ℤ := if sg W i = true then -(vW W i : ℤ) else vW W i
def zb (W i : ℕ) : ℤ := if sg W i = true then -(vb W i : ℤ) else vb W i
theorem co_Ep (C : Rw) (i j : ℕ) : co (Ep C i j) 1 = (zW C.W i, (vb C.n i : ℤ), zb C.q i, zb C.b j) := by
  unfold co zW zb
  rw [eW_Ep, eb_Ep, en_Ep, eq_Ep, bW_Ep, bb_Ep, bq_Ep]
  cases sg C.W i <;> cases sg C.b j <;> cases sg C.q i <;> rfl

theorem side_val (C : Rw) (i j : ℕ) (f : (Sd → ℕ) → Bool) : ∃ h : Sd → ℕ, side C i j f = f h ∧ ∀ T, h T =
    eW (Ep C i j) * (if bit (Ep C i j) 2147483648 = true then T.AU else T.AL) + eb (Ep C i j) * (if (Nat.beq 1 1 = true ↔ bit (Ep C i j) 4294967296 = true) then T.XU else T.XL)
      + en (Ep C i j) * T.NU + eq (Ep C i j) * (if bit (Ep C i j) 8589934592 = true then T.QU else T.QL) := by
  rw [eW_Ep, eb_Ep, en_Ep, eq_Ep, bW_Ep, bb_Ep, bq_Ep]
  unfold side uP uN ub
  cases sg C.W i <;> cases sg C.b j <;> cases sg C.q i <;>
    exact ⟨_, rfl, fun T => by simp [v0, v1, v2, v3, v4, v5, v6, v7, add_assoc]⟩

variable {c0 : ℝ}
theorem face_sound {m : ℕ} {l d : List ℕ} {L : List Bk} (H : Good c0 m l d L) {C : Rw} {t : Fq} {A M x0 x1 x2 : ℕ} (h0 : x0 < 16777216) (h1 : x1 < 16777216) (h2 : x2 < 16777216)
    (hA : A = ab (Ep C t.i t.bi) + (ab (Ep C t.j t.bj) + ab (Ep C t.l t.bl))) (a : A ≤ 65535) (b : 17179869184 ≤ M + 262144 * A)
    (h : face C t (51539607551 - (M + 262144 * A)) x0 x1 x2 L = true) :
    BoxBound c0 x0 x1 x2 (co (Ep C t.i t.bi) 1) (co (Ep C t.j t.bj) 1) (co (Ep C t.l t.bl) 1) ((M : ℤ) - 17179869184) := by
  subst hA
  refine Blk.face_ok H h0 h1 h2 ?_
  unfold Blk.face
  simp only [fast_force, and2_iff]
  refine ⟨Nat.ble_eq_true_of_le a, Nat.ble_eq_true_of_le b, ?_⟩
  unfold face at h
  obtain ⟨g0, e0, k0⟩ := side_val C t.i t.bi fun g0 => side C t.j t.bj fun g1 => side C t.l t.bl fun g2 =>
    loop g0 g1 g2 (51539607551 - (M + 262144 * (ab (Ep C t.i t.bi) + (ab (Ep C t.j t.bj) + ab (Ep C t.l t.bl))))) x0 x1 x2 L
  obtain ⟨g1, e1, k1⟩ := side_val C t.j t.bj fun g1 => side C t.l t.bl fun g2 =>
    loop g0 g1 g2 (51539607551 - (M + 262144 * (ab (Ep C t.i t.bi) + (ab (Ep C t.j t.bj) + ab (Ep C t.l t.bl))))) x0 x1 x2 L
  obtain ⟨g2, e2, k2⟩ := side_val C t.l t.bl fun g2 =>
    loop g0 g1 g2 (51539607551 - (M + 262144 * (ab (Ep C t.i t.bi) + (ab (Ep C t.j t.bj) + ab (Ep C t.l t.bl))))) x0 x1 x2 L
  rw [e0, e1, e2] at h
  obtain ⟨g0', e0', k0'⟩ := Blk.side_spec (Ep C t.i t.bi) 1 fun g0 => Blk.side (Ep C t.j t.bj) 1 fun g1 => Blk.side (Ep C t.l t.bl) 1 fun g2 =>
    Blk.loop (fun k => Nat.add (g0 k.a) (Nat.add (g1 k.b) (g2 k.c))) (Nat.sub 51539607551 (Nat.add M (Nat.mul 262144 (Nat.add (ab (Ep C t.i t.bi)) (Nat.add (ab (Ep C t.j t.bj)) (ab (Ep C t.l t.bl))))))) x0 x1 x2 L
  obtain ⟨g1', e1', k1'⟩ := Blk.side_spec (Ep C t.j t.bj) 1 fun g1 => Blk.side (Ep C t.l t.bl) 1 fun g2 =>
    Blk.loop (fun k => Nat.add (g0' k.a) (Nat.add (g1 k.b) (g2 k.c))) (Nat.sub 51539607551 (Nat.add M (Nat.mul 262144 (Nat.add (ab (Ep C t.i t.bi)) (Nat.add (ab (Ep C t.j t.bj)) (ab (Ep C t.l t.bl))))))) x0 x1 x2 L
  obtain ⟨g2', e2', k2'⟩ := Blk.side_spec (Ep C t.l t.bl) 1 fun g2 =>
    Blk.loop (fun k => Nat.add (g0' k.a) (Nat.add (g1' k.b) (g2 k.c))) (Nat.sub 51539607551 (Nat.add M (Nat.mul 262144 (Nat.add (ab (Ep C t.i t.bi)) (Nat.add (ab (Ep C t.j t.bj)) (ab (Ep C t.l t.bl))))))) x0 x1 x2 L
  rw [e0', e1', e2']
  obtain rfl : g0' = g0 := funext fun T => (k0' T).trans (k0 T).symm
  obtain rfl : g1' = g1 := funext fun T => (k1' T).trans (k1 T).symm
  obtain rfl : g2' = g2 := funext fun T => (k2' T).trans (k2 T).symm
  exact h

/-! ### More about lanes -/
theorem lan_app {b : ℕ} : ∀ (n m : ℕ) (f : ℕ → ℕ), lan b (n + m) f = lan b n f + 2 ^ (b * n) * lan b m fun i => f (n + i)
  | 0, m, f => by show lan b (0 + m) f = 0 + 2 ^ (b * 0) * _; rw [Nat.mul_zero, pow_zero, one_mul, zero_add, zero_add]; exact lan_congr fun i _ => by rw [zero_add]
  | n + 1, m, f => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    show f 0 + 2 ^ b * lan b (n + m) (fun i => f (i + 1)) = (f 0 + 2 ^ b * lan b n fun i => f (i + 1)) + _
    rw [lan_app n m, show b * (n + 1) = b + b * n by ring, pow_add, mul_add, mul_assoc, add_assoc]
    congr 4; exact lan_congr fun i _ => by rw [show n + i + 1 = n + 1 + i by omega]
theorem lan_lt {b : ℕ} : ∀ {n : ℕ} {f : ℕ → ℕ}, (∀ i < n, f i < 2 ^ b) → lan b n f < 2 ^ (b * n)
  | 0, _, _ => by show 0 < 2 ^ (b * 0); simp
  | n + 1, f, h => by
    have a := h 0 (by omega)
    have c := lan_lt (n := n) (f := fun i => f (i + 1)) fun i hi => h (i + 1) (by omega)
    show f 0 + 2 ^ b * lan b n (fun i => f (i + 1)) < _
    rw [show b * (n + 1) = b + b * n by ring, pow_add]
    have : 2 ^ b * (lan b n (fun i => f (i + 1)) + 1) ≤ 2 ^ b * 2 ^ (b * n) := Nat.mul_le_mul_left _ c
    rw [mul_add, mul_one] at this; omega
theorem plc_eq : ∀ k n : ℕ, plc k n = lan 20 n fun i => 64 + 24 * (k + i)
  | _, 0 => rfl
  | k, n + 1 => by
    show (64 + 24 * k) + 2 ^ 20 * plc (k + 1) n = (64 + 24 * (k + 0)) + 2 ^ 20 * _
    rw [plc_eq (k + 1) n]; congr 2; exact lan_congr fun i _ => by rw [show k + 1 + i = k + (i + 1) by omega]
/-- `J D`: 1 in the lanes of all sides -/
theorem JD (E : ℕ) : lanes 20 1 E * (1 + 2 ^ (20 * E)) = lan 20 (E + E) fun _ => 1 := by rw [lanes_eq, lan_app]; ring

/-! ### All faces -/
variable {n F : ℕ} {EL : List (ℕ × ℕ)} {C : Rw}
/-- the lanes of the absolute values -/
theorem absS_eq (n F : ℕ) (EL : List (ℕ × ℕ)) (C : Rw) : absS C (mkMq n F EL) = lan 20 (EL.length + EL.length) fun j =>
    vb C.b (20 * j) + if j < EL.length then vW C.W (20 * j) + (vb C.n (20 * j) + vb C.q (20 * j)) else vW C.W (20 * (j - EL.length)) + (vb C.n (20 * (j - EL.length)) + vb C.q (20 * (j - EL.length))) := by
  set E := EL.length with hE
  show (C.b &&& (16383 * (lanes 20 1 E * (1 + 2 ^ (20 * E))))) + (1 + 2 ^ (20 * E)) * ((C.W &&& (131071 * lanes 20 1 E)) + ((C.n &&& (16383 * lanes 20 1 E)) + (C.q &&& (16383 * lanes 20 1 E)))) = _
  rw [JD, lanes_eq, lan_mul, lan_mul, lan_mul, lan_and _ fun _ _ => by norm_num, lan_and _ fun _ _ => by norm_num, lan_and _ fun _ _ => by norm_num, lan_and _ fun _ _ => by norm_num, lan_add, lan_add]
  rw [← lan_add (E + E), lan_app E E (fun j => ite _ _ _)]
  have e1 : lan 20 E (fun j => if j < E then vW C.W (20 * j) + (vb C.n (20 * j) + vb C.q (20 * j)) else vW C.W (20 * (j - E)) + (vb C.n (20 * (j - E)) + vb C.q (20 * (j - E)))) =
      lan 20 E fun j => vW C.W (20 * j) + (vb C.n (20 * j) + vb C.q (20 * j)) := lan_congr fun j hj => if_pos hj
  have e2 : lan 20 E (fun i => if E + i < E then vW C.W (20 * (E + i)) + (vb C.n (20 * (E + i)) + vb C.q (20 * (E + i))) else vW C.W (20 * (E + i - E)) + (vb C.n (20 * (E + i - E)) + vb C.q (20 * (E + i - E)))) =
      lan 20 E fun j => vW C.W (20 * j) + (vb C.n (20 * j) + vb C.q (20 * j)) := lan_congr fun j hj => by rw [if_neg (by omega), show E + j - E = j by omega]
  rw [e1, e2, add_mul, one_mul]; rfl
theorem absS_get {e s : ℕ} (he : e < EL.length) (hs : s ≤ 1) :
    (absS C (mkMq n F EL) >>> (20 * (e + EL.length * s))) &&& 1048575 = ab (Ep C (20 * e) (20 * (e + EL.length * s))) := by
  have b (i j : ℕ) : vb C.b j + (vW C.W i + (vb C.n i + vb C.q i)) < 2 ^ 20 := by have := vW_lt C.W i; have := vb_lt C.b j; have := vb_lt C.n i; have := vb_lt C.q i; omega
  rw [absS_eq, and_mod20, show (1048576 : ℕ) = 2 ^ 20 by norm_num, lan_get (fun j _ => by split_ifs <;> exact b _ _) (by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl <;> omega), ab_Ep]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
  · rw [if_pos (by omega)]; simp only [Nat.mul_zero, Nat.add_zero]; ring
  · rw [if_neg (by omega), show e + EL.length * 1 - EL.length = e by omega]; ring

variable (C EL n) in
/-- the three sides of the triple `t` are bounded by `M` -/
def Bd (c0 : ℝ) (Z : ℕ) (t : ℕ × ℕ × ℕ) (M : ℤ) : Prop :=
  BoxBound c0 (fld Z (eidQ n EL t.1 t.2.1)) (fld Z (eidQ n EL t.2.1 t.2.2)) (fld Z (eidQ n EL t.2.2 t.1))
    (co (Ep C (20 * eidQ n EL t.1 t.2.1) (20 * (eidQ n EL t.1 t.2.1 + EL.length * sidQ n t.1 t.2.1))) 1)
    (co (Ep C (20 * eidQ n EL t.2.1 t.2.2) (20 * (eidQ n EL t.2.1 t.2.2 + EL.length * sidQ n t.2.1 t.2.2))) 1)
    (co (Ep C (20 * eidQ n EL t.2.2 t.1) (20 * (eidQ n EL t.2.2 t.1 + EL.length * sidQ n t.2.2 t.1))) 1) M
theorem sidQ_le (n x u : ℕ) : sidQ n x u ≤ 1 := by
  unfold sidQ; cases Nat.blt (Nat.mod x n) (Nat.mod u n) <;> cases Nat.blt x n <;> cases Nat.blt u n <;> decide
theorem stF_sound {T : T8} (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) {Z s0 k : ℕ} {t : ℕ × ℕ × ℕ} (e1 : eidQ n EL t.1 t.2.1 < EL.length) (e2 : eidQ n EL t.2.1 t.2.2 < EL.length)
    (e3 : eidQ n EL t.2.2 t.1 < EL.length) (h : stF T C (absS C (mkMq n F EL)) (salt Z s0) (mkFq n EL.length EL k t) = true) : Bd n EL C c0 Z t ((mf C.M (48 * k) : ℤ) - 17179869184) := by
  have hA : Af (absS C (mkMq n F EL)) (mkFq n EL.length EL k t) = ab (Ep C (20 * eidQ n EL t.1 t.2.1) (20 * (eidQ n EL t.1 t.2.1 + EL.length * sidQ n t.1 t.2.1))) +
      (ab (Ep C (20 * eidQ n EL t.2.1 t.2.2) (20 * (eidQ n EL t.2.1 t.2.2 + EL.length * sidQ n t.2.1 t.2.2))) +
        ab (Ep C (20 * eidQ n EL t.2.2 t.1) (20 * (eidQ n EL t.2.2 t.1 + EL.length * sidQ n t.2.2 t.1)))) := by
    rw [← absS_get (n := n) (F := F) e1 (sidQ_le ..), ← absS_get (n := n) (F := F) e2 (sidQ_le ..), ← absS_get (n := n) (F := F) e3 (sidQ_le ..)]; rfl
  obtain ⟨a, h⟩ := and2_iff.mp h
  obtain ⟨b, h⟩ := and2_iff.mp h
  unfold fields at h
  simp only [fast_force] at h
  obtain ⟨L, hL, h⟩ := pick_spec h
  obtain ⟨m, l, d, G⟩ := HT L hL
  have r := face_sound G (C := C) (t := mkFq n EL.length EL k t) (M := mf C.M (48 * k)) (fs_lt _ _) (fs_lt _ _) (fs_lt _ _) hA (Nat.le_of_ble_eq_true a) (Nat.le_of_ble_eq_true b) h
  have f1 : fs (salt Z s0) (mkFq n EL.length EL k t).u = fld Z (eidQ n EL t.1 t.2.1) := fs_salt _ _ _
  have f2 : fs (salt Z s0) (mkFq n EL.length EL k t).v = fld Z (eidQ n EL t.2.1 t.2.2) := fs_salt _ _ _
  have f3 : fs (salt Z s0) (mkFq n EL.length EL k t).w = fld Z (eidQ n EL t.2.2 t.1) := fs_salt _ _ _
  rw [f1, f2, f3] at r
  exact r
theorem faces_spec {T : T8} (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) {Z s0 : ℕ} : ∀ (l : List (ℕ × ℕ × ℕ)) (k : ℕ),
    (∀ t ∈ l, eidQ n EL t.1 t.2.1 < EL.length ∧ eidQ n EL t.2.1 t.2.2 < EL.length ∧ eidQ n EL t.2.2 t.1 < EL.length) →
    faces T C (salt Z s0) (mkG n EL.length EL k l) (absS C (mkMq n F EL)) = true → ∀ p ∈ l.zip (Ml C k l), Bd n EL C c0 Z p.1 p.2
  | [], _, _, _, p, hp => by simp at hp
  | t :: l, k, e, h, p, hp => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    rw [Ml, List.zip_cons_cons] at hp
    obtain ⟨a, b, c⟩ := e t (List.mem_cons_self ..)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact stF_sound HT a b c h1
    · exact faces_spec HT l (k + 1) (fun t ht => e t (List.mem_cons_of_mem _ ht)) h2 p hp

/-! ### The edges -/
theorem absE_nth (n _i : ℕ) : ∀ (EL : List (ℕ × ℕ)) (i : ℕ), nth (0, 0) (absE n EL) i = ((nth (0, 0) EL i).1, (nth (0, 0) EL i).2 % n)
  | [], i => by show (0, 0) = (0, 0 % n); rw [Nat.zero_mod]
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => absE_nth n i l i
variable (C EL n) in
/-- the number `n0` of the edge `i` -/
def nz (i : ℕ) : ℤ := zW C.W (20 * i) - wv C (nth (0, 0) EL i).1 - wv C ((nth (0, 0) EL i).2 % n)
theorem sW_Eo (C : Rw) (p : ℕ) : sW (Eo C p) = zW C.W p := by unfold sW zW; rw [eW_Eo, bW_Eo]; cases sg C.W p <;> rfl
theorem sq_Eo (C : Rw) (p : ℕ) : Blk.sq (Eo C p) = zb C.q p := by unfold Blk.sq zb; rw [eq_Eo, bq_Eo]; cases sg C.q p <;> rfl

theorem edges_spec (hE : ∀ i < EL.length, (nth (0, 0) EL i).1 < n ∧ (nth (0, 0) EL i).2 % n < n) (hL : EL.length ≤ 128) {Z s0 : ℕ} (h : edges C (mkMq n F EL) (salt Z s0) = true)
    (i : ℕ) (hi : i < EL.length) : polyOK (nz n EL C i) (vb C.n (20 * i)) (zb C.q (20 * i)) (fld Z i) = true := by
  have ln : (absE n EL).length = EL.length := List.length_map ..
  have hE' : ∀ i < (absE n EL).length, (nth (0, 0) (absE n EL) i).1 < n ∧ (nth (0, 0) (absE n EL) i).2 < n := fun i hi => by rw [absE_nth n i]; exact hE i (ln ▸ hi)
  have n0 : n0s C (mkMq n F EL) = lan 20 EL.length (dg C (absE n EL)) := by
    have := Row.n0s_eq (C := C) (N := n) (F := F) hE'
    have e : Row.n0s C (mkMr n F (absE n EL)) = (2 * posW C.W (lanes 20 1 (absE n EL).length) + 557056 * lanes 20 1 (absE n EL).length) -
      ((C.W &&& (131071 * lanes 20 1 (absE n EL).length)) + sumV (mus (absE n EL) 0 n) C.w) := rfl
    rw [e, ln] at this; exact this
  have dv : ∀ i, ((dg C (absE n EL) i : ℕ) : ℤ) = 524288 + nz n EL C i := fun i => by rw [dg_val, sW_Eo, absE_nth n i]; rfl
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  have h1 : ((n0s C (mkMq n F EL) &&& C.q) &&& (524288 * lanes 20 1 EL.length)) ||| bitX C.X = 524288 * lanes 20 1 EL.length := Nat.eq_of_beq_eq_true h1
  rw [n0, lanes_eq, lan_mul] at h1
  have b := congrArg (fun a => a.testBit (20 * i + 19)) h1
  simp only [Nat.testBit_or, Nat.testBit_and, lan_bit (fun _ _ => by norm_num : ∀ j < EL.length, 524288 * 1 < 2 ^ 20) hi (show 19 < 20 by norm_num),
    lan_bit (fun j _ => dg_lt C (absE n EL) j) hi (show 19 < 20 by norm_num)] at b
  simp only [show (524288 * 1).testBit 19 = true by decide, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true] at b
  have e := dv i
  refine decide_eq_true ⟨.inl (Int.natCast_nonneg _), ?_⟩
  rcases b with ⟨b1, b2⟩ | b
  · have b1 : 524288 ≤ dg C (absE n EL) i := by
      have := dg_lt C (absE n EL) i
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff] at b1; omega
    have b2 : sg C.q (20 * i) = false := (sg_iff _ _).mpr (by rw [Nat.testBit_shiftRight]; exact b2)
    have q0 : 0 ≤ zb C.q (20 * i) := by unfold zb; rw [b2, if_neg (by decide)]; exact Int.natCast_nonneg _
    have n0 : 0 ≤ nz n EL C i := by omega
    constructor <;> positivity
  · obtain ⟨j, hj, ej⟩ := bitX_spec b
    obtain rfl : j = 20 * i := by omega
    have all : ∀ X : List ℕ, (List.rec (motive := fun _ => Bool) true (fun i _ ih => and2 (endE C (mkMq n F EL) (salt Z s0) i) ih) X : Bool) = true → ∀ j ∈ X, endE C (mkMq n F EL) (salt Z s0) j = true := by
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
    have a : pol2 C ((n0s C (mkMq n F EL) >>> (20 * i)) &&& 1048575) (fs (salt Z s0) ((plc 0 EL.length >>> (20 * i)) &&& 1048575)) (20 * i) = true := a
    have pl : ∀ k < EL.length, 64 + 24 * (0 + k) < 2 ^ 20 := fun k hk => by omega
    rw [n0, plc_eq, and_mod20, and_mod20, show (1048576 : ℕ) = 2 ^ 20 by norm_num, lan_get (fun j _ => dg_lt C (absE n EL) j) hi, lan_get pl hi, fs_salt, zero_add] at a
    obtain ⟨a1, a2⟩ := and2_iff.mp a
    exact ⟨pol_spec e a1, pol_spec e a2⟩
end Lines.Pair
