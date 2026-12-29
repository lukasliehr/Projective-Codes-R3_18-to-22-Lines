import Lines.CtfPlaceF
import Lines.CtfLaneF

/-! # The test of a face from coarse to fine: soundness

`TrGood c0 T`: a face that the tree `T` accepts satisfies its bound for all tiles. `good_of_wf`: this holds if the kernel check `wf` accepts the tree with a shape `S`, for tables `Gs` with
`K m u = U`. Inside: `Settled w`: the bound holds for the tiles with a place in the region `w`; `Has e`: the number `e` has the highest bit of the lane of every node of a block that fails. -/

noncomputable section
namespace Lines.Ctf
open Tammes Tammes.CertK Tammes.CertK.Row
open Tammes.FaceK (force and2 nd)
open Tammes.Grid (ndv4 Cells PlaceOf)
open Tammes.CertK.Blk (rd Sd Bk SdOk ofB ofB_add ofB_mul eW eb en eq bit ab co sv_val side_pack lane bit35 bit17 kf_in fl_lt cst fl mg)

/-- the facts about a table that are not in the kernel check `wf`; `U` is the same for all tables -/
structure GOk (c0 U : ℝ) (G : Gd) : Prop where
  cells : ∃ u : ℝ, (G.K : ℝ) * G.m * u = U ∧ Cells c0 G.K G.m u G.l
  len : G.l.length = G.K + 1
  sl : Small (G.m + 1) G.l
  dil : Dil (G.m + 1) G.l G.d

/-- the function of a side -/
def IsSide (E : ℕ) (g : Sd → ℕ) : Prop := ∀ T, g T = eW E * (if bit E 2147483648 = true then T.AU else T.AL) + eb E * (if (Nat.beq 1 1 = true ↔ bit E 4294967296 = true) then T.XU else T.XL)
      + en E * T.NU + eq E * (if bit E 8589934592 = true then T.QU else T.QL)
/-- **A face that the tree accepts satisfies its bound.** -/
def TrGood (c0 : ℝ) (T : Tr) : Prop := ∀ (E0 E1 E2 M f0 f1 f2 : ℕ) (g0 g1 g2 : Sd → ℕ), IsSide E0 g0 → IsSide E1 g1 → IsSide E2 g2 → f0 < 16777216 → f1 < 16777216 → f2 < 16777216 →
  ab E0 + (ab E1 + ab E2) ≤ 65535 → 17179869184 ≤ M + 262144 * (ab E0 + (ab E1 + ab E2)) →
  tr (bad g0 g1 g2 (51539607551 - (M + 262144 * (ab E0 + (ab E1 + ab E2)))) f0 f1 f2) T 0 = true → BoxBound c0 f0 f1 f2 (co E0 1) (co E1 1) (co E2 1) ((M : ℤ) - 17179869184)

section face
variable {c0 U : ℝ} {E0 E1 E2 M f0 f1 f2 : ℕ}

variable (E0 E1 E2 M f0 f1 f2) in
/-- the node counts for the intervals and is above the bound -/
def Vio (G : Gd) (k i j : ℕ) : Prop := i + j ≤ G.m ∧ KF G.l (G.m + 1) k i f0 ∧ KF G.l (G.m + 1) k j f1 ∧ KF G.l (G.m + 1) k (G.m - i - j) f2 ∧
  (M : ℤ) - 17179869184 < ndv4 (G.l.getD k 0) i (co E0 1) + ndv4 (G.l.getD k 0) j (co E1 1) + ndv4 (G.l.getD k 0) (G.m - i - j) (co E2 1)

/-- the lane of an interval -/
theorem iv_bit {n : ℕ} {l d : List ℕ} {J : List (ℕ × ℕ × ℕ)} {p : ℕ × ℕ × ℕ → ℕ} {T : Sd} (S : SdOk l d J p T) (H : Dil n l d) {o f h : ℕ} (ho : o = ofB (J.map fun _ => 1)) (hf : f < 16777216)
    {t : ℕ} (ht : t < J.length) (hk : (J[t]).1 < l.length) (hi : p J[t] < n) (K : KF l n (J[t]).1 (p J[t]) f) (hh : h.testBit (36 * t + 35) = true) :
    (iv f o h T).testBit (36 * t + 35) = true := by
  have e : fl f o T.R = ofB (J.map fun x => rd (d.getD x.1 0) (p x) + cst f * 1) := by
    show T.R + cst f * o = _
    rw [S.R, ho, ofB_mul, ofB_add]
  have k := kf_in H hk hi hf K
  have b {c : ℕ} (hc : c < 36) (z : (rd (d.getD (J[t]).1 0) (p J[t]) + cst f).testBit c = true) : (fl f o T.R).testBit (36 * t + c) = true := by
    rw [e, lane (fun x _ => by rw [mul_one]; exact fl_lt hf) ht hc, mul_one]; exact z
  show ((fl f o T.R &&& (fl f o T.R) <<< 18) &&& h).testBit _ = true
  rw [Nat.testBit_and, Nat.testBit_and, hh, b (by norm_num) k.2.2, Nat.testBit_shiftLeft, show 36 * t + 35 - 18 = 36 * t + 17 by omega, b (by norm_num) k.2.1]
  simp

variable {g0 g1 g2 : Sd → ℕ}
/-- **a failing node has the highest bit of its lane in `bad`** -/
theorem bad_bit (q0 : IsSide E0 g0) (q1 : IsSide E1 g1) (q2 : IsSide E2 g2) (h0 : f0 < 16777216) (h1 : f1 < 16777216) (h2 : f2 < 16777216)
    (a : ab E0 + (ab E1 + ab E2) ≤ 65535) (b : 17179869184 ≤ M + 262144 * (ab E0 + (ab E1 + ab E2)))
    {G : Gd} (H : GOk c0 U G) {k i j q p r : ℕ} (hk : k + q ≤ G.K) (hi : i + p ≤ G.m) (hj : j + r ≤ G.m) {B : Bk} (S : BkR G.m G.l G.d k i j q p r B)
    {x y z : ℕ} (hx : x ≤ q) (hy : y ≤ p) (hz : z ≤ r) (V : Vio E0 E1 E2 M f0 f1 f2 G (k + x) (i + y) (j + z)) :
    (bad g0 g1 g2 (51539607551 - (M + 262144 * (ab E0 + (ab E1 + ab E2)))) f0 f1 f2 B).testBit (36 * lnB p r x y z + 35) = true := by
  obtain ⟨V0, K0, K1, K2, V1⟩ := V
  obtain ⟨ht, et⟩ := Nd_get (k := k) (i := i) (j := j) hx hy hz
  have hl := H.len
  have kl : k + x < G.l.length := by omega
  have r0 := mg kl
  have hib : B.hi.testBit (36 * lnB p r x y z + 35) = true := by
    rw [S.hi, S.one, ofB_mul, lane (fun x _ => by norm_num) ht (by norm_num)]; decide
  have i0 := iv_bit S.a H.dil S.one h0 ht (by rw [et]; exact kl) (by rw [et]; show i + y < _; omega) (by rw [et]; exact K0) hib
  have i1 := iv_bit S.b H.dil S.one h1 ht (by rw [et]; exact kl) (by rw [et]; show j + z < _; omega) (by rw [et]; exact K1) hib
  have i2 := iv_bit S.c H.dil S.one h2 ht (by rw [et]; exact kl) (by rw [et]; show G.m - (i + y) - (j + z) < _; omega) (by rw [et]; exact K2) (S.fu x hx y hy z hz V0)
  have e : bad g0 g1 g2 (51539607551 - (M + 262144 * (ab E0 + (ab E1 + ab E2)))) f0 f1 f2 B =
      ((g0 B.a + (51539607551 - (M + 262144 * (ab E0 + (ab E1 + ab E2)))) * B.one) + (g1 B.b + g2 B.c)) &&& (iv f0 B.one B.hi B.a &&& (iv f1 B.one B.hi B.b &&& iv f2 B.one B.fu B.c)) := rfl
  rw [e, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, i0, i1, i2, q0, q1, q2, side_pack S.a, side_pack S.b, side_pack S.c, S.one, ofB_mul, ofB_add, ofB_add, ofB_add]
  have lt : ∀ t ∈ Nd k i j q p r, Blk.sv E0 1 (G.l.getD t.1 0) t.2.1 + (51539607551 - (M + 262144 * (ab E0 + (ab E1 + ab E2)))) * 1 +
      (Blk.sv E1 1 (G.l.getD t.1 0) t.2.2 + Blk.sv E2 1 (G.l.getD t.1 0) (G.m - t.2.1 - t.2.2)) < 68719476736 := fun t ht => by
    obtain ⟨m0, m1, m2⟩ := Nd_mem ht
    have rt := mg (L := G.l) (show t.1 < G.l.length by omega)
    have u0 := (sv_val H.sl rt (show t.2.1 < G.m + 1 by omega) E0 1).2
    have u1 := (sv_val H.sl rt (show t.2.2 < G.m + 1 by omega) E1 1).2
    have u2 := (sv_val H.sl rt (show G.m - t.2.1 - t.2.2 < G.m + 1 by omega) E2 1).2
    omega
  rw [lane lt ht (by norm_num), (bit35 (lt _ (List.getElem_mem ht))).mpr]
  · rfl
  rw [et]
  simp only
  have v0 := (sv_val H.sl r0 (show i + y < G.m + 1 by omega) E0 1).1
  have v1 := (sv_val H.sl r0 (show j + z < G.m + 1 by omega) E1 1).1
  have v2 := (sv_val H.sl r0 (show G.m - (i + y) - (j + z) < G.m + 1 by omega) E2 1).1
  omega

/-! ### Regions -/
/-- the place lies in the region -/
def In (KK MM : ℕ) (w : Rg) (y b0 b1 : ℝ) : Prop := ((w.k0 : ℝ) ≤ KK * y ∧ KK * y ≤ w.k1) ∧ ((w.i0 : ℝ) ≤ MM * b0 ∧ MM * b0 ≤ w.i1) ∧ (w.j0 : ℝ) ≤ MM * b1 ∧ MM * b1 ≤ w.j1
variable (c0 U E0 E1 E2 M f0 f1 f2) in
/-- the bound holds for the tiles with a place in the region -/
def Settled (KK MM : ℕ) (w : Rg) : Prop := ∀ R a0 a1 a2 y b0 b1 b2 : ℝ, PlaceOf c0 U R a0 a1 a2 y b0 b1 b2 → In KK MM w y b0 b1 → InF f0 (xs c0 R a0) → InF f1 (xs c0 R a1) → InF f2 (xs c0 R a2) →
  Tammes.side c0 (co E0 1).1 (co E0 1).2.1 (co E0 1).2.2.1 (co E0 1).2.2.2 R a0 + Tammes.side c0 (co E1 1).1 (co E1 1).2.1 (co E1 1).2.2.1 (co E1 1).2.2.2 R a1
    + Tammes.side c0 (co E2 1).1 (co E2 1).2.1 (co E2 1).2.2.1 (co E2 1).2.2.2 R a2 ≤ (((M : ℤ) - 17179869184 : ℤ) : ℝ) / 2 ^ 16

theorem al1_spec {a s n x0 x1 : ℕ} (h : al1 a s n x0 x1 = true) : a * (x0 / a) = x0 ∧ a * (x1 / a) = x1 ∧ x0 / a < x1 / a ∧ s ≤ x0 / a ∧ x1 / a ≤ s + n := by
  unfold al1 at h
  simp only [and2_iff] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, Nat.le_of_ble_eq_true h.2.2.1, Nat.le_of_ble_eq_true h.2.2.2.1, Nat.le_of_ble_eq_true h.2.2.2.2⟩
/-- an interval in the units of the table -/
theorem unit_iv {K KK a x0 x1 : ℕ} (e : K * a = KK) (e0 : a * (x0 / a) = x0) (e1 : a * (x1 / a) = x1) (lt : x0 / a < x1 / a) {y : ℝ} (h0 : (x0 : ℝ) ≤ KK * y) (h1 : KK * y ≤ x1) :
    ((x0 / a : ℕ) : ℝ) ≤ K * y ∧ K * y ≤ ((x1 / a : ℕ) : ℝ) := by
  have a0 : 0 < a := by rcases Nat.eq_zero_or_pos a with rfl | h
                        · simp at lt
                        · exact h
  have a' : (0 : ℝ) < a := by exact_mod_cast a0
  rw [← e] at h0 h1
  rw [← e0] at h0; rw [← e1] at h1
  push_cast at h0 h1
  constructor
  · refine le_of_mul_le_mul_left ?_ a'; linarith
  · refine le_of_mul_le_mul_left ?_ a'; linarith

variable {KK MM : ℕ}
/-- a table that is nested in `KK`, `MM` -/
def Nest (KK MM : ℕ) (G : Gd) : Prop := G.K * (KK / G.K) = KK ∧ G.m * (MM / G.m) = MM
/-- **a region without failing node is settled** -/
theorem settled_of {G : Gd} (H : GOk c0 U G) (N : Nest KK MM G) {b : Bs} (hb : b.k + b.q ≤ G.K ∧ b.i + b.p ≤ G.m ∧ b.j + b.r ≤ G.m) {w : Rg} (al : alK KK MM G b w = true)
    (V : ∀ x ≤ b.q, ∀ y ≤ b.p, ∀ z ≤ b.r, w.k0 / (KK / G.K) - b.k ≤ x ∧ x ≤ w.k1 / (KK / G.K) - b.k → w.i0 / (MM / G.m) - b.i ≤ y ∧ y ≤ w.i1 / (MM / G.m) - b.i →
      w.j0 / (MM / G.m) - b.j ≤ z ∧ z ≤ w.j1 / (MM / G.m) - b.j → ¬ Vio E0 E1 E2 M f0 f1 f2 G (b.k + x) (b.i + y) (b.j + z)) :
    Settled c0 U E0 E1 E2 M f0 f1 f2 KK MM w := by
  have al : and2 (al1 (KK / G.K) b.k b.q w.k0 w.k1) (and2 (al1 (MM / G.m) b.i b.p w.i0 w.i1) (al1 (MM / G.m) b.j b.r w.j0 w.j1)) = true := al
  simp only [and2_iff] at al
  obtain ⟨A, B, C⟩ := al
  obtain ⟨A0, A1, A2, A3, A4⟩ := al1_spec A
  obtain ⟨B0, B1, B2, B3, B4⟩ := al1_spec B
  obtain ⟨C0, C1, C2, C3, C4⟩ := al1_spec C
  obtain ⟨u, hu, ce⟩ := H.cells
  intro R a0 a1 a2 y b0 b1 b2 P I x0 x1 x2
  obtain ⟨⟨Y0, Y1⟩, ⟨Z0, Z1⟩, W0, W1⟩ := I
  obtain ⟨Y0, Y1⟩ := unit_iv N.1 A0 A1 A2 Y0 Y1
  obtain ⟨Z0, Z1⟩ := unit_iv N.2 B0 B1 B2 Z0 Z1
  obtain ⟨W0, W1⟩ := unit_iv N.2 C0 C1 C2 W0 W1
  refine Tammes.Grid.cell_ok ce hu H.len A2 (by omega) B2 (by omega) C2 (by omega) (fun k k0 k1 i i0 i1 j j0 j1 c e K0 K1 K2 => ?_) P Y0 Y1 Z0 Z1 W0 W1 x0.bd x1.bd x2.bd
  obtain rfl : c = G.m - i - j := by omega
  have := V (k - b.k) (by omega) (i - b.i) (by omega) (j - b.j) (by omega) (by omega) (by omega) (by omega)
  rw [show b.k + (k - b.k) = k by omega, show b.i + (i - b.i) = i by omega, show b.j + (j - b.j) = j by omega] at this
  by_contra h
  exact this ⟨by omega, keep_KF K0, keep_KF K1, keep_KF K2, not_le.mp h⟩

/-- the two sides of a cut -/
theorem in_cut {w : Rg} {y b0 b1 : ℝ} (a c : ℕ) (h : In KK MM w y b0 b1) : In KK MM (w.low a c) y b0 b1 ∨ In KK MM (w.upp a c) y b0 b1 := by
  obtain ⟨k0, k1, i0, i1, j0, j1⟩ := w
  obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩, h4, h5⟩ := h
  match a with
  | 0 => exact (le_total (KK * y) c).imp (fun e => ⟨⟨h0, e⟩, ⟨h2, h3⟩, h4, h5⟩) fun e => ⟨⟨e, h1⟩, ⟨h2, h3⟩, h4, h5⟩
  | 1 => exact (le_total (MM * b0) c).imp (fun e => ⟨⟨h0, h1⟩, ⟨h2, e⟩, h4, h5⟩) fun e => ⟨⟨h0, h1⟩, ⟨e, h3⟩, h4, h5⟩
  | a + 2 => exact (le_total (MM * b1) c).imp (fun e => ⟨⟨h0, h1⟩, ⟨h2, h3⟩, h4, e⟩) fun e => ⟨⟨h0, h1⟩, ⟨h2, h3⟩, e, h5⟩
/-- nothing above the cut -/
theorem in_lo {w : Rg} {a c : ℕ} (lo : loK MM w a c = true) {y b0 b1 b2 : ℝ} (s : 0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2 ∧ b0 + b1 + b2 = 1) (h : In KK MM w y b0 b1) : In KK MM (w.low a c) y b0 b1 := by
  rcases in_cut a c h with h | h'
  · exact h
  obtain ⟨k0, k1, i0, i1, j0, j1⟩ := w
  obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩, h4, h5⟩ := h
  have m0 : (0 : ℝ) ≤ MM := Nat.cast_nonneg _
  have su : MM * b0 + MM * b1 + MM * b2 = MM := by rw [← mul_add, ← mul_add, s.2.2.2, mul_one]
  have n2 : 0 ≤ MM * b2 := mul_nonneg m0 s.2.2.1
  match a, lo, h' with
  | 0, lo, _ => exact absurd (show false = true from lo) (by decide)
  | 1, lo, h' =>
    have l : MM ≤ c + j0 := Nat.le_of_ble_eq_true lo
    have l : (MM : ℝ) ≤ c + j0 := by exact_mod_cast l
    have h4 : (j0 : ℝ) ≤ MM * b1 := h4
    have := h'.2.1.1
    have : (c : ℝ) ≤ MM * b0 := this
    exact ⟨⟨h0, h1⟩, ⟨h2, by show MM * b0 ≤ (c : ℝ); linarith⟩, h4, h5⟩
  | a + 2, lo, h' =>
    have l : MM ≤ i0 + c := Nat.le_of_ble_eq_true lo
    have l : (MM : ℝ) ≤ i0 + c := by exact_mod_cast l
    have h2 : (i0 : ℝ) ≤ MM * b0 := h2
    have := h'.2.2.1
    have : (c : ℝ) ≤ MM * b1 := this
    exact ⟨⟨h0, h1⟩, ⟨h2, h3⟩, h4, by show MM * b1 ≤ (c : ℝ); linarith⟩

/-! ### The tree -/
variable (E0 E1 E2 M f0 f1 f2) in
/-- `e` has the bits of all failing nodes of the block -/
def Has (G : Gd) (b : Bs) (e : ℕ) : Prop := ∀ x ≤ b.q, ∀ y ≤ b.p, ∀ z ≤ b.r, Vio E0 E1 E2 M f0 f1 f2 G (b.k + x) (b.i + y) (b.j + z) → e.testBit (36 * lnB b.p b.r x y z + 35) = true
/-- a region is settled if its mask meets no failing node -/
theorem settled_mask {G : Gd} (H : GOk c0 U G) (N : Nest KK MM G) {b : Bs} (hb : b.k + b.q ≤ G.K ∧ b.i + b.p ≤ G.m ∧ b.j + b.r ≤ G.m) {w : Rg} {m e : ℕ} (al : alK KK MM G b w = true)
    (mk : mskK KK MM G b w m = true) (h : Has E0 E1 E2 M f0 f1 f2 G b e) (z : Nat.beq (Nat.land e m) 0 = true) : Settled c0 U E0 E1 E2 M f0 f1 f2 KK MM w := by
  refine settled_of H N hb al fun x hx y hy t ht ax ay at' V => ?_
  unfold mskK at mk
  simp only [fast_force] at mk
  have v := h x hx y hy t ht V
  have u : m.testBit (36 * lnB b.p b.r x y t + 35) = true := by
    rw [Nat.eq_of_beq_eq_true mk]; exact msk_bit hx hy ht ax ay at'
  have z : e &&& m = 0 := Nat.eq_of_beq_eq_true z
  have := congrArg (fun a => a.testBit (36 * lnB b.p b.r x y t + 35)) z
  simp only [Nat.testBit_and, u, v, Nat.zero_testBit] at this
  exact absurd this (by decide)

theorem gd_spec {f : Gd → Bool} : ∀ {Gs : List Gd} {g : ℕ}, gd Gs g f = true → ∃ G ∈ Gs, f G = true
  | [], g, h => by have h : false = true := h; exact absurd h (by decide)
  | G :: Gs, 0, h => ⟨G, List.mem_cons_self .., h⟩
  | G :: Gs, g + 1, h => by
    obtain ⟨G', a, b⟩ := gd_spec (Gs := Gs) (g := g) h
    exact ⟨G', List.mem_cons_of_mem _ a, b⟩

theorem tr_sound (q0 : IsSide E0 g0) (q1 : IsSide E1 g1) (q2 : IsSide E2 g2) (h0 : f0 < 16777216) (h1 : f1 < 16777216) (h2 : f2 < 16777216)
    (a : ab E0 + (ab E1 + ab E2) ≤ 65535) (b : 17179869184 ≤ M + 262144 * (ab E0 + (ab E1 + ab E2)))
    {Gs : List Gd} (HG : ∀ G ∈ Gs, GOk c0 U G ∧ Nest KK MM G) : ∀ (S : Sh) (T : Tr) (G : Gd) (bs : Bs) (w : Rg) (e : ℕ), G ∈ Gs → (bs.k + bs.q ≤ G.K ∧ bs.i + bs.p ≤ G.m ∧ bs.j + bs.r ≤ G.m) →
      wf KK MM Gs S T G bs w = true → Has E0 E1 E2 M f0 f1 f2 G bs e →
      tr (bad g0 g1 g2 (51539607551 - (M + 262144 * (ab E0 + (ab E1 + ab E2)))) f0 f1 f2) T e = true → Settled c0 U E0 E1 E2 M f0 f1 f2 KK MM w := by
  intro S
  induction S with
  | no =>
    intro T G bs w e _ _ W _ t
    match T, W, t with
    | .no, _, t => exact absurd (show false = true from t) (by decide)
    | .nd .., W, _ => exact absurd (show false = true from W) (by decide)
    | .sh .., W, _ => exact absurd (show false = true from W) (by decide)
    | .st .., W, _ => exact absurd (show false = true from W) (by decide)
  | nd ax c l r il ir =>
    intro T G bs w e hG hb W h t
    match T, W, t with
    | .no, W, _ => exact absurd (show false = true from W) (by decide)
    | .sh .., W, _ => exact absurd (show false = true from W) (by decide)
    | .st .., W, _ => exact absurd (show false = true from W) (by decide)
    | .nd m m' L R, W, t =>
      have W : and2 (and2 (alK KK MM G bs (w.low ax c)) (mskK KK MM G bs (w.low ax c) m)) (and2 (and2 (alK KK MM G bs (w.upp ax c)) (mskK KK MM G bs (w.upp ax c) m'))
        (and2 (wf KK MM Gs l L G bs (w.low ax c)) (wf KK MM Gs r R G bs (w.upp ax c)))) = true := W
      simp only [and2_iff] at W
      obtain ⟨⟨a1, k1⟩, ⟨a2, k2⟩, w1, w2⟩ := W
      obtain ⟨H, N⟩ := HG G hG
      set f := bad g0 g1 g2 (51539607551 - (M + 262144 * (ab E0 + (ab E1 + ab E2)))) f0 f1 f2 with hf
      have t : (Bool.rec (Bool.rec false (Bool.rec (tr f R e) true (Nat.beq (Nat.land e m') 0)) (tr f L e)) (tr f R e) (Nat.beq (Nat.land e m) 0) : Bool) = true := t
      have both : Settled c0 U E0 E1 E2 M f0 f1 f2 KK MM (w.low ax c) ∧ Settled c0 U E0 E1 E2 M f0 f1 f2 KK MM (w.upp ax c) := by
        cases z : Nat.beq (Nat.land e m) 0 with
        | true => rw [z] at t; exact ⟨settled_mask H N hb a1 k1 h z, ir R G bs _ e hG hb w2 h t⟩
        | false =>
          rw [z] at t
          cases zl : tr f L e with
          | false => rw [zl] at t; exact absurd (show false = true from t) (by decide)
          | true =>
            rw [zl] at t
            refine ⟨il L G bs _ e hG hb w1 h zl, ?_⟩
            cases z' : Nat.beq (Nat.land e m') 0 with
            | true => exact settled_mask H N hb a2 k2 h z'
            | false => rw [z'] at t; exact ir R G bs _ e hG hb w2 h t
      intro R a0 a1 a2 y b0 b1 b2 P I
      rcases in_cut ax c I with I | I
      · exact both.1 R a0 a1 a2 y b0 b1 b2 P I
      · exact both.2 R a0 a1 a2 y b0 b1 b2 P I
  | lo ax c s is =>
    intro T G bs w e hG hb W h t
    obtain ⟨l, W⟩ := and2_iff.mp (show and2 (loK MM w ax c) (wf KK MM Gs s T G bs (w.low ax c)) = true from W)
    intro R a0 a1 a2 y b0 b1 b2 P I
    exact is T G bs _ e hG hb W h t R a0 a1 a2 y b0 b1 b2 P (in_lo l P.2.1 I)
  | sh s q x ix =>
    intro T G bs w e hG hb W h t
    match T, W, t with
    | .no, W, _ => exact absurd (show false = true from W) (by decide)
    | .nd .., W, _ => exact absurd (show false = true from W) (by decide)
    | .st .., W, _ => exact absurd (show false = true from W) (by decide)
    | .sh u m L, W, t =>
      have W : and2 (and2 (Nat.beq u (36 * (s * ((bs.p + 1) * (bs.r + 1))))) (Nat.beq m (2 ^ (36 * lanes q bs.p bs.r) - 1)))
        (and2 (Nat.ble (s + q) bs.q) (and2 (alK KK MM G ⟨bs.k + s, bs.i, bs.j, q, bs.p, bs.r⟩ w) (wf KK MM Gs x L G ⟨bs.k + s, bs.i, bs.j, q, bs.p, bs.r⟩ w))) = true := W
      simp only [and2_iff] at W
      obtain ⟨⟨e1, e2⟩, l, _, W⟩ := W
      have l : s + q ≤ bs.q := Nat.le_of_ble_eq_true l
      refine ix L G ⟨bs.k + s, bs.i, bs.j, q, bs.p, bs.r⟩ w _ hG ⟨by simp only; omega, hb.2⟩ W (fun x hx y hy z hz V => ?_) t
      simp only at hx hy hz V ⊢
      have := h (s + x) (by omega) y hy z hz (by rw [← Nat.add_assoc]; exact V)
      rw [Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2]
      show ((e >>> _) &&& _).testBit _ = true
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, show 36 * (s * ((bs.p + 1) * (bs.r + 1))) + (36 * lnB bs.p bs.r x y z + 35) = 36 * lnB bs.p bs.r (s + x) y z + 35 by unfold lnB; ring, this]
      have : lnB bs.p bs.r x y z < lanes q bs.p bs.r := (lnB_lt hx hy hz).1
      simp only [Bool.true_and, decide_eq_true_eq]; omega
  | st g bs' x ix =>
    intro T G bs w e _ _ W _ t
    match T, W, t with
    | .no, W, _ => exact absurd (show false = true from W) (by decide)
    | .nd .., W, _ => exact absurd (show false = true from W) (by decide)
    | .sh .., W, _ => exact absurd (show false = true from W) (by decide)
    | .st B L, W, t =>
      obtain ⟨G', hG', W⟩ := gd_spec (show gd Gs g (fun G => and2 (alK KK MM G bs' w) (and2 (and2 (Nat.ble (bs'.k + bs'.q) G.K) (and2 (Nat.ble (bs'.i + bs'.p) G.m) (Nat.ble (bs'.j + bs'.r) G.m)))
        (and2 (bkK G.m G.l G.d bs'.k bs'.i bs'.j bs'.q bs'.p bs'.r B) (wf KK MM Gs x L G bs' w)))) = true from W)
      simp only [and2_iff] at W
      obtain ⟨al, ⟨b1, b2, b3⟩, bk, W⟩ := W
      have b1 := Nat.le_of_ble_eq_true b1
      have b2 := Nat.le_of_ble_eq_true b2
      have b3 := Nat.le_of_ble_eq_true b3
      obtain ⟨H, N⟩ := HG G' hG'
      have R := bkK_sound H.sl H.dil.1 (by rw [H.len]; omega) b2 bk
      set f := bad g0 g1 g2 (51539607551 - (M + 262144 * (ab E0 + (ab E1 + ab E2)))) f0 f1 f2 with hf
      have ha : Has E0 E1 E2 M f0 f1 f2 G' bs' (f B) := fun x hx y hy z hz V => bad_bit q0 q1 q2 h0 h1 h2 a b H b1 b2 b3 R hx hy hz V
      have t : (Bool.rec (tr f L (f B)) true (Nat.beq (f B) 0) : Bool) = true := t
      cases z : Nat.beq (f B) 0 with
      | false => rw [z] at t; exact ix L G' bs' w _ hG' ⟨b1, b2, b3⟩ W ha t
      | true =>
        refine settled_of H N ⟨b1, b2, b3⟩ al fun x hx y hy t ht _ _ _ V => ?_
        have := ha x hx y hy t ht V
        rw [Nat.eq_of_beq_eq_true z, Nat.zero_testBit] at this
        exact absurd this (by decide)
end face

theorem nest_spec {KK MM : ℕ} : ∀ {Gs : List Gd}, nest KK MM Gs = true → ∀ G ∈ Gs, Nest KK MM G
  | [], _, G, h => by simp at h
  | G :: Gs, h, G', h' => by
    obtain ⟨⟨a, b⟩, h⟩ := (and2_iff.trans (and_congr_left' and2_iff)).mp (show and2 (and2 (Nat.beq (G.K * (KK / G.K)) KK) (Nat.beq (G.m * (MM / G.m)) MM)) (nest KK MM Gs) = true from h)
    rcases List.mem_cons.mp h' with rfl | h'
    · exact ⟨Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true b⟩
    · exact nest_spec h G' h'

/-- **A tree that the kernel accepts is good.** `G`: any table of the list (the start of `wf`, not used if the tree begins with a block). -/
theorem good_of_wf {c0 U : ℝ} (h0 : 0 ≤ c0) (h1 : c0 < 1) (U0 : 0 < U) (last : 0 ≤ Real.cos (Real.pi / 3 - U) / Real.sin (Real.pi / 3 - U) ∧
      1 + 2 * c0 ≤ (Real.cos (Real.pi / 3 - U) / Real.sin (Real.pi / 3 - U)) ^ 2) {KK MM : ℕ} {Gs : List Gd} (HG : ∀ G ∈ Gs, GOk c0 U G) (N : nest KK MM Gs = true)
    {g : ℕ} {bs : Bs} {S : Sh} {B : Bk} {T : Tr} {G : Gd} (W : wf KK MM Gs (.st g bs S) (.st B T) G ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, KK, 0, MM, 0, MM⟩ = true) (hG : G ∈ Gs) : TrGood c0 (.st B T) := by
  intro E0 E1 E2 M f0 f1 f2 g0 g1 g2 q0 q1 q2 l0 l1 l2 a b t R a0 a1 a2 ti x0 x1 x2
  obtain ⟨y, b0, b1, b2, P⟩ := Tammes.Grid.place_of h0 h1 U0 last ti
  refine tr_sound (KK := KK) (MM := MM) (U := U) q0 q1 q2 l0 l1 l2 a b (fun G hG => ⟨HG G hG, nest_spec N G hG⟩) (.st g bs S) (.st B T) G ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, KK, 0, MM, 0, MM⟩ (2 ^ 36 - 1) hG
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ W (fun x hx y hy z hz _ => ?_) t R a0 a1 a2 y b0 b1 b2 P ?_ x0 x1 x2
  · obtain rfl := Nat.le_zero.mp hx
    obtain rfl := Nat.le_zero.mp hy
    obtain rfl := Nat.le_zero.mp hz
    decide
  · have k0 : (0 : ℝ) ≤ KK := Nat.cast_nonneg _
    have m0 : (0 : ℝ) ≤ MM := Nat.cast_nonneg _
    obtain ⟨⟨y0, y1⟩, ⟨p0, p1, p2, s⟩, _⟩ := P
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Nat.cast_zero]
    · positivity
    · nlinarith
    · positivity
    · nlinarith
    · positivity
    · nlinarith
end Lines.Ctf
#print axioms Lines.Ctf.good_of_wf
