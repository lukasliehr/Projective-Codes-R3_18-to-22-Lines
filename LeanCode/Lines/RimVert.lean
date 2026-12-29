import Lines.RimLane
import Lines.RimOk

/-! # The rim layer, all vertices of a row at the same time: `vR` is sound

`vR_ok`: the packed test of the vertices gives the readable numbers `low2` and the readable conditions `closes`, `wide` of `Lines/ForbidRimK.lean`. -/

noncomputable section
open Finset
namespace Lines.Forbid.G.Rr
open Lines.Forbid.V18
variable {n : ℕ}

theorem two_mul' (f : ℕ → ℕ) : Nat.mul 2 (Ls 128 n f) = Ls 128 n fun v => f v * 2 := by rw [show Nat.mul 2 (Ls 128 n f) = Nat.mul (Ls 128 n f) 2 from Nat.mul_comm _ _, Ls_mul]
theorem bit_ok {f : ℕ → ℕ} (hf : ∀ v < n, f v < 2 ^ 128) {v : ℕ} (h : bit (Ls 128 n f) v = true) : v < n ∧ f v % 2 = 1 := by
  have h : Nat.land (Nat.shiftRight (Ls 128 n f) (128 * v)) 1 = 1 := beq_iff.mp h
  have t : (Ls 128 n f).testBit (128 * v) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    rw [shr] at h; exact (Nat.and_one_is_mod _).symm.trans h
  rw [Ls_bit (by norm_num) hf, Bool.and_eq_true, decide_eq_true_eq, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_mod_right, Nat.testBit_zero, decide_eq_true_eq] at t
  exact t

variable {lo hi : ℕ} {k s q l u qk g μ b : ℕ → ℕ} {fd : Vl} {Ds : List Dg} {cw Nd : ℕ} {KK : ℕ → ℕ → ℕ → Bool}

/-- the last step: the masks of the vertices that close or do not close with one corner -/
theorem vR5_ok {X : ℕ} (hg : ∀ v < n, g v ≤ 2) (hμ : ∀ v < n, μ v < 4) (h : vR5 (one n) (Ls 128 n g) (Ls 128 n μ) X KK = true) :
    ∃ c w, KK c w (sm X) = true ∧ (∀ v, bit c v = true → v < n ∧ g v = 1 ∧ μ v / 2 % 2 ≠ 1) ∧ ∀ v, bit w v = true → v < n ∧ g v = 1 ∧ μ v % 2 ≠ 1 := by
  have o : ∀ v < n, (1 : ℕ) < 2 ^ 128 := fun _ _ => by norm_num
  have g8 : ∀ v < n, g v < 2 ^ 128 := fun v hv => lt_of_le_of_lt (hg v hv) (by norm_num)
  have m8 : ∀ v < n, μ v < 2 ^ 128 := fun v hv => (hμ v hv).trans (by norm_num)
  have e1 : Nat.land (Ls 128 n g) (one n) = Ls 128 n fun v => g v % 2 := by rw [one_eq, Ls_land (by norm_num) g8 o]; exact Ls_congr fun v _ => Nat.and_one_is_mod _
  have e2 : Nat.land (Ls 128 n μ) (one n) = Ls 128 n fun v => μ v % 2 := by rw [one_eq, Ls_land (by norm_num) m8 o]; exact Ls_congr fun v _ => Nat.and_one_is_mod _
  have e3 : Nat.land (Nat.shiftRight (Ls 128 n μ) 1) (one n) = Ls 128 n fun v => μ v / 2 % 2 := by
    rw [one_eq, Ls_sl (by norm_num) m8 fun _ _ => by norm_num]
    exact Ls_congr fun v _ => by rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have m (f : ℕ → ℕ) : ∀ v < n, f v % 2 < 2 ^ 128 := fun v _ => (Nat.mod_lt _ two_pos).trans (by norm_num)
  have m1 (f : ℕ → ℕ) : ∀ v < n, 1 - f v % 2 < 2 ^ 128 := fun v _ => lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num)
  have su (f : ℕ → ℕ) : Nat.sub (one n) (Ls 128 n fun v => f v % 2) = Ls 128 n fun v => 1 - f v % 2 := by rw [one_eq, Ls_sub fun v _ => Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)]
  unfold vR5 at h
  rw [e1, e2, e3, su μ, su fun v => μ v / 2, Ls_land (by norm_num) (m g) (m1 fun v => μ v / 2), Ls_land (by norm_num) (m g) (m1 μ)] at h
  have key {a c : ℕ} (ha : a ≤ 2) (hc : c < 2) (h : (a % 2 &&& (1 - c)) % 2 = 1) : a = 1 ∧ c ≠ 1 := by
    interval_cases a <;> interval_cases c <;> simp_all
  refine ⟨_, _, h, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨h1, h2⟩ := bit_ok (fun v hv => lt_of_le_of_lt Nat.and_le_left (m g v hv)) hv
    exact ⟨h1, key (hg v h1) (Nat.mod_lt _ two_pos) h2⟩
  · obtain ⟨h1, h2⟩ := bit_ok (fun v hv => lt_of_le_of_lt Nat.and_le_left (m g v hv)) hv
    exact ⟨h1, key (hg v h1) (Nat.mod_lt _ two_pos) h2⟩

/-- the smallest values for both numbers of marked corners -/
theorem vR4_ok (F : Vls fd Ds) (d16 : ∀ t ∈ vrL Ds 0, t.2.1 < 16) (hk : ∀ v < n, k v < 16) (hs : ∀ v < n, s v < 65536) (hq : ∀ v < n, q v < 2199023255552) (hlo : lo ≤ 2 ^ 60) (hi62 : hi ≤ 2 ^ 62)
    (hl : ∀ v < n, l v < 2 ^ 127) (hu : ∀ v < n, u v < 2 ^ 127) (hqk : ∀ v < n, qk v ≤ 1) (hg : ∀ v < n, g v ≤ 2) (hμ : ∀ v < n, μ v < 4)
    (h : vR4 fd lo hi cw Nd (one n) (hh n) (Ls 128 n k) (Ls 128 n s) (Ls 128 n q) (Ls 128 n l) (Ls 128 n u) (Ls 128 n qk) (Ls 128 n g) (Ls 128 n fun v => g v * 2 - g v / 2 % 2) (Ls 128 n μ) KK = true) :
    ∃ c w, ∃ y : ℕ → ℕ, KK c w (sm (Ls 128 n y)) = true ∧ (∀ v, bit c v = true → v < n ∧ g v = 1 ∧ μ v / 2 % 2 ≠ 1) ∧ (∀ v, bit w v = true → v < n ∧ g v = 1 ∧ μ v % 2 ≠ 1) ∧
      ∀ v < n, y v ≤ 2 ^ 126 ∧ ∀ t ∈ vrL Ds 0, l v ≤ t.2.1 → t.2.1 ≤ u v → qk v = 1 ∨ 1 ≤ t.2.2 - dig 8 255 Nd t.2.1 → ∀ N, N = min (g v * 2 - g v / 2 % 2) (t.2.1 - k v) ∨ N = min (g v * 2) (t.2.1 - k v) →
        y v ≤ val2 lo hi t.2.1 (pV cw t.1) (wV cw t.1) (k v + N) (s v) N (q v) := by
  unfold vR4 at h
  rw [force_eq, one_mul' 85070591730234615865843651857942052864, brec] at h
  obtain ⟨y, e, hy⟩ := foldR_ok (cw := cw) (Nd := Nd) (T := fun v => g v * 2 - g v / 2 % 2) (x := fun _ => 85070591730234615865843651857942052864) hk hs (fun v hv => by have := hg v hv; (try dsimp only); omega) hq hlo hi62 hl hu hqk (fun _ _ => by norm_num) d16
  rw [(F.fd (dgR (one n) (hh n) (Ls 128 n k) (Ls 128 n s) (Ls 128 n q) (Ls 128 n l) (Ls 128 n u) (Ls 128 n qk) lo hi cw Nd (Ls 128 n fun v => g v * 2 - g v / 2 % 2)) _).trans e] at h
  have y0 (v : ℕ) (hv : v < n) : y v ≤ 2 ^ 126 := (hy v hv).1.trans (by norm_num)
  split_ifs at h with c
  · obtain ⟨c1, w1, h1, h2, h3⟩ := vR5_ok hg hμ h
    refine ⟨c1, w1, y, h1, h2, h3, fun v hv => ⟨y0 v hv, fun t ht a1 a2 a3 N hN => ?_⟩⟩
    have c := beq_iff.mp c
    rw [two_mul'] at c
    have := Ls_inj (fun v hv => by have := hg v hv; (try dsimp only); norm_num; omega) (fun v hv => by have := hg v hv; (try dsimp only); norm_num; omega) c hv
    have r := (hy v hv).2 t ht a1 a2 a3
    rcases hN with rfl | rfl
    · exact r
    · rw [← this]; exact r
  · rw [force_eq, two_mul'] at h
    obtain ⟨y', e', hy'⟩ := foldR_ok (cw := cw) (Nd := Nd) (T := fun v => g v * 2) (x := y) hk hs (fun v hv => by have := hg v hv; (try dsimp only); omega) hq hlo hi62 hl hu hqk y0 d16
    rw [(F.fd (dgR (one n) (hh n) (Ls 128 n k) (Ls 128 n s) (Ls 128 n q) (Ls 128 n l) (Ls 128 n u) (Ls 128 n qk) lo hi cw Nd (Ls 128 n fun v => g v * 2)) _).trans e'] at h
    obtain ⟨c1, w1, h1, h2, h3⟩ := vR5_ok hg hμ h
    refine ⟨c1, w1, y', h1, h2, h3, fun v hv => ⟨(hy' v hv).1.trans (y0 v hv), fun t ht a1 a2 a3 N hN => ?_⟩⟩
    rcases hN with rfl | rfl
    · exact (hy' v hv).1.trans ((hy v hv).2 t ht a1 a2 a3)
    · exact (hy' v hv).2 t ht a1 a2 a3

/-- the tests -/
theorem vR3_ok (F : Vls fd Ds) (d16 : ∀ t ∈ vrL Ds 0, t.2.1 < 16) (hk : ∀ v < n, k v < 256) (hs : ∀ v < n, s v < 65536) (hq : ∀ v < n, q v < 2199023255552) (hlo : lo ≤ 2 ^ 60) (hi62 : hi ≤ 2 ^ 62)
    (hl : ∀ v < n, l v < 2 ^ 127) (hu : ∀ v < n, u v < 2 ^ 127) (hqk : ∀ v < n, qk v ≤ 1) (hb : ∀ v < n, b v < 2 ^ 42)
    (h : vR3 fd lo hi cw Nd (one n) (hh n) (Ls 128 n k) (Ls 128 n s) (Ls 128 n q) (Ls 128 n l) (Ls 128 n u) (Ls 128 n qk) (Ls 128 n b) (Nat.sub (Ls 128 n b) (Ls 128 n k)) KK = true) :
    (∀ v < n, 1 ≤ k v ∧ k v < 16 ∧ k v ≤ l v ∧ k v ≤ b v ∧ b v - k v ≤ 2) ∧ ∃ c w, ∃ y : ℕ → ℕ, KK c w (sm (Ls 128 n y)) = true ∧
      (∀ v, bit c v = true → v < n ∧ b v - k v = 1 ∧ ∀ t ∈ vrL Ds 0, l v ≤ t.2.1 → t.2.1 ≤ u v → qk v = 1 ∨ 1 ≤ t.2.2 - dig 8 255 Nd t.2.1 → t.2.1 = k v + 1) ∧
      (∀ v, bit w v = true → v < n ∧ b v - k v = 1 ∧ ∀ t ∈ vrL Ds 0, l v ≤ t.2.1 → t.2.1 ≤ u v → qk v = 1 ∨ 1 ≤ t.2.2 - dig 8 255 Nd t.2.1 → t.2.1 ≠ k v + 1) ∧
      ∀ v < n, y v ≤ 2 ^ 126 ∧ ∀ t ∈ vrL Ds 0, l v ≤ t.2.1 → t.2.1 ≤ u v → qk v = 1 ∨ 1 ≤ t.2.2 - dig 8 255 Nd t.2.1 →
        ∀ N, N = min ((b v - k v) * 2 - (b v - k v) / 2 % 2) (t.2.1 - k v) ∨ N = min ((b v - k v) * 2) (t.2.1 - k v) → y v ≤ val2 lo hi t.2.1 (pV cw t.1) (wV cw t.1) (k v + N) (s v) N (q v) := by
  have k7 : ∀ v < n, k v < 2 ^ 127 := fun v hv => (hk v hv).trans (by norm_num)
  have b7 : ∀ v < n, b v < 2 ^ 127 := fun v hv => (hb v hv).trans (by norm_num)
  have i7 : ∀ v < n, (1 : ℕ) ≤ 2 ^ 127 := fun _ _ => by norm_num
  have i8 : ∀ v < n, (1 : ℕ) < 2 ^ 128 := fun _ _ => by norm_num
  have o (p : ℕ → Prop) [DecidablePred p] : ∀ v < n, (if p v then 1 else 0 : ℕ) < 2 ^ 128 := fun v _ => by split_ifs <;> norm_num
  have t {p : ℕ → Prop} [DecidablePred p] (e : (Ls 128 n fun v => if p v then 1 else 0) = one n) {v : ℕ} (hv : v < n) : p v := by
    rw [one_eq] at e
    have := Ls_inj (o p) i8 e hv
    by_contra c
    rw [if_neg c] at this
    exact absurd this (by norm_num)
  unfold vR3 at h
  obtain ⟨h1, h⟩ := and2_iff.mp h
  obtain ⟨h2, h⟩ := and2_iff.mp h
  obtain ⟨h3, h⟩ := and2_iff.mp h
  obtain ⟨h4, h⟩ := and2_iff.mp h
  obtain ⟨h5, h⟩ := and2_iff.mp h
  have h1 := beq_iff.mp h1
  have h2 := beq_iff.mp h2
  have h3 := beq_iff.mp h3
  have h4 := beq_iff.mp h4
  have h5 := beq_iff.mp h5
  have e1 : ge (one n) (hh n) (Ls 128 n k) (one n) = Ls 128 n fun v => if 1 ≤ k v then 1 else 0 := by
    have := ge_eq (a := k) (b := fun _ => 1) k7 i7
    rwa [← one_eq] at this
  rw [e1] at h1
  rw [ge_eq hl fun v hv => (k7 v hv).le] at h3
  rw [ge_eq b7 fun v hv => (k7 v hv).le] at h4
  have h4 : ∀ v < n, k v ≤ b v := fun v hv => t h4 hv
  rw [Ls_sub h4] at h5 h
  rw [one_mul', ge_eq (fun _ _ => by norm_num) fun v hv => (Nat.sub_le _ _).trans (b7 v hv).le] at h5
  have h5 : ∀ v < n, b v - k v ≤ 2 := fun v hv => t h5 hv
  rw [one_mul', Ls_land (by norm_num) (fun v hv => (k7 v hv).trans (by norm_num)) fun _ _ => by norm_num] at h2
  have h2 : ∀ v < n, k v < 16 := fun v hv => by
    have := Ls_inj (fun v hv => lt_of_le_of_lt Nat.and_le_left ((k7 v hv).trans (by norm_num))) (fun v hv => (k7 v hv).trans (by norm_num)) h2 hv
    rw [← this]
    exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
  refine ⟨fun v hv => ⟨t h1 hv, h2 v hv, t h3 hv, h4 v hv, h5 v hv⟩, ?_⟩
  rw [force_eq, force_eq, F.fd] at h
  obtain ⟨μ, e, hμ⟩ := foldM_ok (Nd := Nd) h2 hl hu hqk d16
  have eT : Nat.sub (Nat.mul 2 (Ls 128 n fun v => b v - k v)) (Nat.land (Nat.shiftRight (Ls 128 n fun v => b v - k v) 1) (one n)) = Ls 128 n fun v => (b v - k v) * 2 - (b v - k v) / 2 % 2 := by
    rw [two_mul', one_eq, Ls_sl (by norm_num) (fun v hv => lt_of_le_of_lt (h5 v hv) (by norm_num)) fun _ _ => by norm_num]
    have : (Ls 128 n fun v => (b v - k v) >>> 1 &&& 1) = Ls 128 n fun v => (b v - k v) / 2 % 2 := Ls_congr fun v _ => by rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    rw [this]
    exact Ls_sub fun v _ => by (try dsimp only); omega
  rw [e, eT] at h
  obtain ⟨c, w, y, a1, a2, a3, a4⟩ := vR4_ok (g := fun v => b v - k v) F d16 h2 hs hq hlo hi62 hl hu hqk h5 (fun v hv => (hμ v hv).1) h
  refine ⟨c, w, y, a1, fun v hv => ?_, fun v hv => ?_, a4⟩
  · obtain ⟨b1, b2, b3⟩ := a2 v hv
    refine ⟨b1, b2, fun t ht c1 c2 c3 => ?_⟩
    by_contra ne
    exact b3 (((hμ v b1).2 t ht c1 c2 c3).2 ne)
  · obtain ⟨b1, b2, b3⟩ := a3 v hv
    exact ⟨b1, b2, fun t ht c1 c2 c3 ne => b3 (((hμ v b1).2 t ht c1 c2 c3).1 ne)⟩

/-- the degree of the vertex can be `d` -/
def Al (D b Nd d m : ℕ) : Prop := if 1 ≤ D then D = d else b ≤ d ∧ d < 256 ∧ 1 ≤ m - dig 8 255 Nd d

theorem vR1_ok (F : Vls fd Ds) (d16 : ∀ t ∈ vrL Ds 0, t.2.1 < 16) {D ρ : ℕ → ℕ} (hk : ∀ v < n, k v < 256) (hs : ∀ v < n, s v < 65536) (hρ : ∀ v < n, ρ v < 1099511627776) (hlo : lo ≤ 2 ^ 60) (hi62 : hi ≤ 2 ^ 62)
    (hD : ∀ v < n, D v < 256) (hb : ∀ v < n, b v < 2 ^ 42) (h : vR1 fd lo hi cw Nd (one n) (hh n) (Ls 128 n k) (Ls 128 n s) (Ls 128 n ρ) (Ls 128 n D) (Ls 128 n b) KK = true) :
    (∀ v < n, 1 ≤ k v ∧ k v < 16 ∧ k v ≤ (if 1 ≤ D v then D v else b v) ∧ k v ≤ b v ∧ b v - k v ≤ 2) ∧ ∃ c w, ∃ y : ℕ → ℕ, KK c w (sm (Ls 128 n y)) = true ∧
      (∀ v, bit c v = true → v < n ∧ b v - k v = 1 ∧ ∀ t ∈ vrL Ds 0, Al (D v) (b v) Nd t.2.1 t.2.2 → t.2.1 = k v + 1) ∧ (∀ v, bit w v = true → v < n ∧ b v - k v = 1 ∧ ∀ t ∈ vrL Ds 0, Al (D v) (b v) Nd t.2.1 t.2.2 → t.2.1 ≠ k v + 1) ∧
      ∀ v < n, y v ≤ 2 ^ 126 ∧ ∀ t ∈ vrL Ds 0, Al (D v) (b v) Nd t.2.1 t.2.2 → ∀ N, N = min ((b v - k v) * 2 - (b v - k v) / 2 % 2) (t.2.1 - k v) ∨ N = min ((b v - k v) * 2) (t.2.1 - k v) →
        y v ≤ val2 lo hi t.2.1 (pV cw t.1) (wV cw t.1) (k v + N) (s v) N (1099511627776 - ρ v) := by
  have D7 : ∀ v < n, D v < 2 ^ 127 := fun v hv => (hD v hv).trans (by norm_num)
  have e1 : ge (one n) (hh n) (Ls 128 n D) (one n) = Ls 128 n fun v => if 1 ≤ D v then 1 else 0 := by
    have := ge_eq (a := D) (b := fun _ => 1) D7 fun _ _ => by norm_num
    rwa [← one_eq] at this
  have e2 : Nat.mul (Nat.sub (one n) (Ls 128 n fun v => if 1 ≤ D v then 1 else 0)) 255 = Ls 128 n fun v => if 1 ≤ D v then 0 else 255 := by
    rw [one_eq, Ls_sub fun v _ => by split_ifs <;> norm_num, Ls_mul]
    exact Ls_congr fun v _ => by split_ifs <;> norm_num
  have e3 : Nat.land (Ls 128 n b) (Ls 128 n fun v => if 1 ≤ D v then 0 else 255) = Ls 128 n fun v => if 1 ≤ D v then 0 else b v % 256 := by
    rw [Ls_land (by norm_num) (fun v hv => (hb v hv).trans (by norm_num)) fun v _ => by split_ifs <;> norm_num]
    refine Ls_congr fun v _ => ?_
    split_ifs
    exacts [Nat.and_zero _, Nat.and_two_pow_sub_one_eq_mod _ 8]
  have e4 : Nat.sub (Nat.mul (one n) 1099511627776) (Ls 128 n ρ) = Ls 128 n fun v => 1099511627776 - ρ v := by rw [one_mul', Ls_sub fun v hv => (hρ v hv).le]
  unfold vR1 vR2 at h
  rw [force_eq, force_eq, force_eq, force_eq, force_eq, e1, e2, e3, e4, Ls_add, Ls_add] at h
  obtain ⟨h1, c, w, y, h2, h3, h4, h5⟩ := vR3_ok F d16 hk hs (fun v hv => by (try dsimp only); omega) hlo hi62 (l := fun v => D v + if 1 ≤ D v then 0 else b v % 256) (u := fun v => D v + if 1 ≤ D v then 0 else 255) (qk := fun v => if 1 ≤ D v then 1 else 0)
    (fun v hv => by have := hD v hv; have := Nat.mod_lt (b v) (show 0 < 256 by norm_num); (try dsimp only); split_ifs <;> norm_num <;> omega)
    (fun v hv => by have := hD v hv; (try dsimp only); split_ifs <;> norm_num <;> omega) (fun v _ => by (try dsimp only); split_ifs <;> norm_num) hb h
  have al {v d m : ℕ} (hv : v < n) (a : Al (D v) (b v) Nd d m) : (D v + if 1 ≤ D v then 0 else b v % 256) ≤ d ∧ (d ≤ D v + if 1 ≤ D v then 0 else 255) ∧ ((if 1 ≤ D v then 1 else 0) = 1 ∨ 1 ≤ m - dig 8 255 Nd d) := by
    have := Nat.mod_le (b v) 256
    unfold Al at a
    split_ifs at a ⊢
    · exact ⟨by omega, by omega, .inl rfl⟩
    · exact ⟨by omega, by omega, .inr a.2.2⟩
  refine ⟨fun v hv => ⟨(h1 v hv).1, (h1 v hv).2.1, ?_, (h1 v hv).2.2.2⟩, c, w, y, h2, fun v hv => ?_, fun v hv => ?_, fun v hv => ⟨(h5 v hv).1, fun t ht a => ?_⟩⟩
  · have a := (h1 v hv).2.2.1
    have := Nat.mod_le (b v) 256
    split_ifs at a ⊢ <;> omega
  · obtain ⟨b1, b2, b3⟩ := h3 v hv
    exact ⟨b1, b2, fun t ht a => b3 t ht (al b1 a).1 (al b1 a).2.1 (al b1 a).2.2⟩
  · obtain ⟨b1, b2, b3⟩ := h4 v hv
    exact ⟨b1, b2, fun t ht a => b3 t ht (al b1 a).1 (al b1 a).2.1 (al b1 a).2.2⟩
  · exact (h5 v hv).2 t ht (al hv a).1 (al hv a).2.1 (al hv a).2.2

/-! ### The readable numbers -/
variable {pt : Pat} {r r' : Rim.Rw}
theorem nums_two {g m N : ℕ} (hg : g ≤ 2) (h : N ∈ Rim.nums g m) : N = min (g * 2 - g / 2 % 2) m ∨ N = min (g * 2) m := by
  unfold Rim.nums at h
  rw [List.mem_filter, List.mem_range, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  interval_cases g
  · omega
  · have h3 : min m 2 ≤ N := h3
    omega
  · have h3 : min m 3 ≤ N := h3
    omega
theorem fold_ge {α : Type*} (f : α → ℤ) {x z : ℤ} : ∀ {l : List α}, x ≤ z → (∀ a ∈ l, x ≤ f a) → x ≤ l.foldr (fun n v => min (f n) v) z
  | [], h, _ => h
  | a :: l, h, k => by rw [List.foldr_cons]; exact le_min (k a List.mem_cons_self) (fold_ge f h fun b hb => k b (List.mem_cons_of_mem _ hb))
theorem low2_ge {lo hi x : ℤ} {i : ℕ} (h0 : x ≤ 10 ^ 60) (h : ∀ c ∈ r.cls, may pt r.toRow i c = true → ∀ N ∈ Rim.nums (Rim.gaps r pt.faces i) (c.d - nc pt.faces i), x ≤ Rim.cor2 lo hi r pt.faces i c N) :
    x ≤ Rim.low2 lo hi pt r i := by
  unfold Rim.low2
  generalize r.cls = L at h
  induction L with
  | nil => exact h0
  | cons a L ih =>
    have ih := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [List.foldr_cons]
    by_cases m : may pt r.toRow i a = true
    · rw [m, cond_true]; exact fold_ge (fun N => Rim.cor2 lo hi r pt.faces i a N) ih (h a List.mem_cons_self m)
    · rw [Bool.eq_false_iff.mpr m, cond_false]; exact ih
theorem low2_top {lo hi : ℤ} {i : ℕ} : Rim.low2 lo hi pt r i ≤ 10 ^ 60 := by
  unfold Rim.low2
  induction r.cls with
  | nil => exact le_rfl
  | cons a L ih =>
    simp only [List.foldr_cons]
    by_cases m : may pt r.toRow i a = true
    · rw [m, cond_true]; exact (Rim.foldr_low (fun N => Rim.cor2 lo hi r pt.faces i a N) _ _).trans ih
    · rw [Bool.eq_false_iff.mpr m, cond_false]; exact ih

/-- a degree of the family gives a possible degree of the lanes -/
theorem may_al {R : Row} {N v : ℕ} {e : Cl} (hN : ∀ d, dig 8 255 N d = ndg pt.degs d) (e16 : e.d < 256) (hm : may pt R v e = true) : Al (dgr pt.degs v) (nb R v) N e.d e.q := by
  unfold may at hm
  unfold Al
  cases z : Nat.beq (dgr pt.degs v) 0 with
  | true =>
    have z := beq_iff.mp z
    rw [z, show Nat.beq 0 0 = true from rfl, cond_true, Bool.and_eq_true, ble_iff, blt_iff] at hm
    rw [if_neg (by omega), hN]
    exact ⟨hm.1, e16, by omega⟩
  | false =>
    rw [z, cond_false, beq_iff] at hm
    have z : dgr pt.degs v ≠ 0 := fun h => by rw [beq_iff.mpr h] at z; exact absurd z (by decide)
    rw [if_pos (by omega)]; exact hm

theorem vR_unf {C DD Z N V Rv : ℕ} {K : ℕ → ℕ → ℕ → Bool} (h : vR fd lo hi cw N C DD Z n V Rv K = true) :
    n ≤ 32 ∧ vR1 fd lo hi cw N (one n) (hh n) (spr 8 120 (V18.mk 8 n C)) (spr 16 112 (V18.mk 16 n V)) (spr 40 88 (V18.mk 40 n Rv)) (spr 8 120 (V18.mk 8 n DD)) (Nat.land (eN Z) (Nat.mul (one n) 4398046511103)) K = true := by
  unfold vR at h
  obtain ⟨hn, h⟩ := and2_iff.mp h
  rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq] at h
  exact ⟨ble_iff.mp hn, h⟩
/-- the value of the lanes is the readable one -/
theorem val2_cor (lh : lo ≤ hi) (hd : ∀ e ∈ mds Ds, e.1 * (lo * 10000000000) ≤ 4117748322926592 ∧ 4117748322795520 ≤ e.1 * (hi * 10000000000)) {j kk M σ ρ x : ℕ} (hj : j < Ds.length) (hi6 : hi * 10000000000 ≤ 2 ^ 62) (K16 : kk + M < 16) (M4 : M < 8)
    (Kd : kk + M ≤ (Ds.getD j d0).d) (r9 : ρ < 1099511627776)
    (q : x ≤ val2 (lo * 10000000000) (hi * 10000000000) (Ds.getD j d0).d (pV cw j) (wV cw j) (kk + M) σ M (1099511627776 - ρ)) :
    (x : ℤ) - 1237940039285380274899124224 ≤ corr lo hi ((σ : ℤ) - 32768) ⟨(Ds.getD j d0).d, (Ds.getD j d0).m, (wV cw j : ℤ) - 32768, (Nat.land (Nat.shiftRight cw (56 * j + 16)) 1099511627775 : ℕ) - 549755813888⟩ (kk + M) - M * ((ρ : ℤ) - 549755813888) * scl := by
  have w16 : wV cw j < 65536 := by unfold wV; rw [mask16]; exact Nat.mod_lt _ (by norm_num)
  have md : ((Ds.getD j d0).d, (Ds.getD j d0).m) ∈ mds Ds := List.mem_map.mpr ⟨Ds.getD j d0, by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _, rfl⟩
  obtain ⟨d1, d2⟩ := hd _ md
  (try dsimp only at d1 d2)
  have z := val2_val (lo := lo * 10000000000) (d := (Ds.getD j d0).d) (p := pV cw j) (s := σ) (q := 1099511627776 - ρ) K16 M4 w16 hi6
  rw [val_cV K16 Kd d1 d2] at z
  have co := corr_cV (cw := cw) (s := σ) lh hd hj (by omega : kk + M < 256) Kd
  generalize corr lo hi ((σ : ℤ) - 32768) ⟨(Ds.getD j d0).d, (Ds.getD j d0).m, (wV cw j : ℤ) - 32768, (Nat.land (Nat.shiftRight cw (56 * j + 16)) 1099511627775 : ℕ) - 549755813888⟩ (kk + M) = A at co ⊢
  generalize val2 (lo * 10000000000) (hi * 10000000000) (Ds.getD j d0).d (pV cw j) (wV cw j) (kk + M) σ M (1099511627776 - ρ) = B at q z
  generalize cV (lo * 10000000000) (hi * 10000000000) cw (kk + M) σ j (Ds.getD j d0).d = C at co z
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 1099511627776 - ρ := ⟨_, rfl⟩
  rw [← hτ, show c39 = 5497558138880000000000 from rfl] at z
  have hr : (ρ : ℤ) = 1099511627776 - τ := by omega
  have z : (B : ℤ) + M * 5497558138880000000000 = C + M * τ * 10000000000 := by exact_mod_cast z
  have q : (x : ℤ) ≤ B := by exact_mod_cast q
  rw [hr, show (scl : ℤ) = 10000000000 from rfl]
  linarith only [z, q, co]

/-- **The vertices of a row with rim layer** -/
theorem vR_ok {C DD Z N V Rv : ℕ} {K : ℕ → ℕ → ℕ → Bool} (F : Vls fd Ds) (d16 : ∀ e ∈ Ds, e.d < 16) (lh : lo ≤ hi) (hl : lo * 10000000000 ≤ 1152921504606846976) (hi62 : hi * 10000000000 ≤ 4611686018427387904) (hR : r.cls = clsS (mds Ds) cw)
    (hC : ∀ v, dig 8 255 C v = nc pt.faces v) (hD : ∀ v, dig 8 255 DD v = dgr pt.degs v) (hB : ∀ v < n, bN Z v = nb r.toRow v) (hN : ∀ d, dig 8 255 N d = ndg pt.degs d)
    (hd : ∀ e ∈ mds Ds, e.1 * (lo * 10000000000) ≤ 4117748322926592 ∧ 4117748322795520 ≤ e.1 * (hi * 10000000000)) (hs : ∀ a < n, r.s.getD a 0 = (dig 16 65535 V a : ℤ) - 32768)
    (hv : ∀ a < n, r.rv.getD a 0 = (dig 40 1099511627775 Rv a : ℤ) - 549755813888) (h : vR fd (lo * 10000000000) (hi * 10000000000) cw N C DD Z n V Rv K = true) :
    (∀ j < n, 1 ≤ nc pt.faces j) ∧ ∃ c w X', K c w X' = true ∧ (X' : ℤ) ≤ ∑ j ∈ range n, (Rim.low2 lo hi pt r j + 1237940039285380274899124224) ∧
      (∀ a, bit c (a / 2) = true → Rim.closes r pt a = true) ∧ ∀ a, bit w (a / 2) = true → Rim.wide r pt a = true := by
  have dt : ∀ {l : List Dg} {o : ℕ}, (∀ e ∈ l, e.d < 16) → ∀ t ∈ vrL l o, t.2.1 < 16 := by
    intro l
    induction l with
    | nil => intro o _ t ht; exact absurd ht List.not_mem_nil
    | cons a l ih =>
      intro o ha t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ha a List.mem_cons_self
      · exact ih (fun e he => ha e (List.mem_cons_of_mem _ he)) t ht
  have dt := dt (o := 0) d16
  obtain ⟨hn, h⟩ := vR_unf h
  have a8 (X v : ℕ) : X / 2 ^ (8 * v) % 2 ^ 8 = dig 8 255 X v := (dig_eq 8 X v).symm
  have a16 (X v : ℕ) : X / 2 ^ (16 * v) % 2 ^ 16 = dig 16 65535 X v := (dig_eq 16 X v).symm
  have a40 (X v : ℕ) : X / 2 ^ (40 * v) % 2 ^ 40 = dig 40 1099511627775 X v := (dig_eq 40 X v).symm
  have eC : spr 8 120 (V18.mk 8 n C) = Ls 128 n (nc pt.faces) := (sp_eq (by norm_num) (by norm_num) hn C).trans (Ls_congr fun v _ => (a8 C v).trans (hC v))
  have eD : spr 8 120 (V18.mk 8 n DD) = Ls 128 n (dgr pt.degs) := (sp_eq (by norm_num) (by norm_num) hn DD).trans (Ls_congr fun v _ => (a8 DD v).trans (hD v))
  have eV : spr 16 112 (V18.mk 16 n V) = Ls 128 n (dig 16 65535 V) := (sp_eq (by norm_num) (by norm_num) hn V).trans (Ls_congr fun v _ => a16 V v)
  have eR : spr 40 88 (V18.mk 40 n Rv) = Ls 128 n (dig 40 1099511627775 Rv) := (sp_eq (by norm_num) (by norm_num) hn Rv).trans (Ls_congr fun v _ => a40 Rv v)
  have eB : Nat.land (eN Z) (Nat.mul (one n) 4398046511103) = Ls 128 n (nb r.toRow) := by
    rw [eN_eq, one_mul', Ls_cut hn, Ls_land (by norm_num) (fun v _ => (bN_lt Z v).trans (by norm_num)) fun v _ => by split_ifs <;> norm_num, Ls_cut hn]
    refine Ls_congr fun v hv => ?_
    by_cases c : v < n
    · rw [if_pos c, if_pos c, ← hB v c, show 4398046511103 = 2 ^ 42 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (bN_lt Z v)]
    · rw [if_neg c, if_neg c]; exact Nat.and_zero _
  rw [eC, eD, eV, eR, eB] at h
  have k8 (v : ℕ) : nc pt.faces v < 256 := by rw [← hC, ← a8]; exact Nat.mod_lt _ (by norm_num)
  have d8 (v : ℕ) : dgr pt.degs v < 256 := by rw [← hD, ← a8]; exact Nat.mod_lt _ (by norm_num)
  have s8 (v : ℕ) : dig 16 65535 V v < 65536 := by rw [← a16]; exact Nat.mod_lt _ (by norm_num)
  have r8 (v : ℕ) : dig 40 1099511627775 Rv v < 1099511627776 := by rw [← a40]; exact Nat.mod_lt _ (by norm_num)
  have hi6 : hi * 10000000000 ≤ 2 ^ 62 := hi62.trans (by norm_num)
  obtain ⟨h1, c, w, y, h2, h3, h4, h5⟩ := vR1_ok F dt (fun v _ => k8 v) (fun v _ => s8 v) (fun v _ => r8 v) (hl.trans (by norm_num)) hi6 (fun v _ => d8 v) (fun v hv => by rw [← hB v hv]; exact bN_lt Z v) h
  -- the entries of the family
  have ent {e : Cl} (he : e ∈ r.cls) : ∃ j < Ds.length, e = ⟨(Ds.getD j d0).d, (Ds.getD j d0).m, (wV cw j : ℤ) - 32768, (Nat.land (Nat.shiftRight cw (56 * j + 16)) 1099511627775 : ℕ) - 549755813888⟩ ∧ (j, e.d, e.q) ∈ vrL Ds 0 ∧ e.d < 16 := by
    rw [hR] at he
    obtain ⟨j, hj, rfl⟩ := cls_get he
    have ht := vrL_mem (o := 0) hj
    rw [Nat.zero_add] at ht
    exact ⟨j, hj, rfl, ht, dt _ ht⟩
  have mask {a : ℕ} (b : r.cls.all (fun c => !may pt r.toRow (Nat.div a 2) c || Nat.beq c.d (nc pt.faces (Nat.div a 2) + 1)) = true) (g : nb r.toRow (a / 2) - nc pt.faces (a / 2) = 1) : Rim.closes r pt a = true := by
    unfold Rim.closes; rw [Bool.and_eq_true]; exact ⟨Nat.beq_eq.mpr g, b⟩
  refine ⟨fun j hj => (h1 j hj).1, c, w, _, h2, ?_, fun a ha => ?_, fun a ha => ?_⟩
  · have key : ∀ v ∈ range n, (y v : ℤ) ≤ Rim.low2 lo hi pt r v + 1237940039285380274899124224 := by
      intro v hv'
      have hv' := mem_range.mp hv'
      obtain ⟨k1, k2, k3, k4, k5⟩ := h1 v hv'
      rw [← sub_le_iff_le_add]
      refine low2_ge ?_ fun e he hm M hM => ?_
      · have := (h5 v hv').1
        have : (y v : ℤ) ≤ 2 ^ 126 := by exact_mod_cast this
        norm_num at this ⊢
        linarith
      · obtain ⟨j, hj, ee, ht, e16⟩ := ent he
        have a := may_al hN (e16.trans (by norm_num)) hm
        have kd : nc pt.faces v ≤ e.d := by
          have a := a
          unfold Al at a
          split_ifs at a k3
          · exact k3.trans a.le
          · exact k3.trans a.1
        have hM := nums_two k5 hM
        have Md : M ≤ e.d - nc pt.faces v := by rcases hM with rfl | rfl <;> exact min_le_right _ _
        have M4 : M < 8 := by rcases hM with rfl | rfl <;> have := k5 <;> omega
        have q := (h5 v hv').2 _ ht a M hM
        dsimp only at q
        have md : ((Ds.getD j d0).d, (Ds.getD j d0).m) ∈ mds Ds := List.mem_map.mpr ⟨Ds.getD j d0, by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _, rfl⟩
        obtain ⟨d1, d2⟩ := hd _ md
        have ed : e.d = (Ds.getD j d0).d := by rw [ee]
        rw [ed] at q kd Md e16
        (try dsimp only at d1 d2)
        have K16 : nc pt.faces v + M < 16 := by omega
        have Kd : nc pt.faces v + M ≤ (Ds.getD j d0).d := by omega
        have cc : Rim.cor2 lo hi r pt.faces v e M = corr lo hi ((dig 16 65535 V v : ℤ) - 32768) ⟨(Ds.getD j d0).d, (Ds.getD j d0).m, (wV cw j : ℤ) - 32768, (Nat.land (Nat.shiftRight cw (56 * j + 16)) 1099511627775 : ℕ) - 549755813888⟩ (nc pt.faces v + M) -
            M * ((dig 40 1099511627775 Rv v : ℤ) - 549755813888) * scl := by
          unfold Rim.cor2; rw [hs v hv', hv v hv', ← ee]
        rw [cc]
        exact val2_cor lh hd hj hi6 K16 M4 Kd (r8 v) q
    have s1 : ((sm (Ls 128 n y) : ℕ) : ℤ) ≤ ((∑ u ∈ range n, y u : ℕ) : ℤ) := by exact_mod_cast Ls_mod
    refine s1.trans ?_
    rw [Nat.cast_sum]
    exact sum_le_sum key
  · obtain ⟨b1, b2, b3⟩ := h3 _ ha
    refine mask (List.all_eq_true.mpr fun e he => ?_) b2
    obtain ⟨j, hj, -, ht, e16⟩ := ent he
    by_cases m : may pt r.toRow (Nat.div a 2) e = true
    · rw [m, Bool.not_true, Bool.false_or]
      exact Nat.beq_eq.mpr (b3 _ ht (may_al hN (e16.trans (by norm_num)) m))
    · rw [Bool.eq_false_iff.mpr m]; rfl
  · obtain ⟨b1, b2, b3⟩ := h4 _ ha
    unfold Rim.wide
    rw [Bool.and_eq_true]
    refine ⟨Nat.beq_eq.mpr b2, List.all_eq_true.mpr fun e he => ?_⟩
    obtain ⟨j, hj, -, ht, e16⟩ := ent he
    by_cases m : may pt r.toRow (Nat.div a 2) e = true
    · rw [m, Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq]
      exact b3 _ ht (may_al hN (e16.trans (by norm_num)) m)
    · rw [Bool.eq_false_iff.mpr m]; rfl

/-! ### From the largest numbers of the family to the numbers of one class -/
theorem cls_mono {f g : Dg → ℕ} : ∀ {L : List Dg} {W : ℕ}, (∀ e ∈ L, f e ≤ g e) → ∀ c ∈ clsS (L.map fun e => (e.d, f e)) W, ∃ c' ∈ clsS (L.map fun e => (e.d, g e)) W, c'.d = c.d ∧ c.q ≤ c'.q ∧ c'.w = c.w ∧ c'.P = c.P
  | [], _, _, c, hc => absurd hc List.not_mem_nil
  | a :: L, W, h, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_, List.mem_cons_self, rfl, h a List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨c', h1, h2⟩ := cls_mono (fun e he => h e (List.mem_cons_of_mem _ he)) c hc
      exact ⟨c', List.mem_cons_of_mem _ h1, h2⟩
theorem may_mono' {R R' : Row} (ht : R.tab = R'.tab) {c c' : Cl} (hd : c'.d = c.d) (hq : c.q ≤ c'.q) {i : ℕ} (h : may pt R' i c = true) : may pt R i c' = true := by
  have e : nb R i = nb R' i := by unfold nb; rw [ht]
  unfold may at h ⊢
  rw [e, hd]
  cases b : Nat.beq (dgr pt.degs i) 0 with
  | false => rw [b, cond_false] at h; exact h
  | true =>
    rw [b, cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    rw [cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    exact ⟨h.1, lt_of_lt_of_le h.2 hq⟩
variable {f g' : Dg → ℕ} {L : List Dg} {W : ℕ}
theorem gaps_eq' (ht : r.tab = r'.tab) (F : Rim.Fs) (i : ℕ) : Rim.gaps r F i = Rim.gaps r' F i := by unfold Rim.gaps nb; rw [ht]
theorem low2_mono {lo hi : ℤ} (h : ∀ e ∈ L, f e ≤ g' e) (h1 : r.cls = clsS (L.map fun e => (e.d, g' e)) W) (h2 : r'.cls = clsS (L.map fun e => (e.d, f e)) W) (hs : r.s = r'.s) (hv : r.rv = r'.rv) (ht : r.tab = r'.tab) (i : ℕ) :
    Rim.low2 lo hi pt r i ≤ Rim.low2 lo hi pt r' i := by
  refine low2_ge low2_top fun c hc hm N hN => ?_
  rw [h2] at hc
  obtain ⟨c', a1, a2, a3, a4, a5⟩ := cls_mono h c hc
  rw [← gaps_eq' ht, ← a2] at hN
  refine (Rim.low2_le (h1 ▸ a1) (may_mono' ht a2 a3 hm) hN).trans_eq ?_
  unfold Rim.cor2 corr
  rw [hs, hv, a2, a4, a5]
theorem closes_mono (h : ∀ e ∈ L, f e ≤ g' e) (h1 : r.cls = clsS (L.map fun e => (e.d, g' e)) W) (h2 : r'.cls = clsS (L.map fun e => (e.d, f e)) W) (ht : r.tab = r'.tab) {a : ℕ} (k : Rim.closes r pt a = true) : Rim.closes r' pt a = true := by
  unfold Rim.closes at k ⊢
  rw [Bool.and_eq_true] at k ⊢
  refine ⟨by rw [← gaps_eq' ht]; exact k.1, List.all_eq_true.mpr fun c hc => ?_⟩
  rw [h2] at hc
  obtain ⟨c', a1, a2, a3, -⟩ := cls_mono h c hc
  by_cases m : may pt r'.toRow (Nat.div a 2) c = true
  · have q := List.all_eq_true.mp k.2 c' (h1 ▸ a1)
    rw [may_mono' ht a2 a3 m, a2] at q
    rw [m]; exact q
  · rw [Bool.eq_false_iff.mpr m]; rfl
theorem wide_mono (h : ∀ e ∈ L, f e ≤ g' e) (h1 : r.cls = clsS (L.map fun e => (e.d, g' e)) W) (h2 : r'.cls = clsS (L.map fun e => (e.d, f e)) W) (ht : r.tab = r'.tab) {a : ℕ} (k : Rim.wide r pt a = true) : Rim.wide r' pt a = true := by
  unfold Rim.wide at k ⊢
  rw [Bool.and_eq_true] at k ⊢
  refine ⟨by rw [← gaps_eq' ht]; exact k.1, List.all_eq_true.mpr fun c hc => ?_⟩
  rw [h2] at hc
  obtain ⟨c', a1, a2, a3, -⟩ := cls_mono h c hc
  by_cases m : may pt r'.toRow (Nat.div a 2) c = true
  · have q := List.all_eq_true.mp k.2 c' (h1 ▸ a1)
    rw [may_mono' ht a2 a3 m, a2] at q
    rw [m]; exact q
  · rw [Bool.eq_false_iff.mpr m]; rfl
end Lines.Forbid.G.Rr
end
#print axioms Lines.Forbid.G.Rr.vR_ok
#print axioms Lines.Forbid.G.Rr.low2_mono
#print axioms Lines.Forbid.G.Rr.closes_mono
#print axioms Lines.Forbid.G.Rr.wide_mono
