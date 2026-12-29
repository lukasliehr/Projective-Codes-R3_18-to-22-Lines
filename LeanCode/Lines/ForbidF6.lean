import Lines.ForbidF5

/-! # The loops of the fast test: vertices and triangles -/

noncomputable section
open Finset
namespace Lines.Forbid
open Lines.Gen (anti distinct)
open Tammes.CertK.Blk (Bk Sd)

/-! ### The vertices -/
def vN : ℕ → ℕ → List ℕ
  | 0, _ => []
  | r + 1, W => Nat.land W 65535 :: vN r (Nat.shiftRight W 16)
theorem vN_dig : ∀ {r W a : ℕ}, a < r → (vN r W).getD a 0 = dig 16 65535 W a
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | r + 1, W, 0, _ => by show Nat.land W 65535 = Nat.land (Nat.shiftRight W 0) 65535; rw [shr, pow_zero, Nat.div_one]
  | r + 1, W, a + 1, h => by
    show (vN r (Nat.shiftRight W 16)).getD a 0 = _
    rw [vN_dig (by omega : a < r)]
    show dig 16 (2 ^ 16 - 1) _ a = dig 16 (2 ^ 16 - 1) _ (a + 1)
    rw [dig_eq, dig_eq, shr, Nat.div_div_eq_div_mul, ← pow_add]
    congr 3; ring
theorem vN_len : ∀ r W : ℕ, (vN r W).length = r
  | 0, _ => rfl
  | r + 1, _ => by show (vN r _).length + 1 = _; rw [vN_len r]
theorem dig8_lt (T k : ℕ) : dig 8 255 T k < 256 := by show Nat.land _ 255 < 256; rw [mask255]; exact Nat.mod_lt _ (by decide)

theorem lpV_ok {lo hi C D B N cw : ℕ} {ds : List (ℕ × ℕ)} {p : Pat} {R : Row} (lh : lo ≤ hi) (hR : R.cls = clsS ds cw)
    (hC : ∀ v, dig 8 255 C v = nc p.faces v) (hD : ∀ v, dig 8 255 D v = dgr p.degs v) (hB : ∀ v, dig 8 255 B v = nb R v) (hN : ∀ d, dig 8 255 N d = ndg p.degs d)
    (hd : ∀ e ∈ ds, e.1 * (lo * 10000000000) ≤ 4117748322926592 ∧ 4117748322795520 ≤ e.1 * (hi * 10000000000)) : ∀ {r W i X : ℕ} {K : ℕ → Bool},
    (∀ j < r, R.s.getD (i + j) 0 = ((vN r W).getD j 0 : ℤ) - 32768) → lpV (lo * 10000000000) (hi * 10000000000) C D B (cfS N ds cw) r W i X K = true →
    (∀ j < r, 1 ≤ nc p.faces (i + j)) ∧ ∃ X', K X' = true ∧ (X' : ℤ) ≤ X + ∑ j ∈ range r, (low lo hi p R (i + j) + 1237940039285380274899124224)
  | 0, W, i, X, K, _, h => ⟨fun _ h => absurd h (Nat.not_lt_zero _), X, h, by rw [sum_range_zero, add_zero]⟩
  | r + 1, W, i, X, K, hs, h => by
    have h : Tammes.FaceK.and2 (Nat.ble 1 (dig 8 255 C i)) (lpK (lo * 10000000000) (hi * 10000000000) (dig 8 255 C i) (Nat.land W 65535)
      (Bool.rec (motive := fun _ => CF → Bool) (tK (dig 8 255 D i)) (tU (dig 8 255 B i)) (Nat.beq (dig 8 255 D i) 0)) (cfS N ds cw) big
      (fun v => lpV (lo * 10000000000) (hi * 10000000000) C D B (cfS N ds cw) r (Nat.shiftRight W 16) (i + 1) (X + v) K)) = true := h
    obtain ⟨h1, h⟩ := and2_iff.mp h
    have s0 := hs 0 (Nat.succ_pos r)
    have s0 : R.s.getD i 0 = (Nat.land W 65535 : ℕ) - 32768 := s0
    obtain ⟨v, j1, -, j2⟩ := lpK_ok (dig8_lt C i) lh _ (may p R i) hd (fun e he w P w' P' => by
      rw [hD, hB, hN, brec]
      unfold may
      cases b : Nat.beq (dgr p.degs i) 0 with
      | false => rfl
      | true =>
        rw [if_pos rfl]
        show Tammes.FaceK.and2 (Nat.blt 0 (e.2 - ndg p.degs e.1)) (Nat.ble (nb R i) e.1) = (Nat.ble (nb R i) e.1 && Nat.blt (ndg p.degs e.1) e.2)
        rw [Bool.eq_iff_iff, and2_iff, Bool.and_eq_true, blt_iff, blt_iff]
        constructor
        · rintro ⟨a, b⟩; exact ⟨b, by omega⟩
        · rintro ⟨a, b⟩; exact ⟨by omega, a⟩) (by unfold big; norm_num) h
    obtain ⟨i1, X', i2, i3⟩ := lpV_ok lh hR hC hD hB hN hd (fun j hj => by
      have k := hs (j + 1) (by omega)
      rw [show i + 1 + j = i + (j + 1) by ring, k]; rfl) j1
    refine ⟨fun j hj => ?_, X', i2, i3.trans ?_⟩
    · cases j with
      | zero => rw [← hC]; exact ble_iff.mp h1
      | succ j => rw [show i + (j + 1) = i + 1 + j by ring]; exact i1 j (by omega)
    · rw [sum_range_succ' _ r]
      have e (j : ℕ) : i + 1 + j = i + (j + 1) := by ring
      simp only [e]
      have l : lowT lo hi (may p R i) ((Nat.land W 65535 : ℕ) - 32768) (dig 8 255 C i) (clsS ds cw) = low lo hi p R i := by
        rw [← s0, hC, ← hR]; rfl
      rw [l] at j2
      push_cast
      rw [add_zero]
      linarith

/-! ### The triangles with their bounds -/
def mN : ℕ → ℕ → List ℕ
  | 0, _ => []
  | r + 1, W => Nat.land W 1099511627775 :: mN r (Nat.shiftRight W 40)
theorem mN_len : ∀ r W : ℕ, (mN r W).length = r
  | 0, _ => rfl
  | r + 1, _ => by show (mN r _).length + 1 = _; rw [mN_len r]
theorem lpT_ok {L : Bk} {T V : ℕ} : ∀ {F : List (ℕ × ℕ × ℕ)} {W Y : ℕ} {K : ℕ → Bool}, lpT L T V (F.map fcOf) W Y K = true →
    (∀ q ∈ F.zip (mN F.length W), lT1 L T V (fcOf q.1) q.2 = true) ∧ K (Y + (mN F.length W).sum) = true
  | [], W, Y, K, h => ⟨fun _ h => absurd h List.not_mem_nil, h⟩
  | f :: F, W, Y, K, h => by
    have h : Tammes.FaceK.and2 (lT1 L T V (fcOf f) (Nat.land W 1099511627775)) (lpT L T V (F.map fcOf) (Nat.shiftRight W 40) (Y + Nat.land W 1099511627775) K) = true := h
    obtain ⟨h1, h⟩ := and2_iff.mp h
    obtain ⟨i1, i2⟩ := lpT_ok h
    have e : mN (f :: F).length W = Nat.land W 1099511627775 :: mN F.length (Nat.shiftRight W 40) := rfl
    rw [e]
    refine ⟨fun q hq => ?_, ?_⟩
    · rw [List.zip_cons_cons] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h1
      · exact i1 q hq
    · rw [List.sum_cons, ← add_assoc]; exact i2

theorem en_f0 (p x : ℕ) : Nat.land (en p x) 16383 = p % 16384 := by rw [mask14, en_eq]; omega
theorem en_f1 (p x : ℕ) : Nat.land (Nat.shiftRight (en p x) 14) 16383 = p / 16384 % 16384 := by rw [mask14, shr, en_eq]; omega
theorem en_f2 (p x : ℕ) : Nat.land (Nat.shiftRight (en p x) 28) 16383 = p / 268435456 % 16384 := by rw [mask14, shr, en_eq]; omega
theorem en_f3 {p x : ℕ} (hp : p < 4398046511104) (hx : x < 32768) : Nat.land (Nat.shiftRight (en p x) 42) 32767 = x := by rw [mask15b, shr, en_eq]; omega
/-- the side of an entry of the table -/
theorem sT_eq {p x a b : ℕ} (hp : p < 4398046511104) (hx : x < 32768) (f : ℕ → (Sd → ℕ) → Bool) : sT (en p x) (Nat.add a b) f =
    f (nab (mk ((a : ℤ) - 32768 + ((b : ℤ) - 32768)) (polN p) ((x : ℤ) - 16384))) (gs (mk ((a : ℤ) - 32768 + ((b : ℤ) - 32768)) (polN p) ((x : ℤ) - 16384))) := by
  unfold sT
  rw [en_f0, en_f1, en_f2, en_f3 hp hx, sF_eq]
  have e : sN (Nat.add (Nat.add a b) (p % 16384)) x (p / 16384 % 16384) (p / 268435456 % 16384) = mk ((a : ℤ) - 32768 + ((b : ℤ) - 32768)) (polN p) ((x : ℤ) - 16384) := by
    show (((a + b + p % 16384 : ℕ) : ℤ) - 65536, _, _, _) = _
    unfold mk polN
    push_cast
    congr 1; ring
  rw [e]
theorem small_mk {W : ℤ} {p x : ℕ} (hx : x < 32768) (h1 : 1 ≤ x) : small (mk W (polN p) ((x : ℤ) - 16384)) = true ∧ 0 ≤ (mk W (polN p) ((x : ℤ) - 16384)).2.2.1 := by
  have a := Nat.mod_lt (p / 16384) (by decide : 0 < 16384)
  have b := Nat.mod_lt (p / 268435456) (by decide : 0 < 16384)
  refine ⟨small_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · show ((x : ℤ) - 16384).natAbs < 16384; omega
  · show ((p / 268435456 % 16384 : ℕ) : ℤ).natAbs < 16384; rw [Int.natAbs_natCast]; exact b
  · show ((p / 16384 % 16384 : ℕ) : ℤ).natAbs < 16384; rw [Int.natAbs_natCast]; exact a
  · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _

/-- what the table of the sides says about the side `x → y` -/
def Sd1 (R : Row) (V i x y : ℕ) : Prop := (∀ f : ℕ → (Sd → ℕ) → Bool, sT i (Nat.add (dig 16 65535 V (x / 2)) (dig 16 65535 V (y / 2))) f = f (nab (sd R x y)) (gs (sd R x y))) ∧ small (sd R x y) = true ∧ 0 ≤ (sd R x y).2.2.1
theorem lT1_ok {B : Bk} {T V x y u m : ℕ} {R : Row} (h1 : 4611686018427387904 ≤ dig 64 18446744073709551615 T (code x y) → Sd1 R V (dig 64 18446744073709551615 T (code x y)) x y)
    (h2 : 4611686018427387904 ≤ dig 64 18446744073709551615 T (code y u) → Sd1 R V (dig 64 18446744073709551615 T (code y u)) y u)
    (h3 : 4611686018427387904 ≤ dig 64 18446744073709551615 T (code u x) → Sd1 R V (dig 64 18446744073709551615 T (code u x)) u x) (h : lT1 B T V (fcOf (x, y, u)) m = true) :
    (4611686018427387904 ≤ dig 64 18446744073709551615 T (code x y) ∧ 4611686018427387904 ≤ dig 64 18446744073709551615 T (code y u) ∧ 4611686018427387904 ≤ dig 64 18446744073709551615 T (code u x)) ∧
      tileOK [B] (sd R x y) (sd R y u) (sd R u x) ((m : ℤ) - 17179869184) = true := by
  have h : tR B (dig 64 18446744073709551615 T (code x y)) (dig 64 18446744073709551615 T (code y u)) (dig 64 18446744073709551615 T (code u x)) (dig 16 65535 V (x / 2)) (dig 16 65535 V (y / 2)) (dig 16 65535 V (u / 2)) m = true := h
  generalize dig 64 18446744073709551615 T (code x y) = i at *
  generalize dig 64 18446744073709551615 T (code y u) = j at *
  generalize dig 64 18446744073709551615 T (code u x) = k at *
  have h := tR_ok h
  unfold tF2 at h
  obtain ⟨a, h⟩ := and2_iff.mp h
  have a := ble_iff.mp a
  have a1 : 4611686018427387904 ≤ i := a.trans (Nat.and_le_left)
  have a0 : 4611686018427387904 ≤ Nat.land j k := a.trans (Nat.and_le_right)
  have a2 : 4611686018427387904 ≤ j := a0.trans (Nat.and_le_left)
  have a3 : 4611686018427387904 ≤ k := a0.trans (Nat.and_le_right)
  obtain ⟨e1, s1, q1⟩ := h1 a1
  obtain ⟨e2, s2, q2⟩ := h2 a2
  obtain ⟨e3, s3, q3⟩ := h3 a3
  rw [e1, e2, e3] at h
  exact ⟨⟨a1, a2, a3⟩, fin_ok s1 s2 s3 q1 q2 q3 h (by ring)⟩
end Lines.Forbid
end
