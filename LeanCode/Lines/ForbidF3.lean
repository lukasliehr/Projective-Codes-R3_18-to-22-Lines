import Lines.ForbidF2

/-! # The fast test: one triangle -/

noncomputable section
open Finset
namespace Lines.Forbid
open Lines.Gen (anti distinct)
open Tammes Tammes.CertK Tammes.CertK.Row
open Blk (Bk Sd)

/-- the function of a side -/
def gs (f : Side) : Sd → ℕ :=
  if 0 ≤ f.1 then (if 0 ≤ f.2.2.2 then g1 else g2) f.1.natAbs f.2.2.2.natAbs f.2.1.natAbs f.2.2.1.natAbs else (if 0 ≤ f.2.2.2 then g3 else g4) f.1.natAbs f.2.2.2.natAbs f.2.1.natAbs f.2.2.1.natAbs
/-- the side with the numbers of `sF` -/
def sN (v x n q : ℕ) : Side := ((v : ℤ) - 65536, (n : ℤ), (q : ℤ), (x : ℤ) - 16384)
theorem sF_eq (v x n q : ℕ) (f : ℕ → (Sd → ℕ) → Bool) : sF v x n q f = f (nab (sN v x n q)) (gs (sN v x n q)) := by
  unfold sF
  rw [brec, brec, brec]
  have en : nab (sN v x n q) = ((v : ℤ) - 65536).natAbs + ((x : ℤ) - 16384).natAbs + (n + q) := rfl
  have eg : gs (sN v x n q) = if 0 ≤ (v : ℤ) - 65536 then (if 0 ≤ (x : ℤ) - 16384 then g1 else g2) ((v : ℤ) - 65536).natAbs ((x : ℤ) - 16384).natAbs n q
      else (if 0 ≤ (x : ℤ) - 16384 then g3 else g4) ((v : ℤ) - 65536).natAbs ((x : ℤ) - 16384).natAbs n q := rfl
  rw [en, eg]
  simp only [ble_iff]
  have a : (0 ≤ (v : ℤ) - 65536) ↔ 65536 ≤ v := by omega
  have b : (0 ≤ (x : ℤ) - 16384) ↔ 16384 ≤ x := by omega
  simp only [a, b]
  by_cases h : 65536 ≤ v
  · have e1 : ((v : ℤ) - 65536).natAbs = Nat.sub v 65536 := by show _ = v - 65536; omega
    by_cases k : 16384 ≤ x
    · have e2 : ((x : ℤ) - 16384).natAbs = Nat.sub x 16384 := by show _ = x - 16384; omega
      simp only [h, k, if_true, e1, e2]; rfl
    · have e2 : ((x : ℤ) - 16384).natAbs = Nat.sub 16384 x := by show _ = 16384 - x; omega
      simp only [h, k, if_true, if_false, e1, e2]; rfl
  · have e1 : ((v : ℤ) - 65536).natAbs = Nat.sub 65536 v := by show _ = 65536 - v; omega
    by_cases k : 16384 ≤ x
    · have e2 : ((x : ℤ) - 16384).natAbs = Nat.sub x 16384 := by show _ = x - 16384; omega
      simp only [h, k, if_true, if_false, e1, e2]; rfl
    · have e2 : ((x : ℤ) - 16384).natAbs = Nat.sub 16384 x := by show _ = 16384 - x; omega
      simp only [h, k, if_false, e1, e2]; rfl

theorem g_eq (w x n q : ℕ) (k : Sd) : g1 w x n q k = w * k.AU + x * k.XU + (n * k.NU + q * k.QU) ∧ g2 w x n q k = w * k.AU + x * k.XL + (n * k.NU + q * k.QU) ∧
    g3 w x n q k = w * k.AL + x * k.XU + (n * k.NU + q * k.QU) ∧ g4 w x n q k = w * k.AL + x * k.XL + (n * k.NU + q * k.QU) := ⟨rfl, rfl, rfl, rfl⟩
theorem sR_def (v x n q : ℕ) (c d : ℕ) (hc : c = 65536) (hd : d = 16384) (k : Sd) : sR v x n q k = ((v - c) * k.AU + (c - v) * k.AL) + (((x - d) * k.XU + (d - x) * k.XL) + (n * k.NU + q * k.QU)) := by subst hc; subst hd; rfl
theorem abs_ge {v c : ℕ} (h : c ≤ v) : (0 : ℤ) ≤ (v : ℤ) - c ∧ ((v : ℤ) - c).natAbs = v - c ∧ c - v = 0 := by omega
theorem abs_lt {v c : ℕ} (h : ¬c ≤ v) : ¬(0 : ℤ) ≤ (v : ℤ) - c ∧ ((v : ℤ) - c).natAbs = c - v ∧ v - c = 0 := by omega
/-- the side without case distinctions -/
theorem sR_eq (v x n q : ℕ) : sR v x n q = gs (sN v x n q) := by
  have t (c d : ℕ) (hc : c = 65536) (hd : d = 16384) (k : Sd) : sR v x n q k = (if 0 ≤ (v : ℤ) - c then (if 0 ≤ (x : ℤ) - d then g1 else g2) ((v : ℤ) - c).natAbs ((x : ℤ) - d).natAbs n q
      else (if 0 ≤ (x : ℤ) - d then g3 else g4) ((v : ℤ) - c).natAbs ((x : ℤ) - d).natAbs n q) k := by
    rw [sR_def v x n q c d hc hd k]
    by_cases h : c ≤ v
    · obtain ⟨p1, p2, p3⟩ := abs_ge h
      rw [if_pos p1, p2, p3, zero_mul, add_zero]
      by_cases k' : d ≤ x
      · obtain ⟨q1, q2, q3⟩ := abs_ge k'
        rw [if_pos q1, q2, q3, zero_mul, add_zero, ← add_assoc]; exact (g_eq _ _ _ _ _).1.symm
      · obtain ⟨q1, q2, q3⟩ := abs_lt k'
        rw [if_neg q1, q2, q3, zero_mul, zero_add, ← add_assoc]; exact (g_eq _ _ _ _ _).2.1.symm
    · obtain ⟨p1, p2, p3⟩ := abs_lt h
      rw [if_neg p1, p2, p3, zero_mul, zero_add]
      by_cases k' : d ≤ x
      · obtain ⟨q1, q2, q3⟩ := abs_ge k'
        rw [if_pos q1, q2, q3, zero_mul, add_zero, ← add_assoc]; exact (g_eq _ _ _ _ _).2.2.1.symm
      · obtain ⟨q1, q2, q3⟩ := abs_lt k'
        rw [if_neg q1, q2, q3, zero_mul, zero_add, ← add_assoc]; exact (g_eq _ _ _ _ _).2.2.2.symm
  funext k
  exact t 65536 16384 rfl rfl k
theorem aR_eq (v x n q : ℕ) : aR v x n q = nab (sN v x n q) := by
  have e : aR v x n q = (v - 65536 + (65536 - v)) + ((x - 16384 + (16384 - x)) + (n + q)) := rfl
  have en : nab (sN v x n q) = ((v : ℤ) - 65536).natAbs + ((x : ℤ) - 16384).natAbs + (n + q) := rfl
  rw [e, en]; omega
theorem sF_new (v x n q : ℕ) (f : ℕ → (Sd → ℕ) → Bool) : sF v x n q f = f (aR v x n q) (sR v x n q) := by rw [sF_eq, sR_eq, aR_eq]
/-- one block instead of a list of blocks -/
theorem tR1_ok {B : Bk} {m A : ℕ} {f g h : Sd → ℕ} (k : tR1 B m A (f B.a + (g B.b + h B.c)) = true) : fin1 [B] m A f g h = true := by
  obtain ⟨h1, k⟩ := and2_iff.mp k
  obtain ⟨h2, k⟩ := and2_iff.mp k
  refine and2_iff.mpr ⟨h1, and2_iff.mpr ⟨h2, ?_⟩⟩
  have e : Row.loop f g h (Nat.sub 51539607551 (Nat.add m (Nat.mul 262144 A))) 12582912 12582912 12582912 [B] =
      Bool.rec (motive := fun _ => Bool) (Tammes.FaceK.and2 (Nat.beq (Nat.land (Nat.add (Nat.add (f B.a) (Nat.add (g B.b) (h B.c))) (Nat.mul (Nat.sub 51539607551 (Nat.add m (Nat.mul 262144 A))) B.one)) (Blk.ins 12582912 12582912 12582912 B)) 0) true) true
        (Nat.beq (Blk.ins 12582912 12582912 12582912 B) 0) := rfl
  rw [e, brec]
  split_ifs
  · rfl
  · exact and2_iff.mpr ⟨k, rfl⟩
theorem sT_new (i v : ℕ) (f : ℕ → (Sd → ℕ) → Bool) : sT i v f = f (eC i v) (eB i v) := sF_new _ _ _ _ f
/-- the test of a triangle of the pattern -/
theorem tR_ok {B : Bk} {i j k a b c m : ℕ} (h : tR B i j k a b c m = true) : tF2 [B] i j k a b c m = true := by
  obtain ⟨h1, h⟩ := and2_iff.mp h
  refine and2_iff.mpr ⟨h1, ?_⟩
  rw [sT_new, sT_new, sT_new]
  exact tR1_ok h

/-- a side of the packed row is the same function -/
theorem side_eq (C : Rw) (i : ℕ) (s : Side) (hs : small s = true) (q0 : 0 ≤ s.2.2.1) (h1 : vW C.W i = s.1.natAbs ∧ Row.sg C.W i = decide (s.1 < 0)) (h2 : vW C.b i = s.2.2.2.natAbs ∧ Row.sg C.b i = decide (s.2.2.2 < 0))
    (h3 : vW C.n i = s.2.1.natAbs) (h4 : vW C.q i = s.2.2.1.natAbs ∧ Row.sg C.q i = decide (s.2.2.1 < 0)) (f : (Sd → ℕ) → Bool) : Row.side C i true f = f (gs s) := by
  obtain ⟨a1, a2, a3, a4⟩ := small_iff.mp hs
  have b2 := vb_vW C.b i (h2.1 ▸ a1)
  have b3 := vb_vW C.n i (h3 ▸ a3)
  have b4 := vb_vW C.q i (h4.1 ▸ a2)
  have q1 : Row.sg C.q i = false := by rw [h4.2]; exact decide_eq_false (not_lt.mpr q0)
  unfold Row.side uP uN ub
  rw [q1, h1.2, h2.2]
  unfold gs
  by_cases w : 0 ≤ s.1
  · by_cases b : 0 ≤ s.2.2.2
    · rw [decide_eq_false (not_lt.mpr w), decide_eq_false (not_lt.mpr b), if_pos w, if_pos b]
      show f (v0 C i) = _
      congr 1; funext k; unfold v0 g1; rw [h1.1, b2, b3, b4, h2.1, h3, h4.1]
    · rw [decide_eq_false (not_lt.mpr w), decide_eq_true (not_le.mp b), if_pos w, if_neg b]
      show f (v2 C i) = _
      congr 1; funext k; unfold v2 g2; rw [h1.1, b2, b3, b4, h2.1, h3, h4.1]
  · by_cases b : 0 ≤ s.2.2.2
    · rw [decide_eq_true (not_le.mp w), decide_eq_false (not_lt.mpr b), if_neg w, if_pos b]
      show f (v4 C i) = _
      congr 1; funext k; unfold v4 g3; rw [h1.1, b2, b3, b4, h2.1, h3, h4.1]
    · rw [decide_eq_true (not_le.mp w), decide_eq_true (not_le.mp b), if_neg w, if_neg b]
      show f (v6 C i) = _
      congr 1; funext k; unfold v6 g4; rw [h1.1, b2, b3, b4, h2.1, h3, h4.1]

theorem face_eq (C : Rw) (s0 s1 s2 : Side) (h0 : small s0 = true) (h1 : small s1 = true) (h2 : small s2 = true) (q0 : 0 ≤ s0.2.2.1) (q1 : 0 ≤ s1.2.2.1) (q2 : 0 ≤ s2.2.2.1)
    (hA : nab s0 + (nab s1 + nab s2) ≤ 65535) (cW : pack s0.1 s1.1 s2.1 = C.W) (cb : pack s0.2.2.2 s1.2.2.2 s2.2.2.2 = C.b) (cn : pack s0.2.1 s1.2.1 s2.2.1 = C.n) (cq : pack s0.2.2.1 s1.2.2.1 s2.2.2.1 = C.q)
    (D x y z : ℕ) (L : List Bk) : Row.face C fr D x y z L = Row.loop (gs s0) (gs s1) (gs s2) D x y z L := by
  have b0 := parts ((Nat.le_add_right _ _).trans hA)
  have b1 := parts ((Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans hA))
  have b2 := parts ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans hA))
  have W := fld s0.1 s1.1 s2.1 b0.1 b1.1 b2.1
  have b := fld s0.2.2.2 s1.2.2.2 s2.2.2.2 b0.2.1 b1.2.1 b2.2.1
  have u := fld s0.2.1 s1.2.1 s2.2.1 b0.2.2.1 b1.2.2.1 b2.2.2.1
  have q := fld s0.2.2.1 s1.2.2.1 s2.2.2.1 b0.2.2.2 b1.2.2.2 b2.2.2.2
  rw [cW] at W; rw [cb] at b; rw [cn] at u; rw [cq] at q
  clear cW cb cn cq hA b0 b1 b2
  have e : Row.face C fr D x y z L = Row.side C 0 true fun g0 => Row.side C 20 true fun g1 => Row.side C 40 true fun g2 => Row.loop g0 g1 g2 D x y z L := rfl
  rw [e, side_eq C 0 s0 h0 q0 W.1 b.1 u.1.1 q.1, side_eq C 20 s1 h1 q1 W.2.1 b.2.1 u.2.1.1 q.2.1, side_eq C 40 s2 h2 q2 W.2.2 b.2.2 u.2.2.1 q.2.2]

/-- **the fast test of a triangle** -/
theorem fin_ok {L : List Bk} {m : ℕ} {s0 s1 s2 : Side} (h0 : small s0 = true) (h1 : small s1 = true) (h2 : small s2 = true) (q0 : 0 ≤ s0.2.2.1) (q1 : 0 ≤ s1.2.2.1) (q2 : 0 ≤ s2.2.2.1)
    (h : fin1 L m (nab s0 + (nab s1 + nab s2)) (gs s0) (gs s1) (gs s2) = true) {k : ℤ} (hk : (m : ℤ) = k + 17179869184) : tileOK L s0 s1 s2 k = true := by
  have h : Tammes.FaceK.and2 (Nat.ble (nab s0 + (nab s1 + nab s2)) 65535) (Tammes.FaceK.and2 (Nat.ble 17179869184 (Nat.add m (Nat.mul 262144 (nab s0 + (nab s1 + nab s2)))))
    (Row.loop (gs s0) (gs s1) (gs s2) (Nat.sub 51539607551 (Nat.add m (Nat.mul 262144 (nab s0 + (nab s1 + nab s2))))) 12582912 12582912 12582912 L)) = true := h
  obtain ⟨hA, h⟩ := and2_iff.mp h
  obtain ⟨hB, h⟩ := and2_iff.mp h
  have eM : (k + 17179869184).toNat = m := by rw [← hk, Int.toNat_natCast]
  unfold tileOK
  simp only [ff_eq]
  rw [eM]
  have fe := face_eq ⟨0, pack s0.1 s1.1 s2.1, pack s0.2.2.2 s1.2.2.2 s2.2.2.2, pack s0.2.1 s1.2.1 s2.2.1, pack s0.2.2.1 s1.2.2.1 s2.2.2.1, 0, []⟩ s0 s1 s2 h0 h1 h2 q0 q1 q2 (ble_iff.mp hA) rfl rfl rfl rfl
  exact and2_iff.mpr ⟨and2_iff.mpr ⟨h0, and2_iff.mpr ⟨h1, h2⟩⟩, and2_iff.mpr ⟨and2_iff.mpr ⟨decide_eq_true hk, and2_iff.mpr ⟨hA, hB⟩⟩, (fe _ _ _ _ _).trans h⟩⟩
theorem small_sN {v x n q : ℕ} (hx : 1 ≤ x) (hx' : x < 32768) (hn : n < 16384) (hq : q < 16384) : small (sN v x n q) = true :=
  small_iff.mpr ⟨by show ((x : ℤ) - 16384).natAbs < 16384; omega, by show ((q : ℤ)).natAbs < 16384; omega, by show ((n : ℤ)).natAbs < 16384; omega, by show (0 : ℤ) ≤ n; omega⟩
end Lines.Forbid
end
