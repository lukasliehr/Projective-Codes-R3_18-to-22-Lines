import Lines.ForbidK
import Tammes.CertRow

/-! # Soundness of the test of one triangle -/

noncomputable section
namespace Lines.Forbid
open Tammes Tammes.CertK Tammes.CertK.Row
open Blk (Bk Good)

theorem ff_eq {α : Type} (e : ℕ) (f : ℕ → α) : Tammes.FaceK.force e f = f e := by cases e <;> rfl
theorem an_iff {a b : Bool} : Tammes.FaceK.and2 a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [Tammes.FaceK.and2]

theorem dgt_eq (x : ℤ) : dgt x = x.natAbs + if 0 ≤ x then 524288 else 0 := by
  cases x with
  | ofNat n => simp [dgt]
  | negSucc n => simp [dgt]

theorem fld (x y z : ℤ) (hx : x.natAbs < 131072) (hy : y.natAbs < 131072) (hz : z.natAbs < 131072) :
    (vW (pack x y z) 0 = x.natAbs ∧ sg (pack x y z) 0 = decide (x < 0)) ∧ (vW (pack x y z) 20 = y.natAbs ∧ sg (pack x y z) 20 = decide (y < 0)) ∧
      (vW (pack x y z) 40 = z.natAbs ∧ sg (pack x y z) 40 = decide (z < 0)) := by
  have dx := dgt_eq x
  have dy := dgt_eq y
  have dz := dgt_eq z
  have e : pack x y z = dgt x + (1048576 * dgt y + 1099511627776 * dgt z) := rfl
  have s (W i : ℕ) : sg W i = decide (W >>> i / 2 ^ 19 % 2 = 0) := by
    show Nat.beq (_ &&& 2 ^ 19) 0 = _
    rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    have h2 := Nat.mod_lt (W >>> i / 2 ^ 19) two_pos
    generalize W >>> i / 2 ^ 19 % 2 = t at *
    interval_cases t <;> rfl
  have v (W i : ℕ) : vW W i = W >>> i % 131072 := and_mod17 _
  simp only [s, v, Nat.shiftRight_eq_div_pow]
  rw [e]
  split_ifs at dx dy dz <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> first | omega | (rw [decide_eq_decide]; omega)

theorem vb_vW (W i : ℕ) (h : vW W i < 16384) : vb W i = vW W i := by
  have a : vW W i = W >>> i % 131072 := and_mod17 _
  have b : vb W i = W >>> i % 16384 := and_mod14 _
  omega

theorem sgn (x : ℤ) (s : Bool) (h : s = decide (x < 0)) : (if (!s) = true then (x.natAbs : ℤ) else -(x.natAbs : ℤ)) = x := by
  subst h
  by_cases h : x < 0
  · rw [decide_eq_true h]; simp [abs_of_neg h]
  · rw [decide_eq_false h]; simp [abs_of_nonneg (not_lt.mp h)]

theorem small_iff {f : Side} : small f = true ↔ f.2.2.2.natAbs < 16384 ∧ f.2.2.1.natAbs < 16384 ∧ f.2.1.natAbs < 16384 ∧ 0 ≤ f.2.1 := by
  simp only [small, an_iff, decide_eq_true_eq, show ∀ a b, (Nat.blt a b = true) = (a < b) from fun a b => by simp [Nat.blt_eq]]

/-- one lane of a packed row -/
theorem lane (C : Rw) (i : ℕ) (f : Side) (hf : small f = true) (h1 : vW C.W i = f.1.natAbs ∧ sg C.W i = decide (f.1 < 0)) (h2 : vW C.b i = f.2.2.2.natAbs ∧ sg C.b i = decide (f.2.2.2 < 0))
    (h3 : vW C.n i = f.2.1.natAbs) (h4 : vW C.q i = f.2.2.1.natAbs ∧ sg C.q i = decide (f.2.2.1 < 0)) : Blk.co (Eo C i) 1 = f ∧ Blk.ab (Eo C i) = nab f := by
  obtain ⟨a1, a2, a3, a4⟩ := small_iff.mp hf
  have b2 := vb_vW C.b i (h2.1 ▸ a1)
  have b3 := vb_vW C.n i (h3 ▸ a3)
  have b4 := vb_vW C.q i (h4.1 ▸ a2)
  constructor
  · unfold Blk.co
    rw [eW_Eo, eb_Eo, en_Eo, eq_Eo, bW_Eo, bb_Eo, bq_Eo, b2, b3, b4, h1.1, h2.1, h3, h4.1]
    simp only [show Nat.beq 1 1 = true from rfl, true_iff]
    rw [sgn _ _ h1.2, sgn _ _ h2.2, sgn _ _ h4.2, Int.natAbs_of_nonneg a4]
  · rw [ab_Eo, b2, b3, b4, h1.1, h2.1, h3, h4.1]; rfl

theorem parts {f : Side} (h : nab f ≤ 65535) : f.1.natAbs < 131072 ∧ f.2.2.2.natAbs < 131072 ∧ f.2.1.natAbs < 131072 ∧ f.2.2.1.natAbs < 131072 := by
  obtain ⟨a, b, c, d⟩ := f
  have e : nab (a, b, c, d) = a.natAbs + d.natAbs + (b.natAbs + c.natAbs) := rfl
  rw [e] at h
  clear e
  dsimp only
  omega

theorem tileOK_sound {c : ℝ} (hc : c < 1) {n : ℕ} {s d : List ℕ} {L : List Bk} (good : Good c n s d L) {f0 f1 f2 : Side} {m : ℤ} (ok : tileOK L f0 f1 f2 m = true) : TileBound c f0 f1 f2 m := by
  simp only [tileOK, ff_eq, an_iff, decide_eq_true_eq, Nat.ble_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at ok
  obtain ⟨⟨s0, s1, s2⟩, ⟨hm, hA, hB⟩, ok⟩ := ok
  replace hm : (((m + 17179869184).toNat : ℕ) : ℤ) = m + 17179869184 := hm
  generalize (m + 17179869184).toNat = M at *
  obtain ⟨C, hC⟩ : ∃ C : Rw, C = ⟨0, pack f0.1 f1.1 f2.1, pack f0.2.2.2 f1.2.2.2 f2.2.2.2, pack f0.2.1 f1.2.1 f2.2.1, pack f0.2.2.1 f1.2.2.1 f2.2.2.1, 0, []⟩ := ⟨_, rfl⟩
  rw [← hC] at ok
  have cW : pack f0.1 f1.1 f2.1 = C.W := by rw [hC]
  have cb : pack f0.2.2.2 f1.2.2.2 f2.2.2.2 = C.b := by rw [hC]
  have cn : pack f0.2.1 f1.2.1 f2.2.1 = C.n := by rw [hC]
  have cq : pack f0.2.2.1 f1.2.2.1 f2.2.2.1 = C.q := by rw [hC]
  have hA' : nab f0 + (nab f1 + nab f2) ≤ 65535 := hA
  have b0 := parts ((Nat.le_add_right _ _).trans hA')
  have b1 := parts ((Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans hA'))
  have b2 := parts ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans hA'))
  have W := fld f0.1 f1.1 f2.1 b0.1 b1.1 b2.1
  have b := fld f0.2.2.2 f1.2.2.2 f2.2.2.2 b0.2.1 b1.2.1 b2.2.1
  have u := fld f0.2.1 f1.2.1 f2.2.1 b0.2.2.1 b1.2.2.1 b2.2.2.1
  have q := fld f0.2.2.1 f1.2.2.1 f2.2.2.1 b0.2.2.2 b1.2.2.2 b2.2.2.2
  rw [cW] at W
  rw [cb] at b
  rw [cn] at u
  rw [cq] at q
  clear hC cW cb cn cq
  have l0 := lane C 0 f0 s0 W.1 b.1 u.1.1 q.1
  have l1 := lane C 20 f1 s1 W.2.1 b.2.1 u.2.1.1 q.2.1
  have l2 := lane C 40 f2 s2 W.2.2 b.2.2 u.2.2.1 q.2.2
  have B := Row.face_sound (C := C) (t := fr) good (by decide : 12582912 < 16777216) (by decide : 12582912 < 16777216) (by decide : 12582912 < 16777216) (A := nab f0 + (nab f1 + nab f2))
    (show _ = Blk.ab (Eo C 0) + (Blk.ab (Eo C 20) + Blk.ab (Eo C 40)) by rw [l0.2, l1.2, l2.2]) hA' hB ok
  change BoxBound c 12582912 12582912 12582912 (Blk.co (Eo C 0) 1) (Blk.co (Eo C 20) 1) (Blk.co (Eo C 40) 1) _ at B
  rw [l0.1, l1.1, l2.1, hm, add_sub_cancel_right] at B
  intro R g0 g1 g2 t
  have inf {g} (h : prd R g ≤ c) : InF 12582912 (xs c R g) := by
    refine ⟨?_, Or.inl (by decide)⟩
    rw [show 12582912 % 4096 = 0 by decide, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr h) (by linarith))
  exact B R g0 g1 g2 t (inf t.s0) (inf t.s1) (inf t.s2)

end Lines.Forbid
end
#print axioms Lines.Forbid.tileOK_sound
