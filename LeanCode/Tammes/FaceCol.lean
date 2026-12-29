import Tammes.FaceColK
import Tammes.MainCol
import Tammes.CertSound

/-! # Bounds of the tiles for all colours: soundness

`colOK_sound`: the check `colOK` proves the hypothesis of the theorem `sum_colours` for every colouring by natural numbers (they are taken modulo the number `c` of colours;
for `c = 4` the degrees 4, 5, 6, 7 are the colours 0, 1, 2, 3). -/

namespace Tammes.CertK
open FaceK (force and2)

theorem mn_eq (a b : ℕ) : mn a b = min a b := by
  unfold mn; cases h : Nat.blt a b with
  | true => have : a < b := by simpa using h
            exact (min_eq_left this.le).symm
  | false => have : ¬ a < b := fun k => by rw [show Nat.blt a b = true by simpa using k] at h; cases h
             exact (min_eq_right (not_lt.mp this)).symm
theorem mx_eq (a b : ℕ) : mx a b = max a b := by
  unfold mx; cases h : Nat.blt a b with
  | true => have : a < b := by simpa using h
            exact (max_eq_right this.le).symm
  | false => have : ¬ a < b := fun k => by rw [show Nat.blt a b = true by simpa using k] at h; cases h
             exact (max_eq_left (not_lt.mp this)).symm

/-- the field without the rule for equal opposite colours -/
def cF (c E a b s t : ℕ) : ℕ := (E >>> (31 * (c * c * (c * min a b + max a b) + (c * min s t + max s t)))) % 2147483648
theorem cE_eq (c E a b s t : ℕ) : cE c E a b s t = if s = t then cF c E a b s t % 1048576 else cF c E a b s t := by
  have h : cE c E a b s t = Bool.rec (motive := fun _ => ℕ) (cF c E a b s t) (cF c E a b s t % 1048576) (Nat.beq s t) := by
    unfold cF; rw [← mn_eq, ← mx_eq, ← mn_eq, ← mx_eq]; rfl
  rw [h]
  by_cases z : s = t
  · rw [if_pos z, show Nat.beq s t = true by subst z; exact Nat.beq_refl _]
  · rw [if_neg z, show Nat.beq s t = false from Bool.eq_false_iff.mpr fun k => z (Nat.eq_of_beq_eq_true k)]
theorem cE_ends (c E a b s t : ℕ) : cE c E b a s t = cE c E a b s t := by
  have : cF c E b a s t = cF c E a b s t := by unfold cF; rw [min_comm b, max_comm b]
  rw [cE_eq, cE_eq, this]
theorem cE_opp (c E a b s t : ℕ) : cE c E a b t s = cE c E a b s t := by
  have : cF c E a b t s = cF c E a b s t := by unfold cF; rw [min_comm t, max_comm t]
  rw [cE_eq, cE_eq, this]; simp only [eq_comm]
theorem cE_ite (c E a b s t : ℕ) : ∃ e < 2147483648, cE c E a b s t = if s = t then e % 1048576 else e :=
  ⟨cF c E a b s t, Nat.mod_lt _ (by norm_num), cE_eq ..⟩
theorem cO_eq (s t : ℕ) : cO s t = if s < t then 1 else 0 := by
  unfold cO; cases h : Nat.blt s t with
  | true => have : s < t := by simpa using h
            rw [if_pos this]
  | false => have : ¬ s < t := fun k => by rw [show Nat.blt s t = true by simpa using k] at h; cases h
             rw [if_neg this]

/-- the weights that the numbers `A, E` describe -/
noncomputable def colW (c A E : ℕ) : ColW where
  w a := -(wt A (a % c) : ℤ)
  n a b s t := fn (cE c E (a % c) (b % c) (s % c) (t % c))
  q a b s t := fq (cE c E (a % c) (b % c) (s % c) (t % c))
  b a b s t := if cE c E (a % c) (b % c) (s % c) (t % c) >>> 30 = cO (s % c) (t % c) then (fb (cE c E (a % c) (b % c) (s % c) (t % c)) : ℤ) else -(fb (cE c E (a % c) (b % c) (s % c) (t % c)) : ℤ)

/-- the bound of a tile -/
noncomputable def colP (c Q : ℕ) (p q r : ℕ × ℕ) : ℤ := -(cFee c Q (c * (p.1 % c) + p.2 % c) (c * (q.1 % c) + q.2 % c) (c * (r.1 % c) + r.2 % c) : ℤ)

theorem colW_ok (c A E : ℕ) : (colW c A E).Ok where
  n0 _ _ _ _ := Int.natCast_nonneg _
  q0 _ _ _ _ := Int.natCast_nonneg _
  ne i j k l := by simp only [colW, cE_ends c E (i % c)]
  qe i j k l := by simp only [colW, cE_ends c E (i % c)]
  be i j k l := by simp only [colW, cE_ends c E (i % c)]
  no i j k l := by simp only [colW, cE_opp c E _ _ (k % c)]
  qo i j k l := by simp only [colW, cE_opp c E _ _ (k % c)]
  bo i j k l := by
    simp only [colW, cE_opp c E _ _ (k % c)]
    obtain ⟨e, he, h⟩ := cE_ite c E (i % c) (j % c) (k % c) (l % c)
    rw [h]
    by_cases z : k % c = l % c
    · have : fb (e % 1048576) = 0 := by unfold fb; rw [Nat.shiftRight_eq_div_pow]; omega
      rw [if_pos z, this]; simp
    · rw [if_neg z, cO_eq, cO_eq, Nat.shiftRight_eq_div_pow]
      have : e / 2 ^ 30 = 0 ∨ e / 2 ^ 30 = 1 := by omega
      generalize e / 2 ^ 30 = d at this ⊢
      rcases Nat.lt_or_gt_of_ne z with a | a <;> rcases this with b | b <;> subst b <;> simp [a, not_lt.mpr a.le]

theorem rec_true {b x : Bool} (h : @Bool.rec (fun _ => Bool) true x b = true) (hb : b = true) : x = true := by rwa [hb] at h

variable {c0 : ℝ} {n : ℕ} {l : List ℕ} {T : Tb} {c A E Q : ℕ}
theorem colRow_sound (g : Grid c0 n l) (h : Small n l) (t : TbOk n l T) {i j k : ℕ} (ok : colRow T c A E Q i j k = true) :
    (cFee c Q j k i = cFee c Q i j k ∧ cFee c Q k i j = cFee c Q i j k ∧ cFee c Q k j i = cFee c Q i j k ∧ cFee c Q j i k = cFee c Q i j k ∧ cFee c Q i k j = cFee c Q i j k) ∧
    TileBound c0 (cof (wt A (i / c) + wt A (j / c)) (cE c E (i / c) (j / c) (k / c) (k % c)) (cO (k / c) (k % c)))
      (cof (wt A (j / c) + wt A (k / c)) (cE c E (j / c) (k / c) (i / c) (i % c)) (cO (i / c) (i % c)))
      (cof (wt A (k / c) + wt A (i / c)) (cE c E (k / c) (i / c) (j / c) (j % c)) (cO (j / c) (j % c))) (-(cFee c Q i j k : ℤ)) := by
  have e : colRow T c A E Q i j k = and2 (and2 (Nat.beq (cFee c Q j k i) (cFee c Q i j k)) (and2 (Nat.beq (cFee c Q k i j) (cFee c Q i j k)) (and2 (Nat.beq (cFee c Q k j i) (cFee c Q i j k))
      (and2 (Nat.beq (cFee c Q j i k) (cFee c Q i j k)) (Nat.beq (cFee c Q i k j) (cFee c Q i j k))))))
    (sd T.a (wt A (i / c) + wt A (j / c)) (cE c E (i / c) (j / c) (k / c) (k % c)) (cO (k / c) (k % c)) fun S0 A0 =>
     sd T.b (wt A (j / c) + wt A (k / c)) (cE c E (j / c) (k / c) (i / c) (i % c)) (cO (i / c) (i % c)) fun S1 A1 =>
     sd T.c (wt A (k / c) + wt A (i / c)) (cE c E (k / c) (i / c) (j / c) (j % c)) (cO (j / c) (j % c)) fun S2 A2 =>
     and2 (Nat.ble (A0 + (A1 + A2)) 4095) (and2 (Nat.ble (cFee c Q i j k) (262144 * (A0 + (A1 + A2)))) (le T.one (S0 + (S1 + S2)) (262144 * (A0 + (A1 + A2)) - cFee c Q i j k)))) := rfl
  rw [e] at ok
  clear e
  simp only [sd_eq, and2_iff] at ok
  obtain ⟨⟨s1, s2, s3, s4, s5⟩, hN, hp, hl⟩ := ok
  refine ⟨⟨Nat.eq_of_beq_eq_true s1, Nat.eq_of_beq_eq_true s2, Nat.eq_of_beq_eq_true s3, Nat.eq_of_beq_eq_true s4, Nat.eq_of_beq_eq_true s5⟩, ?_⟩
  have hN := Nat.le_of_ble_eq_true hN
  have hp := Nat.le_of_ble_eq_true hp
  refine g _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ fun r hr i0 i1 i2 hi => ?_
  iterate 6 exact Int.natCast_nonneg _
  refine (face_nodes h t hN (by omega) hl hr hi).trans (le_of_eq ?_)
  rw [Nat.cast_sub hp]; push_cast; ring

/-- **The check of all colours**: the hypothesis `h` of `sum_colours`. -/
theorem colOK_sound (g : Grid c0 n l) (h : Small n l) (t : TbOk n l T) (hc : 0 < c) (ok : ∀ i < c * c, colPart T c A E Q i = true) (p q r : ℕ × ℕ) :
    ColTile c0 (colW c A E) (colP c Q) p q r := by
  let code : ℕ × ℕ → ℕ := fun p => c * (p.1 % c) + p.2 % c
  have lt (p : ℕ × ℕ) : code p < c * c := by
    have a := Nat.mod_lt p.1 hc
    have b := Nat.mod_lt p.2 hc
    calc c * (p.1 % c) + p.2 % c < c * (p.1 % c) + c := by omega
      _ = c * (p.1 % c + 1) := by ring
      _ ≤ c * c := Nat.mul_le_mul_left _ a
  have dv (p : ℕ × ℕ) : code p / c = p.1 % c := by
    show (c * (p.1 % c) + p.2 % c) / c = _
    rw [Nat.mul_add_div hc, Nat.div_eq_of_lt (Nat.mod_lt _ hc), Nat.add_zero]
  have md (p : ℕ × ℕ) : code p % c = p.2 % c := by
    show (c * (p.1 % c) + p.2 % c) % c = _
    rw [Nat.mul_add_mod, Nat.mod_mod]
  have row (i j k : ℕ) (hj : j < c * c) (hk : k < c * c) (ij : i ≤ j) (jk : j ≤ k) : colRow T c A E Q i j k = true := by
    have a := all_iff.mp (ok i (by omega)) j hj
    have b := all_iff.mp (rec_true a (Nat.ble_eq.mpr ij)) k hk
    exact rec_true b (Nat.ble_eq.mpr jk)
  -- the numbers do not depend on the order
  have sorted (i j k : ℕ) (hi : i < c * c) (hj : j < c * c) (hk : k < c * c) : cFee c Q i j k = cFee c Q j k i ∧ cFee c Q i j k = cFee c Q k j i := by
    have s (i j k : ℕ) (hj : j < c * c) (hk : k < c * c) (ij : i ≤ j) (jk : j ≤ k) := (colRow_sound g h t (row i j k hj hk ij jk)).1
    rcases le_total i j with a | a <;> rcases le_total j k with b | b <;> rcases le_total i k with d | d
    · obtain ⟨s1, s2, s3, s4, s5⟩ := s i j k hj hk a b; omega
    · obtain ⟨s1, s2, s3, s4, s5⟩ := s i j k hj hk a b; omega
    · obtain ⟨s1, s2, s3, s4, s5⟩ := s i k j hk hj d b; omega
    · obtain ⟨s1, s2, s3, s4, s5⟩ := s k i j hi hj d a; omega
    · obtain ⟨s1, s2, s3, s4, s5⟩ := s j i k hi hk a d; omega
    · obtain ⟨s1, s2, s3, s4, s5⟩ := s j k i hk hi b d; omega
    · obtain ⟨s1, s2, s3, s4, s5⟩ := s k j i hj hi b a; omega
    · obtain ⟨s1, s2, s3, s4, s5⟩ := s k j i hj hi b a; omega
  refine ColTile.of_sorted (colW_ok c A E) code (ok := fun _ => True) (fun p q r => ?_) (fun p q r => ?_) (fun p q r _ _ _ a b => ?_) p q r trivial trivial trivial
  · exact congrArg (fun x : ℕ => -(x : ℤ)) (sorted _ _ _ (lt p) (lt q) (lt r)).1
  · exact congrArg (fun x : ℕ => -(x : ℤ)) (sorted _ _ _ (lt p) (lt q) (lt r)).2
  · have key := (colRow_sound g h t (row _ _ _ (lt q) (lt r) a b)).2
    simp only [dv, md] at key
    have f (x y z : ℕ × ℕ) : cof (wt A (x.1 % c) + wt A (y.1 % c)) (cE c E (x.1 % c) (y.1 % c) (z.1 % c) (z.2 % c)) (cO (z.1 % c) (z.2 % c)) = (colW c A E).f x y z := by
      unfold cof ColW.f colW; simp only [Prod.mk.injEq, and_true]; push_cast; ring
    rw [f, f, f] at key
    exact key

/-- the bounds for the degrees or colours 4, 5, 6, 7 in the order corner, opposite, corner, opposite, corner, opposite -/
noncomputable def gM4 (Q a a' b b' c c' : ℕ) : ℤ := colP 4 Q (a, a') (b, b') (c, c')

open Hull27 in
/-- **The prices of the search and of the colours**, from the check of all colours -/
theorem prices4_of {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {A E Q : ℕ} {W : ℕ → ℤ} (H : IsHull T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1)
    (h : ∀ p q r, ColTile c0 (colW 4 A E) (colP 4 Q) p q r) (hW : ∀ d, 4 ≤ d → d ≤ 7 → W d * 10000000000 + 4117748322926592 * (wt A (d % 4) : ℤ) ≤ 0) : Prices4 T W (gM4 Q) := by
  refine prices4 H.sphere.toRegular H.toMetric s h1 (colW_ok 4 A E) (fun p q r _ _ _ => h p q r) (fun _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl) fun d hd => ?_
  have a : ((W d * 10000000000 + 4117748322926592 * (wt A (d % 4) : ℤ) : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := by exact_mod_cast hW d hd.1 hd.2
  push_cast at a
  have b : (0 : ℝ) ≤ (wt A (d % 4) : ℝ) := Nat.cast_nonneg _
  have c := mul_le_mul_of_nonneg_left pi_hi.le b
  show (W d : ℝ) ≤ 2 * Real.pi * ((-(wt A (d % 4) : ℤ) : ℤ) : ℝ) * 2 ^ 16
  push_cast
  linarith

end Tammes.CertK
