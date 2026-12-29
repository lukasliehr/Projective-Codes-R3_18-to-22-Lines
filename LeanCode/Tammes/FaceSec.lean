import Tammes.FaceIv
import Tammes.FaceFun

/-! # Soundness of the bounds of the second derivatives -/
noncomputable section
namespace Tammes.FaceK
open Tammes.Face

/-- `S = (1 - c0)/2` -/
def Sr (G : Par) : ℝ := ((G.cd - G.cn : ℕ) : ℝ) / (2 * G.cd)

theorem mem_sS {G : Par} (hd : 0 < G.cd) {x : ℝ} {I : Iv} (hx : Mem x I) : Mem (Sr G * x) (sS G I) := by
  have dv : ∀ a b : ℕ, 0 < b → (a : ℝ) / b < ((a / b : ℕ) : ℝ) + 1 := fun a b hb => by
    have b0 : (0 : ℝ) < b := by exact_mod_cast hb
    rw [div_lt_iff₀ b0]
    have := Nat.lt_div_mul_add (a := a) hb
    have t : a < (a / b + 1) * b := by nlinarith
    exact_mod_cast t
  have di : ∀ (a : ℤ) (b : ℕ), 0 < b → ((a / (b : ℤ) : ℤ) : ℝ) ≤ a / b ∧ (a : ℝ) / b < ((a / (b : ℤ) : ℤ) : ℝ) + 1 := fun a b hb => by
    have b0 : (0 : ℝ) < b := by exact_mod_cast hb
    have b1 : (0 : ℤ) < b := by exact_mod_cast hb
    have t1 : (a / (b : ℤ)) * b ≤ a := Int.ediv_mul_le a b1.ne'
    have t2 : a < (a / (b : ℤ) + 1) * b := Int.lt_ediv_add_one_mul_self a b1
    constructor
    · rw [le_div_iff₀ b0]; exact_mod_cast t1
    · rw [div_lt_iff₀ b0]; exact_mod_cast t2
  have c0 : 0 < 2 * G.cd := by omega
  have e1 : ((sS G I).m : ℝ) = ((I.m * ((G.cd - G.cn : ℕ) : ℤ) / ((2 * G.cd : ℕ) : ℤ) : ℤ) : ℝ) := rfl
  have e2 : ((sS G I).r : ℝ) = ((I.r * (G.cd - G.cn) / (2 * G.cd) : ℕ) : ℝ) + 2 := by
    show ((I.r * (G.cd - G.cn) / (2 * G.cd) + 2 : ℕ) : ℝ) = _; push_cast; rfl
  have a1 := di (I.m * ((G.cd - G.cn : ℕ) : ℤ)) (2 * G.cd) c0
  have a2 := dv (I.r * (G.cd - G.cn)) (2 * G.cd) c0
  unfold Mem at *
  rw [e1, e2]
  unfold Sr
  generalize ((I.m * ((G.cd - G.cn : ℕ) : ℤ) / ((2 * G.cd : ℕ) : ℤ) : ℤ) : ℝ) = A at *
  generalize ((I.r * (G.cd - G.cn) / (2 * G.cd) : ℕ) : ℝ) = B at *
  rw [Int.cast_mul, Int.cast_natCast] at a1
  rw [Nat.cast_mul] at a2
  have w0 : (0 : ℝ) ≤ ((G.cd - G.cn : ℕ) : ℝ) := Nat.cast_nonneg _
  generalize ((G.cd - G.cn : ℕ) : ℝ) = W at *
  have d0 : (0 : ℝ) < ((2 * G.cd : ℕ) : ℝ) := by exact_mod_cast c0
  rw [show (2 : ℝ) * (G.cd : ℝ) = ((2 * G.cd : ℕ) : ℝ) by push_cast; ring]
  generalize ((2 * G.cd : ℕ) : ℝ) = D at *
  have q := mul_le_mul_of_nonneg_right hx (div_nonneg w0 d0.le)
  have e : W / D * x * 2 ^ 30 = (I.m : ℝ) * W / D + (x * 2 ^ 30 - I.m) * (W / D) := by ring
  have q' : |(x * 2 ^ 30 - I.m) * (W / D)| ≤ (I.r : ℝ) * W / D := by
    rw [abs_mul, abs_of_nonneg (div_nonneg w0 d0.le), mul_div_assoc]; exact q
  rw [e]
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, q'.1, q'.2]

/-- The data of a level or strip contain the values at `Q`. -/
structure LvOK (S Q : ℝ) (L : Lv) : Prop where
  TQ : Mem (1 + Q * Q) L.TQ
  s : Mem (S * (1 + Q * Q)) L.s
  p2 : Mem (1 - S * (1 + Q * Q)) L.p2
  ki : Mem (kap S Q)⁻¹ L.ki
  z : Mem (L.μ * Q * (S * (1 + Q * Q))) L.z
  z2 : Mem (L.μ * Q * (S * (1 + Q * Q)) * (L.μ * Q * (S * (1 + Q * Q)))) L.z2
  c1 : Mem (((Int.mul L.μ L.μ : ℤ) : ℝ) * (S * (1 + Q * Q) * (1 + (3 : ℤ) * (Q * Q)))
    + L.μ * Q * (S * (1 + Q * Q)) * (L.μ * Q * (S * (1 + Q * Q))) * (1 - S * (1 + Q * Q))⁻¹) L.c1
  mQ : Mem (L.μ * Q) L.mQ
  pos : 0 < Face.p2 S Q

theorem p2_eq (S Q : ℝ) : Face.p2 S Q = 1 - S * (1 + Q * Q) := by unfold Face.p2; ring

theorem level_sound {G : Par} (hd : 0 < G.cd) {Q : ℝ} {QI κI : Iv} {μ : ℤ} {f : Lv → Bool} (h : level G QI κI μ f = true)
    (hQ : Mem Q QI) (hκ : Mem (kap (Sr G) Q) κI) : ∃ L, LvOK (Sr G) Q L ∧ L.μ = μ ∧ f L = true := by
  unfold level at h
  obtain ⟨Q2, m1, h⟩ := step h (mem_mul hQ hQ)
  obtain ⟨TQ, m2, h⟩ := step h (mem_add mem_one m1)
  obtain ⟨s, m3, h⟩ := step h (mem_sS hd m2)
  obtain ⟨p, m4, h⟩ := step h (mem_sub mem_one m3)
  obtain ⟨k0, ki, m5, h⟩ := stepInv h hκ
  obtain ⟨p0, pi, m6, h⟩ := stepInv h m4
  obtain ⟨mQ, m7, h⟩ := step h (mem_scl μ hQ)
  obtain ⟨z, m8, h⟩ := step h (mem_mul m7 m3)
  obtain ⟨z2, m9, h⟩ := step h (mem_mul m8 m8)
  obtain ⟨c1, m10, h⟩ := step h (mem_add (mem_scl (Int.mul μ μ) (mem_mul m3 (mem_add mem_one (mem_scl 3 m1)))) (mem_mul m9 m6))
  refine ⟨⟨TQ, s, p, ki, z, c1, z2, mQ, μ⟩, ?_, rfl, h⟩
  have P0 : 0 < Face.p2 (Sr G) Q := by rw [p2_eq]; exact p0
  clear h
  constructor
  · exact m2
  · exact m3
  · exact m4
  · exact m5
  · exact m8
  · exact m9
  · exact m10
  · exact m7
  · exact P0

theorem second_sound {S Q P a : ℝ} {L : Lv} {al PI o : Iv} {f : Iv → Iv → Iv → Iv → Bool} (H : LvOK S Q L) (h : second L al PI o f = true)
    (ha : Mem a al) (hP : Mem P PI) (ho : Mem (omF S P Q) o) :
    ∃ F : Fin 4 → Iv, (∀ j, Mem (fn2 S a (-L.μ) P Q j) (F j)) ∧ f (F 0) (F 1) (F 2) (F 3) = true := by
  unfold second at h
  obtain ⟨P2, m1, h⟩ := step h (mem_mul hP hP)
  obtain ⟨T, mT, h⟩ := step h (mem_add mem_one m1)
  obtain ⟨GI, mG, h⟩ := step h (mem_add H.p2 m1)
  obtain ⟨g0, Gi, mGi, h⟩ := stepInv h mG
  obtain ⟨t0, Ti, mTi, h⟩ := stepInv h mT
  obtain ⟨kG, mk, h⟩ := step h (mem_mul H.ki mGi)
  obtain ⟨PT, mPT, h⟩ := step h (mem_mul hP mT)
  obtain ⟨a2, ma2, h⟩ := step h (mem_mul ha ha)
  obtain ⟨aT, maT, h⟩ := step h (mem_mul ha mT)
  obtain ⟨aP, maP, h⟩ := step h (mem_mul ha hP)
  obtain ⟨t1, mt1, h⟩ := step h (mem_mul (mem_mul ma2 mPT) (mem_mul H.p2 H.s))
  obtain ⟨t2, mt2, h⟩ := step h (mem_mul (mem_mul maT H.z) (mem_sub m1 H.p2))
  obtain ⟨t3, mt3, h⟩ := step h (mem_mul hP (mem_add (mem_mul H.c1 mG) (mem_scl 2 H.z2)))
  have k0 := kap_pos H.pos
  have k2 := kap_sq H.pos
  have pe := p2_eq S Q
  have pp := H.pos
  have se : S * (1 + Q * Q) = 1 - Face.p2 S Q := by rw [pe]; ring
  have se' : S * (1 + Q ^ 2) = 1 - Face.p2 S Q := by rw [pe]; ring
  have G0 : 0 < Face.p2 S Q + P ^ 2 := by positivity
  have T0 : (1 : ℝ) + P * P ≠ 0 := t0.ne'
  obtain ⟨o2, mo2, h⟩ := step h ((mem_mul (mem_mul mk mGi) (mem_add (mem_scl 2 (mem_sub mt2 mt1)) mt3)).congr (y := om2 S a (-L.μ) P Q) (by
    unfold om2
    rw [se', se, show (1 : ℝ) - (1 - Face.p2 S Q) = Face.p2 S Q by ring]
    rw [show Face.p2 S Q + P * P = Face.p2 S Q + P ^ 2 by ring]
    rw [show Int.mul L.μ L.μ = L.μ * L.μ from rfl]
    push_cast
    generalize Face.p2 S Q = p at *
    generalize kap S Q = K at *
    field_simp
    ring))
  obtain ⟨o1, mo1, h⟩ := step h ((mem_mul mk (mem_sub (mem_mul hP H.z) (mem_mul maT H.p2))).congr (y := om1 S a (-L.μ) P Q) (by
    unfold om1
    rw [se', se, show (1 : ℝ) - (1 - Face.p2 S Q) = Face.p2 S Q by ring]
    rw [show Face.p2 S Q + P * P = Face.p2 S Q + P ^ 2 by ring]
    generalize Face.p2 S Q = p at *
    generalize kap S Q = K at *
    field_simp
    ring))
  obtain ⟨xp, mxp, h⟩ := step h ((mem_mul H.TQ mTi).congr (y := 1 + xF P Q) (by unfold xF; ring))
  obtain ⟨x1', mx1, h⟩ := step h ((mem_scl 2 (mem_mul mxp (mem_add maP H.mQ))).congr (y := x1 a (-L.μ) P Q) (by unfold x1; push_cast; ring))
  obtain ⟨x2', mx2, h⟩ := step h ((mem_scl 2 (mem_mul mxp (mem_add (mem_add (mem_sub (mem_mul maP maP) ma2) (mem_scl 4 (mem_mul maP H.mQ)))
    (mem_add (mem_scl 3 (mem_mul H.mQ H.mQ)) (mem_cst (Int.mul L.μ L.μ)))))).congr (y := x2 a (-L.μ) P Q) (by
      rw [show Int.mul L.μ L.μ = L.μ * L.μ from rfl]; unfold x2; push_cast; ring))
  obtain ⟨x, mx, h⟩ := step h ((mem_sub mxp mem_one).congr (y := xF P Q) (by ring))
  obtain ⟨xo2, mxo2, h⟩ := step h (mem_mul mx mo2)
  obtain ⟨x1o1, mx1o1, h⟩ := step h (mem_mul mx1 mo1)
  obtain ⟨n2, mn2, h⟩ := step h (mem_add (mem_add (mem_mul mx2 ho) (mem_scl 2 mx1o1)) mxo2)
  obtain ⟨q2, mq2, h⟩ := step h (mem_add (mem_add (mem_mul (mem_scl 2 (mem_add (mem_mul mx1 mx1) (mem_mul mx mx2))) ho) (mem_scl 4 (mem_mul mx mx1o1))) (mem_mul mx mxo2))
  refine ⟨![o2, x2', n2, q2], fun j => ?_, h⟩
  match j with
  | 0 => exact mo2
  | 1 => exact mx2
  | 2 => exact mn2.congr (by simp only [fn2]; push_cast; ring)
  | 3 => exact mq2.congr (by simp only [fn2]; push_cast; ring)
end Tammes.FaceK
