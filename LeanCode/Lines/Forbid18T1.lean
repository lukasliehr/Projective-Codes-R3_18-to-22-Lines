import Lines.Forbid18TK
import Lines.RimBlk
import Tammes.GenPrice

/-! # The cheaper form of the packed rows with rim layer gives the old one: rows and (R1)

`blkT_ok` (`Lines/Forbid18T.lean`): a block that passes `blkT` (`Lines/Forbid18TK.lean`) passes `blkR` (`Lines/RimBlkK.lean`), for every table. -/

set_option linter.unusedVariables false
noncomputable section
namespace Lines.Forbid.G.Rt
open Lines.Forbid.G.Rr
open Lines.Forbid.V18 (one spr eN Vl)
open Tammes.FaceK (and2 force)
open Tammes.CertK.Blk (Bk Sd)
open Lines.Forbid.G.Pe (edQ edQ1)
local notation "dg" => dig 40 1099511627775

/-! ### One triangle -/
theorem u1_eq (c v U L : ℕ) : u1 c v U L = (v - c) * U + (c - v) * L := by
  unfold u1
  rw [brec]
  split_ifs with h
  · have h := ble_iff.mp h
    rw [Nat.sub_eq_zero_of_le h, Nat.zero_mul, Nat.add_zero]; rfl
  · have h : v ≤ c := by by_contra k; exact h (ble_iff.mpr (by omega))
    rw [Nat.sub_eq_zero_of_le h, Nat.zero_mul, Nat.zero_add]; rfl
theorem okT_congr {B : Bk} {m S S' : ℕ} (h : S = S') : okT B m S = okT B m S' := by rw [h]
/-- the common part of all triangles -/
abbrev nqB (B : Bk) (E : ℕ) : ℕ := nQ B (Nat.land E 16383) (Nat.shiftRight E 14)
theorem tT_eq (B : Bk) (E m p q r D1 D2 D3 : ℕ) : tT B (nqB B E) m p q r D1 D2 D3 = tl B m p q r D1 D2 D3 E E E := by
  unfold tT tl
  refine okT_congr ?_
  rw [u1_eq, u1_eq, u1_eq, u1_eq, u1_eq, u1_eq]
  unfold nqB nQ nR Pe.uH uR
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  ring
theorem tT1_eq (B : Bk) (E D0 m p q r D : ℕ) : tT1 B (nT B (nqB B E) D0) (Nat.shiftRight D0 14) m p q r D = tl B m p q r D D0 D0 E E E := by
  unfold tT1 tl nT
  refine okT_congr ?_
  rw [u1_eq, u1_eq, u1_eq, u1_eq, u1_eq, u1_eq]
  unfold nqB nQ nR Pe.uH uR
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  ring

/-! ### (R1) -/
theorem tA_eq (B : Bk) (E D0 cw p q D M : ℕ) : ∀ (ds : List Dg) (j : ℕ), tA B (nT B (nqB B E) D0) (Nat.shiftRight D0 14) cw p q D M ds j = lA B D0 E cw p q D E M ds j
  | [], _ => rfl
  | e :: ds, j => by
    have a : tA B (nT B (nqB B E) D0) (Nat.shiftRight D0 14) cw p q D M (e :: ds) j = and2 (force (wV cw j) fun r => force (Nat.sub (Nat.add M (Nat.land (Nat.shiftRight cw (Nat.add (Nat.mul 56 j) 16)) 1099511627775)) 1649267441664) fun m => tT1 B (nT B (nqB B E) D0) (Nat.shiftRight D0 14) m p q r D)
      (tA B (nT B (nqB B E) D0) (Nat.shiftRight D0 14) cw p q D M ds (Nat.succ j)) := rfl
    have b : lA B D0 E cw p q D E M (e :: ds) j = and2 (force (wV cw j) fun r => force (Nat.sub (Nat.add M (Nat.land (Nat.shiftRight cw (Nat.add (Nat.mul 56 j) 16)) 1099511627775)) 1649267441664) fun m => tl B m p q r D D0 D0 E E E)
      (lA B D0 E cw p q D E M ds (Nat.succ j)) := rfl
    rw [a, b, force_eq, force_eq, force_eq, force_eq, tT1_eq, tA_eq B E D0 cw p q D M ds]
theorem wV_fld (cw j : ℕ) : wV cw j = Nat.land (fld cw j) 65535 := by
  unfold wV fld
  rw [mask16, mask16, show (72057594037927935 : ℕ) = 2 ^ 56 - 1 by norm_num]
  rw [show Nat.land (Nat.shiftRight cw (Nat.mul 56 j)) (2 ^ 56 - 1) = Nat.shiftRight cw (Nat.mul 56 j) % 2 ^ 56 from Nat.and_two_pow_sub_one_eq_mod _ 56, show (65536 : ℕ) = 2 ^ 16 by norm_num, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by norm_num : 16 ≤ 56))]
theorem pr_fld (cw j : ℕ) : Nat.land (Nat.shiftRight cw (Nat.add (Nat.mul 56 j) 16)) 1099511627775 = Nat.shiftRight (fld cw j) 16 := by
  unfold fld
  rw [mask40, show (72057594037927935 : ℕ) = 2 ^ 56 - 1 by norm_num, show Nat.land (Nat.shiftRight cw (Nat.mul 56 j)) (2 ^ 56 - 1) = Nat.shiftRight cw (Nat.mul 56 j) % 2 ^ 56 from Nat.and_two_pow_sub_one_eq_mod _ 56]
  have e : Nat.shiftRight cw (Nat.add (Nat.mul 56 j) 16) = Nat.shiftRight cw (Nat.mul 56 j) / 2 ^ 16 := by
    rw [shr, shr, Nat.div_div_eq_div_mul, ← pow_add]
  rw [e, shr _ 16, show (2 : ℕ) ^ 56 = 2 ^ 16 * 2 ^ 40 by norm_num, Nat.mod_mul_right_div_self, show (1099511627776 : ℕ) = 2 ^ 40 by norm_num]
theorem alq_cons (cw : ℕ) (e : Dg) (ds : List Dg) (j : ℕ) : alq cw (e :: ds) j = and2 (Nat.beq (fld cw j) (fld cw 0)) (alq cw ds (Nat.succ j)) := rfl
/-- the test of one degree -/
def oneA (B : Bk) (D0 E0 cw p q D E M j : ℕ) : Bool :=
  tl B (Nat.sub (Nat.add M (Nat.land (Nat.shiftRight cw (Nat.add (Nat.mul 56 j) 16)) 1099511627775)) 1649267441664) p q (wV cw j) D D0 D0 E E0 E0
theorem lA_cons' (B : Bk) (D0 E0 cw p q D E M : ℕ) (e : Dg) (ds : List Dg) (j : ℕ) : lA B D0 E0 cw p q D E M (e :: ds) j = and2 (oneA B D0 E0 cw p q D E M j) (lA B D0 E0 cw p q D E M ds (Nat.succ j)) := by
  have h : lA B D0 E0 cw p q D E M (e :: ds) j = and2 (force (wV cw j) fun r => force (Nat.sub (Nat.add M (Nat.land (Nat.shiftRight cw (Nat.add (Nat.mul 56 j) 16)) 1099511627775)) 1649267441664) fun m => tl B m p q r D D0 D0 E E0 E0)
    (lA B D0 E0 cw p q D E M ds (Nat.succ j)) := rfl
  unfold oneA; rw [h, force_eq, force_eq]
theorem oneA_eq {B : Bk} {D0 E0 cw p q D E M j : ℕ} (h : fld cw j = fld cw 0) : oneA B D0 E0 cw p q D E M j = oneA B D0 E0 cw p q D E M 0 := by
  unfold oneA; rw [pr_fld, pr_fld, wV_fld, wV_fld, h]
theorem lA_all {B : Bk} {D0 E0 cw p q D E M : ℕ} (o : oneA B D0 E0 cw p q D E M 0 = true) : ∀ {ds : List Dg} {j : ℕ}, alq cw ds j = true → lA B D0 E0 cw p q D E M ds j = true
  | [], _, _ => rfl
  | e :: ds, j, h => by
    rw [alq_cons] at h
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    rw [lA_cons']
    exact and2_iff.mpr ⟨(oneA_eq (beq_iff.mp h1)).trans o, lA_all o h2⟩
theorem lA_ds1 {B : Bk} {D0 E0 cw p q D E M : ℕ} {ds : List Dg} (h : lA B D0 E0 cw p q D E M (ds1 cw ds) 0 = true) : lA B D0 E0 cw p q D E M ds 0 = true := by
  unfold ds1 at h
  rw [brec] at h
  split_ifs at h with a
  · cases ds with
    | nil => rfl
    | cons e ds =>
      have h : lA B D0 E0 cw p q D E M [e] 0 = true := h
      rw [lA_cons'] at h
      exact lA_all (and2_iff.mp h).1 a
  · exact h
theorem t1b_ok {B : Bk} {E D0 cw V R c a b W : ℕ} {ds : List Dg} (hE : Nat.land (Nat.shiftRight W 40) 268435455 = E)
    (h : t1b B (nT B (nqB B E) D0) (Nat.shiftRight D0 14) cw V R c a b W (ds1 cw ds) = true) : l1b B D0 E cw V R c a b W ds = true := by
  unfold t1b at h
  unfold l1b
  rw [brec, brec] at h ⊢
  split_ifs at h ⊢ with h1 h2
  · rfl
  · rfl
  · simp only [force_eq] at h ⊢
    rw [tA_eq] at h
    rw [hE]
    exact lA_ds1 h
/-- the sides `W, W >> 108, …` have the common value `E` -/
def EqE (E : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | r + 1, W => Nat.land (Nat.shiftRight W 40) 268435455 = E ∧ EqE E r (Nat.shiftRight W 108)
theorem tp1_ok {B : Bk} {E D0 cw V R c : ℕ} {ds : List Dg} : ∀ {r W : ℕ}, EqE E r W → tp1 B (nT B (nqB B E) D0) (Nat.shiftRight D0 14) cw V R c (ds1 cw ds) r W = true → lp1 B D0 E cw V R c ds r W = true
  | 0, _, _, _ => rfl
  | r + 1, W, he, h => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    exact and2_iff.mpr ⟨t1b_ok he.1 h1, tp1_ok he.2 h2⟩
end Lines.Forbid.G.Rt
end
