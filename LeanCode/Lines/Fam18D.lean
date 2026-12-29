import Lines.Fam18R

/-! # The dictionary of a family, tested in one pass

`FamD.dictOK` (Lines/Fam18R.lean) builds for every root star `r` the set of all rotations of the first `r` stars again, and tests all entries below it again: 84 root stars of 22 lines took 90 s and 8 GB.
`FamD.dict1` goes once through the root stars, adds the rotations of one star at a time and tests every entry only at the first root star that allows it. `FamD.dictOK_of`: this is enough. -/

noncomputable section
namespace Lines.Gen
open Tammes.FaceK (force)

/-- the rotations of a star and of its reflection -/
def clos1 (W : List ℕ) : List (List ℕ) := (List.range W.length).flatMap fun k => [W.rotate k, W.reverse.rotate k]
/-- the test of one entry `key` around a line of degree `d`; `B`: the stars that are allowed -/
def entB (cap : ℕ → ℕ) (low d : ℕ) (ds : List ℕ) (B key : ℕ) : Bool :=
  (key / 16 ^ d == d && allW ds (fun w => (B >>> val w) % 2 == 1 || Word.bad [] cap low (enc w)) [] (wordOf d key)) || Word.bad [] cap low key
/-- the entries `k .. c - 1` -/
def blkE (cap : ℕ → ℕ) (low dict d : ℕ) (ds : List ℕ) (B k c : ℕ) : Bool :=
  decide (k ≤ c) && (List.range (c - k)).all fun e => force (dict >>> (64 * (k + e)) % 2 ^ 40) fun key => entB cap low d ds B key
/-- the pass through the root stars from the number `r` on; the first `k` entries are tested -/
def passE (cap : ℕ → ℕ) (low dict rk d : ℕ) (ds : List ℕ) : List (List ℕ) → ℕ → ℕ → ℕ → Bool
  | [], r, B, k => blkE cap low dict d ds B k (rk >>> (16 * r) % 65536)
  | W :: l, r, B, k => force (rk >>> (16 * r) % 65536) fun c => blkE cap low dict d ds B k c && ((W.length == d && W.all (· < 16)) &&
      force (r + 1) fun r1 => force (B ||| bitsK (clos1 W)) fun B1 => passE cap low dict rk d ds l r1 B1 c)

theorem bitsK_append : ∀ a b : List (List ℕ), bitsK (a ++ b) = bitsK a ||| bitsK b
  | [], b => (Nat.zero_or _).symm
  | w :: a, b => by
    change 1 <<< valK w 0 ||| bitsK (a ++ b) = 1 <<< valK w 0 ||| bitsK a ||| bitsK b
    rw [bitsK_append a b, Nat.or_assoc]
theorem clos_succ {Ws : List (List ℕ)} {r : ℕ} {W : List ℕ} (h : Ws[r]? = some W) : clos Ws (r + 1) = clos Ws r ++ clos1 W := by
  unfold clos
  rw [List.take_add_one, h, List.flatMap_append]
  exact congrArg _ (List.append_nil _)
theorem tb_iff {B m : ℕ} : (B >>> m) % 2 = 1 ↔ B.testBit m = true := by rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, decide_eq_true_eq]
theorem clos_mono {Ws : List (List ℕ)} {i r : ℕ} (h : i ≤ r) {m : ℕ} (b : (bitsK (clos Ws i) >>> m) % 2 = 1) : (bitsK (clos Ws r) >>> m) % 2 = 1 := by
  have e : Ws.take r = Ws.take i ++ (Ws.take r).drop i := by
    conv_lhs => rw [← List.take_append_drop i (Ws.take r), List.take_take, Nat.min_eq_left h]
  have q : bitsK (clos Ws r) = bitsK (clos Ws i) ||| bitsK (((Ws.take r).drop i).flatMap clos1) := by
    rw [← bitsK_append]
    show bitsK ((Ws.take r).flatMap clos1) = bitsK ((Ws.take i).flatMap clos1 ++ _)
    rw [← List.flatMap_append, ← e]
  rw [tb_iff] at b ⊢
  rw [q, Nat.testBit_or, b, Bool.true_or]
theorem allW_mono {ds : List ℕ} {f g : List ℕ → Bool} (h : ∀ w, f w = true → g w = true) : ∀ (l acc : List ℕ), allW ds f acc l = true → allW ds g acc l = true
  | [], acc, t => h _ t
  | a :: l, acc, t => by
    unfold allW at t ⊢
    split at t
    · rename_i q
      rw [if_pos q]
      exact List.all_eq_true.mpr fun d hd => allW_mono h l _ (List.all_eq_true.mp t d hd)
    · rename_i q
      rw [if_neg q]
      exact allW_mono h l _ t

variable {cap : ℕ → ℕ} {low dict rk d : ℕ} {ds : List ℕ}
theorem entB_mono {B B' key : ℕ} (h : ∀ m, (B >>> m) % 2 = 1 → (B' >>> m) % 2 = 1) (t : entB cap low d ds B key = true) : entB cap low d ds B' key = true := by
  unfold entB at t ⊢
  rw [Bool.or_eq_true, Bool.and_eq_true] at t ⊢
  refine t.imp (fun ⟨a, b⟩ => ⟨a, allW_mono (fun w q => ?_) _ _ b⟩) id
  rw [Bool.or_eq_true, beq_iff_eq] at q ⊢
  exact q.imp (h _) id
theorem blk_ok {B k c e : ℕ} (t : blkE cap low dict d ds B k c = true) (h : k ≤ e) (l : e < c) : entB cap low d ds B (dict >>> (64 * e) % 2 ^ 40) = true := by
  unfold blkE at t
  rw [Bool.and_eq_true] at t
  have := List.all_eq_true.mp t.2 (e - k) (List.mem_range.mpr (by omega))
  rw [forceB, show k + (e - k) = e by omega] at this
  exact this

theorem pass_ok {Ws : List (List ℕ)} : ∀ (l pre : List (List ℕ)) (r B k : ℕ), Ws = pre ++ l → r = pre.length → B = bitsK (clos Ws r) → (pre.all fun W => W.length == d && W.all (· < 16)) = true →
    passE cap low dict rk d ds l r B k = true → (Ws.all fun W => W.length == d && W.all (· < 16)) = true ∧
      ∀ r', r ≤ r' → r' ≤ Ws.length → ∀ e, k ≤ e → e < rk >>> (16 * r') % 65536 → ∃ i ≤ r', entB cap low d ds (bitsK (clos Ws i)) (dict >>> (64 * e) % 2 ^ 40) = true
  | [], pre, r, B, k, hW, hr, hB, g, t => by
    rw [List.append_nil] at hW
    refine ⟨hW ▸ g, fun r' h1 h2 e h3 h4 => ?_⟩
    obtain rfl : r' = r := by rw [hW] at h2; omega
    exact ⟨r', le_rfl, hB ▸ blk_ok t h3 h4⟩
  | W :: l, pre, r, B, k, hW, hr, hB, g, t => by
    simp only [passE, forceB, Bool.and_eq_true] at t
    obtain ⟨t1, ⟨a, b⟩, t2⟩ := t
    have hx : Ws[r]? = some W := by rw [hW, hr]; simp
    have hc : bitsK (clos Ws (r + 1)) = B ||| bitsK (clos1 W) := by rw [clos_succ hx, bitsK_append, hB]
    obtain ⟨g', P⟩ := pass_ok l (pre ++ [W]) (r + 1) _ _ (by rw [hW]; simp) (by rw [hr]; simp) hc.symm
      (by rw [List.all_append, g, Bool.true_and]; show ((W.length == d && W.all _) && true) = true; rw [a, b]; rfl) t2
    refine ⟨g', fun r' h1 h2 e h3 h4 => ?_⟩
    by_cases q : e < rk >>> (16 * r) % 65536
    · exact ⟨r, h1, hB ▸ blk_ok t1 h3 q⟩
    · have : r ≠ r' := fun x => q (x ▸ h4)
      exact P r' (by omega) h2 e (by omega) h4

theorem key_low {D len e : ℕ} (h : e < len) : (D % (1 <<< (64 * len))) >>> (64 * e) % 2 ^ 40 = D >>> (64 * e) % 2 ^ 40 := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  by_cases hj : j < 40
  · rw [decide_eq_true (show 64 * e + j < 64 * len by omega), Bool.true_and]
  · rw [decide_eq_false hj, Bool.false_and, Bool.false_and]

/-- the dictionary of the family in one pass -/
def FamD.dict1 (F : FamD) (low : ℕ) (Ws : List (List ℕ)) : Bool :=
  F.rk >>> (16 * (Ws.length + 1)) == 0 && (dictHead F.dict (F.cnt Ws.length) && ((List.range (Ws.length + 1)).all (fun r => decide (F.cnt r ≤ F.cnt Ws.length)) &&
    (F.ds.all (· < 16) && passE Fours.cap low F.dict F.rk F.d F.ds Ws 0 0 0)))

/-- **One pass is enough.** -/
theorem FamD.dictOK_of {F : FamD} {Ws : List (List ℕ)} (t : F.dict1 low Ws = true) : F.dictOK low Ws = true := by
  unfold FamD.dict1 at t
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at t
  obtain ⟨t1, t2, t3, t4, t5⟩ := t
  obtain ⟨g, P⟩ := pass_ok (Ws := Ws) Ws [] 0 0 0 rfl rfl rfl rfl t5
  unfold FamD.dictOK
  rw [Bool.and_eq_true]
  refine ⟨t1, List.all_eq_true.mpr fun r hr => ?_⟩
  have hr' := List.mem_range.mp hr
  have c : F.cnt r ≤ F.cnt Ws.length := of_decide_eq_true (List.all_eq_true.mp t3 r hr)
  have key : ∀ e < F.cnt r, F.dc r >>> (64 * e) % 2 ^ 40 = F.dict >>> (64 * e) % 2 ^ 40 := fun e he => key_low he
  have z : F.dc r >>> (64 * F.cnt r) = 0 := by
    show (F.dict % (1 <<< (64 * F.cnt r))) >>> (64 * F.cnt r) = 0
    rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
  unfold FamD.dcOK
  rw [Bool.and_eq_true]
  constructor
  · unfold dictHead at t2 ⊢
    rw [Bool.and_eq_true] at t2 ⊢
    refine ⟨beq_iff_eq.mpr z, List.all_eq_true.mpr fun i hi => ?_⟩
    have hi := List.mem_range.mp hi
    have := List.all_eq_true.mp t2.2 i (List.mem_range.mpr (by omega))
    beta_reduce at this ⊢
    rw [key i hi]
    exact this
  · unfold badE
    rw [forceB, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨beq_iff_eq.mpr z, t4, List.all_eq_true.mpr fun W hW => List.all_eq_true.mp g W (List.mem_of_mem_take hW), List.all_eq_true.mpr fun e he => ?_⟩
    have he := List.mem_range.mp he
    beta_reduce
    rw [forceB, key e he]
    obtain ⟨i, hi, t⟩ := P r (Nat.zero_le _) (by omega) e (Nat.zero_le _) he
    exact entB_mono (fun m => clos_mono hi) t
end Lines.Gen
end
#print axioms Lines.Gen.FamD.dictOK_of
