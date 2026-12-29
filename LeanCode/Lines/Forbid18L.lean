import Lines.ForbidDig
import Lines.Forbid18VK

/-! # Numbers with lanes

`Ls P m f`: the number with the `m` digits `f 0, …, f (m - 1)` in lanes of `P` bits. Every operation of `Lines/Forbid18VK.lean` is an operation on the functions `f`. -/

noncomputable section
open Finset
namespace Lines.Forbid.V18

/-- `m` lanes of `P` bits -/
def Ls (P m : ℕ) (f : ℕ → ℕ) : ℕ := ∑ u ∈ range m, f u * 2 ^ (P * u)
variable {P m s : ℕ} {f g : ℕ → ℕ}
theorem Ls_zero : Ls P 0 f = 0 := sum_range_zero _
theorem Ls_succ : Ls P (m + 1) f = Ls P m f + f m * 2 ^ (P * m) := sum_range_succ _ _
theorem Ls_congr (h : ∀ u < m, f u = g u) : Ls P m f = Ls P m g := sum_congr rfl fun u hu => by rw [h u (mem_range.mp hu)]
theorem Ls_add : Nat.add (Ls P m f) (Ls P m g) = Ls P m fun u => f u + g u := by
  show Ls P m f + Ls P m g = _
  unfold Ls; rw [← sum_add_distrib]; exact sum_congr rfl fun u _ => by ring
theorem Ls_mul (c : ℕ) : Nat.mul (Ls P m f) c = Ls P m fun u => f u * c := by
  show Ls P m f * c = _
  unfold Ls; rw [sum_mul]; exact sum_congr rfl fun u _ => by ring
theorem Ls_shl (s : ℕ) : Nat.shiftLeft (Ls P m f) s = Ls P m fun u => f u * 2 ^ s := by rw [shl]; exact Ls_mul _
theorem Ls_sub (h : ∀ u < m, g u ≤ f u) : Nat.sub (Ls P m f) (Ls P m g) = Ls P m fun u => f u - g u := by
  have e : Ls P m (fun u => f u - g u) + Ls P m g = Ls P m f := by
    refine (Ls_add (f := fun u => f u - g u)).trans (Ls_congr fun u hu => Nat.sub_add_cancel (h u hu))
  show Ls P m f - Ls P m g = _
  omega
theorem Ls_lt : ∀ {m : ℕ}, (∀ u < m, f u < 2 ^ P) → Ls P m f < 2 ^ (P * m)
  | 0, _ => by rw [Ls_zero, Nat.mul_zero]; norm_num
  | m + 1, h => by
    have i := Ls_lt fun u hu => h u (Nat.lt_succ_of_lt hu)
    have h2 : f m + 1 ≤ 2 ^ P := h m (Nat.lt_succ_self m)
    rw [Ls_succ, Nat.mul_succ, pow_add]
    calc Ls P m f + f m * 2 ^ (P * m) < 2 ^ (P * m) + f m * 2 ^ (P * m) := Nat.add_lt_add_right i _
      _ = (f m + 1) * 2 ^ (P * m) := by ring
      _ ≤ 2 ^ P * 2 ^ (P * m) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (P * m) * 2 ^ P := Nat.mul_comm _ _
theorem Ls_bit (hP : 0 < P) : ∀ {m : ℕ}, (∀ u < m, f u < 2 ^ P) → ∀ j, (Ls P m f).testBit j = (decide (j / P < m) && (f (j / P)).testBit (j % P))
  | 0, _, j => by rw [Ls_zero, Nat.zero_testBit, decide_eq_false (Nat.not_lt_zero _), Bool.false_and]
  | m + 1, h, j => by
    have h' : ∀ u < m, f u < 2 ^ P := fun u hu => h u (Nat.lt_succ_of_lt hu)
    have dm := Nat.div_add_mod j P
    have ml := Nat.mod_lt j hP
    rw [Ls_succ, Nat.add_comm, Nat.mul_comm (f m), Nat.testBit_two_pow_mul_add _ (Ls_lt h')]
    split_ifs with c
    · have q : j / P < m := by
        by_contra q
        have := Nat.mul_le_mul_left P (Nat.le_of_not_lt q)
        omega
      rw [Ls_bit hP h', decide_eq_true q, decide_eq_true (Nat.lt_succ_of_lt q)]
    · rcases Nat.lt_or_ge (j / P) (m + 1) with q | q
      · have q : j / P = m := by
          refine Nat.le_antisymm (Nat.le_of_lt_succ q) (Nat.le_of_not_lt fun q => c ?_)
          have := Nat.mul_le_mul_left P (Nat.succ_le_of_lt q)
          rw [Nat.mul_succ] at this
          omega
        rw [q] at dm ⊢
        rw [decide_eq_true (Nat.lt_succ_self m), Bool.true_and]
        congr 1; omega
      · rw [decide_eq_false (Nat.not_lt.mpr q), Bool.false_and]
        have := Nat.mul_le_mul_left P q
        rw [Nat.mul_succ] at this
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (h m (Nat.lt_succ_self m)) (Nat.pow_le_pow_right two_pos (by omega)))
theorem Ls_land (hP : 0 < P) (hf : ∀ u < m, f u < 2 ^ P) (hg : ∀ u < m, g u < 2 ^ P) : Nat.land (Ls P m f) (Ls P m g) = Ls P m fun u => f u &&& g u := by
  apply Nat.eq_of_testBit_eq
  intro j
  show (Ls P m f &&& Ls P m g).testBit j = _
  rw [Nat.testBit_and, Ls_bit hP hf, Ls_bit hP hg, Ls_bit hP fun u hu => lt_of_le_of_lt Nat.and_le_left (hf u hu), Nat.testBit_and]
  cases decide (j / P < m) <;> simp
/-- lanes, `s` places to the right, cut off -/
theorem Ls_sl (hs : s < P) (hf : ∀ u < m, f u < 2 ^ P) (hg : ∀ u < m, g u < 2 ^ (P - s)) : Nat.land (Nat.shiftRight (Ls P m f) s) (Ls P m g) = Ls P m fun u => (f u >>> s) &&& g u := by
  have hP : 0 < P := by omega
  have hg' : ∀ u < m, g u < 2 ^ P := fun u hu => lt_of_lt_of_le (hg u hu) (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _))
  apply Nat.eq_of_testBit_eq
  intro j
  show ((Ls P m f >>> s) &&& Ls P m g).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Ls_bit hP hf, Ls_bit hP hg', Ls_bit hP fun u hu => lt_of_le_of_lt Nat.and_le_right (hg' u hu), Nat.testBit_and, Nat.testBit_shiftRight]
  rcases Nat.lt_or_ge (j % P + s) P with c | c
  · have e : s + j = P * (j / P) + (j % P + s) := by have := Nat.div_add_mod j P; omega
    have e1 : (s + j) / P = j / P := by rw [e, Nat.mul_add_div hP, Nat.div_eq_of_lt c, Nat.add_zero]
    have e2 : (s + j) % P = s + j % P := by rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt c, Nat.add_comm]
    rw [e1, e2]
    cases decide (j / P < m) <;> simp
  · rcases Nat.lt_or_ge (j / P) m with q | q
    · have z : (g (j / P)).testBit (j % P) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (hg _ q) (Nat.pow_le_pow_right two_pos (by omega)))
      rw [z]; simp
    · rw [decide_eq_false (Nat.not_lt.mpr q)]; simp
/-- the digit `v` -/
theorem Ls_dig (hf : ∀ u < m, f u < 2 ^ P) {v : ℕ} (hv : v < m) : Ls P m f / 2 ^ (P * v) % 2 ^ P = f v := by
  have h := digits (2 ^ P) (Nat.two_pow_pos P) m (fun u => if u < m then f u else 0) (fun k => by (try dsimp only); split_ifs with c; exacts [hf k c, Nat.two_pow_pos P]) v hv
  rw [if_pos hv] at h
  rw [← h, ← pow_mul]
  congr 2
  exact sum_congr rfl fun u hu => by rw [if_pos (mem_range.mp hu), ← pow_mul]
/-- from the distance `R + Q` to the distance `Q` -/
theorem Ls_cmp {Q R : ℕ} (h : Ls Q m f < 2 ^ R - 1) : Nat.mod (Ls (R + Q) m f) (Nat.sub (Nat.pow 2 R) 1) = Ls Q m f := by
  have k : ∀ n, Ls (R + Q) n f ≡ Ls Q n f [MOD 2 ^ R - 1] := by
    intro n
    induction n with
    | zero => rw [Ls_zero, Ls_zero]
    | succ n ih =>
      rw [Ls_succ, Ls_succ]
      refine ih.add (Nat.ModEq.mul_left _ ?_)
      have one : 2 ^ R ≡ 1 [MOD 2 ^ R - 1] := ((Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mpr (dvd_refl _)).symm
      have := (one.pow n).mul_right (2 ^ (Q * n))
      rwa [one_pow, one_mul, ← pow_mul, ← pow_add, ← Nat.add_mul] at this
  have e := k m
  unfold Nat.ModEq at e
  exact e.trans (Nat.mod_eq_of_lt h)
theorem rp_eq (hP : 0 < P) (m : ℕ) : rp P m = Ls P m fun _ => 1 := by
  have h := Nat.geomSum_eq (m := 2 ^ P) (by calc 2 = 2 ^ 1 := rfl
                                             _ ≤ 2 ^ P := Nat.pow_le_pow_right two_pos hP) m
  rw [← pow_mul] at h
  refine Eq.trans ?_ (h.symm.trans (sum_congr rfl fun u _ => by rw [one_mul, pow_mul]))
  rfl
theorem mL_eq {q : ℕ} (hP : 0 < P) (m : ℕ) : mL q P m = Ls P m fun _ => 2 ^ q - 1 := by
  unfold mL
  rw [rp_eq hP]
  show (2 ^ q - 1) * Ls P m _ = _
  rw [Nat.mul_comm]
  exact (Ls_mul _).trans (Ls_congr fun u _ => Nat.one_mul _)
/-- two lanes together -/
theorem Ls_two (Q m : ℕ) (f : ℕ → ℕ) : Ls (2 * Q) m (fun u => f (2 * u) + f (2 * u + 1) * 2 ^ Q) = Ls Q (2 * m) f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Ls_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Ls_succ, Ls_succ, Nat.add_assoc, Nat.add_mul]
    have e1 : 2 * Q * m = Q * (2 * m) := by ring
    have e2 : 2 ^ (Q * (2 * m + 1)) = 2 ^ Q * 2 ^ (Q * (2 * m)) := by rw [← pow_add]; congr 1; ring
    rw [e1, e2, Nat.mul_assoc]
/-- one step of `spr` -/
theorem hf_eq {q s m : ℕ} {lo hi : ℕ → ℕ} (hq : 2 * q ≤ P) (hP : 0 < P) (h1 : ∀ u < m, lo u < 2 ^ q) (h2 : ∀ u < m, hi u < 2 ^ q) :
    hf (mL q P m) s (Ls P m fun u => lo u + hi u * 2 ^ q) = Ls P m fun u => lo u + hi u * 2 ^ (q + s) := by
  have a : ∀ u < m, lo u + hi u * 2 ^ q < 2 ^ P := fun u hu => by
    have h2 : hi u + 1 ≤ 2 ^ q := h2 u hu
    calc lo u + hi u * 2 ^ q < 2 ^ q + hi u * 2 ^ q := Nat.add_lt_add_right (h1 u hu) _
      _ = (hi u + 1) * 2 ^ q := by ring
      _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (2 * q) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ P := Nat.pow_le_pow_right two_pos hq
  have b : ∀ u < m, 2 ^ q - 1 < 2 ^ P := fun u _ => lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos q) one_pos) (Nat.pow_le_pow_right two_pos (by omega))
  have e : Nat.land (Ls P m fun u => lo u + hi u * 2 ^ q) (mL q P m) = Ls P m lo := by
    rw [mL_eq hP, Ls_land hP a b]
    exact Ls_congr fun u hu => by rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (h1 u hu)]
  unfold hf
  rw [e, Ls_sub fun u _ => Nat.le_add_right _ _, Ls_shl, Ls_add]
  exact Ls_congr fun u _ => by rw [Nat.add_sub_cancel_left, Nat.mul_assoc, ← pow_add]
/-- `2^j` digits of `w` bits, from the digit `2^j u` on -/
def bl (w : ℕ) (f : ℕ → ℕ) (j u : ℕ) : ℕ := Ls w (2 ^ j) fun v => f (2 ^ j * u + v)
theorem bl_succ (w : ℕ) (f : ℕ → ℕ) (j u : ℕ) : bl w f (j + 1) u = bl w f j (2 * u) + bl w f j (2 * u + 1) * 2 ^ (w * 2 ^ j) := by
  unfold bl
  have sp (a b : ℕ) (g : ℕ → ℕ) : Ls w (a + b) g = Ls w a g + Ls w b (fun v => g (a + v)) * 2 ^ (w * a) := by
    unfold Ls
    rw [sum_range_add, sum_mul]
    congr 1
    exact sum_congr rfl fun v _ => by rw [Nat.mul_add, pow_add]; ring
  rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by ring, sp]
  congr 1
  · exact Ls_congr fun v _ => by congr 1; ring
  · congr 1; exact Ls_congr fun v _ => by congr 1; ring
theorem bl_lt {w : ℕ} {f : ℕ → ℕ} (hf : ∀ v, f v < 2 ^ w) (j u : ℕ) : bl w f j u < 2 ^ (w * 2 ^ j) := Ls_lt fun _ _ => hf _
theorem spr_step {w s : ℕ} (hw : w + s = 128) (h0 : 0 < w) {f : ℕ → ℕ} (hf' : ∀ v, f v < 2 ^ w) (j m : ℕ) :
    hf (mL (w * 2 ^ j) (2 * (128 * 2 ^ j)) m) (s * 2 ^ j) (Ls (2 * (128 * 2 ^ j)) m (bl w f (j + 1))) = Ls (128 * 2 ^ j) (2 * m) (bl w f j) := by
  have p := Nat.two_pow_pos j
  have q : w * 2 ^ j + s * 2 ^ j = 128 * 2 ^ j := by rw [← Nat.add_mul, hw]
  have a : Ls (2 * (128 * 2 ^ j)) m (bl w f (j + 1)) = Ls (2 * (128 * 2 ^ j)) m fun u => bl w f j (2 * u) + bl w f j (2 * u + 1) * 2 ^ (w * 2 ^ j) := Ls_congr fun u _ => bl_succ w f j u
  rw [a, hf_eq (by omega) (by omega) (fun u _ => bl_lt hf' j _) (fun u _ => bl_lt hf' j _), q]
  exact Ls_two (128 * 2 ^ j) m (bl w f j)
/-- **The digits are spread.** -/
theorem spr_eq {w s : ℕ} (hw : w + s = 128) (h0 : 0 < w) {f : ℕ → ℕ} (h : ∀ v, f v < 2 ^ w) : spr w s (Ls w 32 f) = Ls 128 32 f := by
  have e4 := spr_step hw h0 h 4 1
  have e3 := spr_step hw h0 h 3 2
  have e2 := spr_step hw h0 h 2 4
  have e1 := spr_step hw h0 h 1 8
  have e0 := spr_step hw h0 h 0 16
  have b5 : Ls (2 * (128 * 2 ^ 4)) 1 (bl w f (4 + 1)) = Ls w 32 f := by
    rw [Ls_succ, Ls_zero, Nat.zero_add, Nat.mul_zero, pow_zero, Nat.mul_one]
    exact Ls_congr fun v _ => by congr 1; ring
  have b0 : Ls (128 * 2 ^ 0) (2 * 16) (bl w f 0) = Ls 128 32 f := by
    refine Ls_congr fun u _ => ?_
    unfold bl
    rw [show 2 ^ 0 = 0 + 1 by norm_num, Ls_succ, Ls_zero]
    simp
  rw [b5] at e4
  rw [b0] at e0
  unfold spr
  rw [show Nat.mul 16 w = w * 2 ^ 4 from Nat.mul_comm 16 w, show Nat.mul 8 w = w * 2 ^ 3 from Nat.mul_comm 8 w, show Nat.mul 4 w = w * 2 ^ 2 from Nat.mul_comm 4 w, show Nat.mul 2 w = w * 2 ^ 1 from Nat.mul_comm 2 w,
    show Nat.mul 16 s = s * 2 ^ 4 from Nat.mul_comm 16 s, show Nat.mul 8 s = s * 2 ^ 3 from Nat.mul_comm 8 s, show Nat.mul 4 s = s * 2 ^ 2 from Nat.mul_comm 4 s, show Nat.mul 2 s = s * 2 ^ 1 from Nat.mul_comm 2 s]
  rw [show w * 2 ^ 0 = w by ring, show s * 2 ^ 0 = s by ring] at e0
  exact (congrArg (hf (mL w 256 16) s) ((congrArg (hf (mL (w * 2 ^ 1) 512 8) (s * 2 ^ 1)) ((congrArg (hf (mL (w * 2 ^ 2) 1024 4) (s * 2 ^ 2)) ((congrArg (hf (mL (w * 2 ^ 3) 2048 2) (s * 2 ^ 3)) e4).trans e3)).trans e2)).trans e1)).trans e0

/-! ### Positive parts -/
variable {n : ℕ} {t a b c : ℕ → ℕ}
theorem one_eq (n : ℕ) : one n = Ls 128 n fun _ => 1 := rp_eq (by norm_num) n
theorem top (x : ℕ) (h : x < 2 ^ 128) : x >>> 127 = if 2 ^ 127 ≤ x then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  split_ifs with q
  · refine Nat.div_eq_of_lt_le (by rw [Nat.one_mul]; exact q) ?_
    calc x < 2 ^ 128 := h
      _ = (1 + 1) * 2 ^ 127 := by norm_num
  · exact Nat.div_eq_of_lt (Nat.lt_of_not_le q)
/-- lanes with bit 127 -/
theorem tp_eq (h : ∀ v < n, t v < 2 ^ 128) : Nat.land (Nat.shiftRight (Ls 128 n t) 127) (one n) = Ls 128 n fun v => if 2 ^ 127 ≤ t v then 1 else 0 := by
  rw [one_eq, Ls_sl (by norm_num) h fun _ _ => by norm_num]
  exact Ls_congr fun v hv => by rw [Nat.and_one_is_mod, top _ (h v hv)]; split_ifs <;> rfl
theorem pos_eq (h : ∀ v < n, t v < 2 ^ 128) : pos (one n) (Ls 128 n t) = Ls 128 n fun v => t v - 2 ^ 127 := by
  unfold pos
  rw [tp_eq h, Ls_mul, Ls_land (by norm_num) h fun v _ => by (try dsimp only); split_ifs <;> norm_num]
  refine Ls_congr fun v hv => ?_
  have h := h v hv
  split_ifs with q
  · rw [Nat.one_mul, show 170141183460469231731687303715884105727 = 2 ^ 127 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_sub_mod q, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.zero_mul, Nat.and_zero]; omega
/-- `2^127` in every lane -/
def hh (n : ℕ) : ℕ := Nat.mul (one n) 170141183460469231731687303715884105728
theorem hh_eq (n : ℕ) : hh n = Ls 128 n fun _ => 2 ^ 127 := by
  unfold hh; rw [one_eq, Ls_mul]; exact Ls_congr fun _ _ => by norm_num
theorem dif_eq (ha : ∀ v < n, a v < 2 ^ 127) (hb : ∀ v < n, b v ≤ 2 ^ 127) : Nat.sub (Nat.add (Ls 128 n a) (hh n)) (Ls 128 n b) = Ls 128 n (fun v => a v + 2 ^ 127 - b v) ∧ ∀ v < n, a v + 2 ^ 127 - b v < 2 ^ 128 := by
  rw [hh_eq, Ls_add, Ls_sub fun v hv => by have := hb v hv; omega]
  exact ⟨rfl, fun v hv => by have := ha v hv; omega⟩
/-- the positive part of a difference -/
theorem psub (ha : ∀ v < n, a v < 2 ^ 127) (hb : ∀ v < n, b v ≤ 2 ^ 127) : pos (one n) (Nat.sub (Nat.add (Ls 128 n a) (hh n)) (Ls 128 n b)) = Ls 128 n fun v => a v - b v := by
  obtain ⟨e, h⟩ := dif_eq ha hb
  rw [e, pos_eq h]
  exact Ls_congr fun v hv => by have := hb v hv; omega
theorem ge_eq (ha : ∀ v < n, a v < 2 ^ 127) (hb : ∀ v < n, b v ≤ 2 ^ 127) : ge (one n) (hh n) (Ls 128 n a) (Ls 128 n b) = Ls 128 n fun v => if b v ≤ a v then 1 else 0 := by
  obtain ⟨e, h⟩ := dif_eq ha hb
  unfold ge
  rw [e, tp_eq h]
  exact Ls_congr fun v hv => by have := hb v hv; congr 1; rw [eq_iff_iff]; omega
theorem mxL_eq (ha : ∀ v < n, a v + c v ≤ 2 ^ 127) (hb : ∀ v < n, b v < 2 ^ 127) : mxL (one n) (hh n) (Ls 128 n a) (Ls 128 n b) (Ls 128 n c) = Ls 128 n fun v => max (a v) (b v - c v) := by
  unfold mxL
  rw [Ls_add, psub hb ha, Ls_add]
  exact Ls_congr fun v _ => by omega
theorem mnL_eq (ha : ∀ v < n, a v < 2 ^ 127) (hb : ∀ v < n, b v ≤ 2 ^ 127) : mnL (one n) (hh n) (Ls 128 n a) (Ls 128 n b) = Ls 128 n fun v => min (a v) (b v) := by
  unfold mnL
  rw [psub ha hb, Ls_sub fun v _ => Nat.sub_le _ _]
  exact Ls_congr fun v _ => by omega
/-- the smaller one, where `m` is 1 -/
theorem mna_eq {q : ℕ → ℕ} (ha : ∀ v < n, a v < 2 ^ 127) (hb : ∀ v < n, b v ≤ 2 ^ 127) (hq : ∀ v < n, q v ≤ 1) :
    mna (one n) (hh n) (Ls 128 n a) (Ls 128 n b) (Ls 128 n q) = Ls 128 n fun v => if q v = 1 then min (a v) (b v) else a v := by
  unfold mna
  have s : ∀ v < n, a v - b v < 2 ^ 127 := fun v hv => lt_of_le_of_lt (Nat.sub_le _ _) (ha v hv)
  rw [psub ha hb, Ls_mul, Ls_land (by norm_num) (fun v hv => (s v hv).trans (by norm_num)) (fun v hv => by have := hq v hv; (try dsimp only); omega), Ls_sub fun v _ => Nat.and_le_left.trans (Nat.sub_le _ _)]
  refine Ls_congr fun v hv => ?_
  have := hq v hv
  split_ifs with c
  · rw [c, Nat.one_mul, show 170141183460469231731687303715884105727 = 2 ^ 127 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (s v hv)]; omega
  · rw [show q v = 0 by omega, Nat.zero_mul, Nat.and_zero, Nat.sub_zero]
/-- the product with numbers below 16 -/
theorem pk_eq {k r : ℕ → ℕ} (hk : ∀ v < n, k v < 16) (hr : ∀ v < n, r v < 131072) : pk (one n) (Ls 128 n k) (Ls 128 n r) = Ls 128 n fun v => r v * k v := by
  have k1 (j : ℕ) (hj : j < 4) : kb (one n) (Ls 128 n k) j = Ls 128 n fun v => k v / 2 ^ j % 2 * 131071 := by
    unfold kb
    rw [one_eq, Ls_sl (by omega) (fun v hv => (hk v hv).trans (by norm_num)) fun _ _ => Nat.one_lt_two_pow (by omega), Ls_mul]
    exact Ls_congr fun v _ => by rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have k2 (j : ℕ) (hj : j < 4) : Nat.land (Ls 128 n r) (kb (one n) (Ls 128 n k) j) = Ls 128 n fun v => r v * (k v / 2 ^ j % 2) := by
    rw [k1 j hj, Ls_land (by norm_num) (fun v hv => (hr v hv).trans (by norm_num)) fun v _ => lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Nat.mod_lt _ two_pos))) (by norm_num)]
    refine Ls_congr fun v hv => ?_
    rcases Nat.mod_two_eq_zero_or_one (k v / 2 ^ j) with q | q
    · rw [q, Nat.zero_mul, Nat.and_zero, Nat.mul_zero]
    · rw [q, Nat.one_mul, Nat.mul_one, show 131071 = 2 ^ 17 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hr v hv)]
  unfold pk
  rw [k2 0 (by norm_num), k2 1 (by norm_num), k2 2 (by norm_num), k2 3 (by norm_num), Ls_shl, Ls_shl, Ls_shl, Ls_add, Ls_add, Ls_add]
  refine Ls_congr fun v hv => ?_
  have h := hk v hv
  generalize r v = r
  generalize k v = k at *
  interval_cases k <;> norm_num <;> ring
end Lines.Forbid.V18
end
#print axioms Lines.Forbid.V18.spr_eq
#print axioms Lines.Forbid.V18.pk_eq
