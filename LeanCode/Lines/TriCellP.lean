import Lines.TriCellK
import Lines.TriStep

/-! # A step with cells: the packed numbers  -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Real Set
open Tammes.Loc.K.Ps (fc nd ones col mm mn2 HB B pk wo pk_add pk_mul pk_one pk_sub pk_cons pk_nil pk_congr nadd nmul nsub ones_eq col_eq HB_eq B_eq B_two HB_pos land_two)
namespace Cell

theorem B_lit : (1461501637330902918203684832716283019655932542976 : ℕ) = B := rfl
theorem HB_lit : (730750818665451459101842416358141509827966271488 : ℕ) = HB := rfl

/-! ## lanes numbered by the place in the list -/
theorem pk_place (f : ℕ → ℕ) : ∀ (rows : List ℕ) (a : ℕ), pk rows f = pk (List.range' a rows.length) fun r => f (rows.getD (r - a) 0)
  | [], _ => rfl
  | W :: l, a => by
    rw [List.length_cons, List.range'_succ, pk_cons, pk_cons, Nat.sub_self, List.getD_cons_zero, pk_place f l (a + 1)]
    congr 2
    refine pk_congr fun r hr => ?_
    have : a + 1 ≤ r := (List.mem_range'_1.mp hr).1
    obtain ⟨q, rfl⟩ : ∃ q, r = a + 1 + q := ⟨r - (a + 1), by omega⟩
    rw [show a + 1 + q - (a + 1) = q by omega, show a + 1 + q - a = q + 1 by omega, List.getD_cons_succ]
theorem pk_range (f : ℕ → ℕ) (rows : List ℕ) : pk rows f = pk (List.range rows.length) fun r => f (rows.getD r 0) := by
  rw [pk_place f rows 0, List.range_eq_range']; rfl

theorem cnt_eq (rows : List ℕ) : cnt rows = ones (List.range rows.length) := by
  rw [ones_eq, ← pk_range (fun _ => 1)]
  induction rows with
  | nil => rfl
  | cons W l ih => rw [pk_cons, ← ih]; rfl

theorem pk_one_place {R r : ℕ} (a c : ℕ) (h : r < R) : pk (List.range' a R) (fun i => if i = a + r then c else 0) = c * B ^ r := by
  induction R generalizing a r with
  | zero => omega
  | succ R ih =>
    rw [List.range'_succ, pk_cons]
    cases r with
    | zero =>
      have : pk (List.range' (a + 1) R) (fun i => if i = a + 0 then c else 0) = 0 := by
        rw [pk_congr (g := fun _ => 0 * 0) fun i hi => by have := (List.mem_range'_1.mp hi).1; rw [if_neg (by omega)], ← pk_mul 0 _ fun _ => 0, zero_mul]
      rw [this]; simp
    | succ r =>
      rw [if_neg (by omega), show (fun i => if i = a + (r + 1) then c else 0) = fun i => if i = a + 1 + r then c else 0 by funext i; congr 1; rw [show a + (r + 1) = a + 1 + r by omega], ih (a + 1) (by omega), pow_succ]
      ring
/-- a number in the lane `r` alone -/
theorem lane_one {R r : ℕ} (c : ℕ) (h : r < R) : Nat.shiftLeft c (Nat.mul 160 r) = pk (List.range R) fun i => if i = r then c else 0 := by
  have := pk_one_place (R := R) (r := r) 0 c h
  simp only [Nat.zero_add] at this
  rw [List.range_eq_range', this]
  show c <<< (160 * r) = _
  rw [Nat.shiftLeft_eq, pow_mul, B_eq]

/-! ## the columns -/
theorem land14 (x : ℕ) : Nat.land x 16383 = x % 16384 := by
  show x &&& 16383 = _
  exact Nat.and_two_pow_sub_one_eq_mod x 14
theorem pk_shift {f : ℕ → ℕ} {a : ℕ} (ha : a ≤ 146) (l : List ℕ) (hf : ∀ W ∈ l, f W < B) : Nat.land ((pk l f) >>> a) (pk l fun _ => 16383) = pk l fun W => (f W >>> a) % 16384 := by
  induction l with
  | nil => simp [pk_nil]
  | cons W l ih =>
    have ih := ih fun W h => hf W (List.mem_cons_of_mem _ h)
    have h0 := hf W List.mem_cons_self
    simp only [pk_cons]
    set P := pk l f with hP
    have eB : B = 2 ^ a * 2 ^ (160 - a) := by rw [B_eq, ← pow_add]; congr 1; omega
    have p0 : 0 < 2 ^ a := by positivity
    have e : (f W + B * P) >>> a = (f W >>> a + 2 ^ (160 - a) * (P % 2 ^ a)) + B * (P >>> a) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, eB, mul_assoc, Nat.add_mul_div_left _ _ p0]
      conv_lhs => rw [← Nat.mod_add_div P (2 ^ a)]
      ring
    have u1 : f W >>> a < 2 ^ (160 - a) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul p0, mul_comm, ← eB]; exact h0
    have u2 : P % 2 ^ a + 1 ≤ 2 ^ a := Nat.mod_lt _ p0
    have u3 : f W >>> a + 2 ^ (160 - a) * (P % 2 ^ a) < B := by
      have := Nat.mul_le_mul_left (2 ^ (160 - a)) u2
      rw [mul_add, mul_one] at this
      rw [eB, mul_comm (2 ^ a)]; omega
    rw [e, land_two _ _ _ _ u3 (by rw [B_eq]; norm_num), ih]
    congr 1
    rw [land14, show (16384 : ℕ) = 2 ^ 14 by norm_num,
      show 2 ^ (160 - a) = 2 ^ 14 * 2 ^ (146 - a) by rw [← pow_add]; congr 1; omega, mul_assoc, Nat.add_mul_mod_self_left]

theorem grp_eq (rows : List ℕ) (a : ℕ) : grp rows a = pk rows fun W => (W >>> a) % 2 ^ 154 := by
  induction rows with
  | nil => rfl
  | cons W l ih => rw [pk_cons, ← ih]; rfl

theorem sub_gen (x n i : ℕ) (hi : i + 14 ≤ n) : ((x % 2 ^ n) >>> i) % 2 ^ 14 = (x >>> i) % 2 ^ 14 := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  simp only [-Nat.reducePow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : j < 14
  · have : i + j < n := by omega
    simp [h, this]
  · simp [h]
theorem sub_field (W a i : ℕ) (hi : i ≤ 140) : (((W >>> a) % 2 ^ 154) >>> i) % 16384 = (W >>> (a + i)) % 2 ^ 14 := by
  rw [show (16384 : ℕ) = 2 ^ 14 by norm_num, sub_gen _ _ _ (by omega), Nat.shiftRight_add]

theorem clm_eq (rows : List ℕ) (v : ℕ) : clm rows (Nat.mul 16383 (cnt rows)) v = pk (List.range rows.length) fun r => wo 14 v (rows.getD r 0) := by
  unfold clm
  have e1 : Nat.mul 16383 (ones (List.range rows.length)) = pk (List.range rows.length) fun _ => 16383 := by rw [nmul, pk_one]
  rw [fcE, grp_eq, cnt_eq, e1, pk_range]
  have hi : v % 11 ≤ 10 := by omega
  show Nat.land ((pk (List.range rows.length) fun r => (rows.getD r 0 >>> (154 * (v / 11))) % 2 ^ 154) >>> (14 * (v % 11))) _ = _
  rw [pk_shift (by omega) _ fun W _ => (Nat.mod_lt _ (by positivity)).trans (by rw [B_eq]; norm_num)]
  refine pk_congr fun r _ => ?_
  rw [sub_field _ _ _ (by omega)]
  unfold wo
  congr 2
  omega

theorem absC_eq {l : List ℕ} {f : ℕ → ℕ} (hf : ∀ r ∈ l, f r < 16384) : absC (HB * ones l) (8192 * ones l) (pk l f) = pk l fun r => abs1 (f r) := by
  have := mnx_eq (l := l) (f := f) (g := fun _ => 8192) (fun r hr => small_HB ((hf r hr).le.trans (by norm_num))) fun _ _ => small_HB (by norm_num)
  unfold absC
  have e1 : 8192 * ones l = pk l fun _ => 8192 := by rw [pk_one]
  rw [e1, this.1, this.2, nsub, pk_sub fun _ _ => min_le_max]; rfl

/-! ## the ends -/
theorem zLo_at : ∀ (st : List Iv) (e : ℕ), (∀ d ∈ st, d.lo < 4294967296) → at32 (zLo st) e = loN st e
  | [], e, _ => by show (0 >>> (32 * e)) % _ = _; rw [Nat.zero_shiftRight]; rfl
  | d :: st, 0, h => by
    show ((d.lo + 4294967296 * zLo st) >>> (32 * 0)) % 4294967296 = d.lo
    have := h d List.mem_cons_self
    rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
  | d :: st, e + 1, h => by
    have ih := zLo_at st e fun d hd => h d (List.mem_cons_of_mem _ hd)
    have := h d List.mem_cons_self
    show ((d.lo + 4294967296 * zLo st) >>> (32 * (e + 1))) % 4294967296 = loN st e
    rw [← ih, show 32 * (e + 1) = 32 + 32 * e by ring, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 32, show (2:ℕ) ^ 32 = 4294967296 by norm_num, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt this, zero_add]; rfl
theorem zHi_at : ∀ (st : List Iv) (e : ℕ), (∀ d ∈ st, d.hi < 4294967296) → at32 (zHi st) e = hiN st e
  | [], e, _ => by show (0 >>> (32 * e)) % _ = _; rw [Nat.zero_shiftRight]; rfl
  | d :: st, 0, h => by
    show ((d.hi + 4294967296 * zHi st) >>> (32 * 0)) % 4294967296 = d.hi
    have := h d List.mem_cons_self
    rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
  | d :: st, e + 1, h => by
    have ih := zHi_at st e fun d hd => h d (List.mem_cons_of_mem _ hd)
    have := h d List.mem_cons_self
    show ((d.hi + 4294967296 * zHi st) >>> (32 * (e + 1))) % 4294967296 = hiN st e
    rw [← ih, show 32 * (e + 1) = 32 + 32 * e by ring, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 32, show (2:ℕ) ^ 32 = 4294967296 by norm_num, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt this, zero_add]; rfl

theorem okA_sound {s2 : ℕ} {r : Bool} : ∀ {st : List Iv}, okA s2 st r = true → (∀ d ∈ st, IvOk d.lo d.hi ∧ s2 * (d.hi - d.lo) ≤ 17179869184) ∧ r = true
  | [], h => ⟨by simp, h⟩
  | d :: st, h => by
    change nd _ (nd _ (nd _ (nd _ (okA s2 st r)))) = true at h
    simp only [ndE, Nat.ble_eq] at h
    obtain ⟨a, b, c, e, h⟩ := h
    obtain ⟨h1, h2⟩ := okA_sound h
    refine ⟨fun d' hd => ?_, h2⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨⟨a, b, c⟩, e⟩
    · exact h1 d' hd

theorem dir_eq (tab : List Rf) (i : ℕ) (k : Rf → Bool) : dir tab i k = k (nthR tab i) := by
  unfold dir; rw [fcE]
theorem tabOk_sound {j0 : ℕ} {tab : List Rf} (h : tabOk j0 rfOk tab = true) (i : ℕ) : RfOk (nthR tab (Nat.mod i 16)) (j0 + Nat.mod i 16) :=
  rfOk_sound (List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.mod_lt _ (by norm_num))))

theorem sumA_eq {l : List ℕ} {C : ℕ → ℕ} {f : ℕ → ℕ → ℕ} (h : ∀ v, C v = pk l (f v)) : ∀ n, sumA C n = pk l fun r => ((List.range n).map fun v => f v r).sum
  | 0 => by show 0 = _; simpa using (pk_mul 0 l fun _ => 0)
  | n + 1 => by
    show Nat.add (sumA C n) (C n) = _
    rw [sumA_eq h n, h, nadd, pk_add]
    refine pk_congr fun r _ => ?_
    rw [List.range_succ, List.map_append, List.sum_append]; simp

theorem lan_eq {R r : ℕ} {f : ℕ → ℕ} (hf : ∀ i < R, f i < B) (h : r < R) : lan r (pk (List.range R) f) = f r := by
  have := gt_lane (l := List.range R) (f := f) (fun W hW => hf W (List.mem_range.mp hW)) (r := r) (by simpa using h)
  rw [List.getElem_range] at this
  exact this

theorem mn_lane {l : List ℕ} {f g : ℕ → ℕ} (hf : ∀ r ∈ l, f r ≤ 2 ^ 140) (hg : ∀ r ∈ l, g r ≤ 2 ^ 140) : mnN (HB * ones l) (pk l f) (pk l g) = pk l fun r => min (f r) (g r) :=
  (mnx_eq (fun r hr => (hf r hr).trans_lt (by rw [HB_eq]; norm_num)) fun r hr => (hg r hr).trans_lt (by rw [HB_eq]; norm_num)).1

end Cell
end Lines.TriS
