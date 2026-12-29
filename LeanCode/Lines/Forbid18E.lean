import Lines.Forbid18L
import Lines.ForbidG7

/-! # Numbers with lanes: the number of edges at every vertex -/

noncomputable section
open Finset
namespace Lines.Forbid.V18
open Lines.Forbid.G
local notation "dg" => dig 40 1099511627775
variable {P m n : ℕ} {f g : ℕ → ℕ}

/-! ### More about lanes -/
theorem Ls_ext {m' : ℕ} (h : m ≤ m') (z : ∀ u, m ≤ u → f u = 0) : Ls P m f = Ls P m' f := by
  unfold Ls
  exact sum_subset (range_mono h) fun u _ hu => by rw [z u (by rw [mem_range] at hu; omega), Nat.zero_mul]
theorem Ls_cut {m' : ℕ} (h : m ≤ m') : Ls P m f = Ls P m' fun u => if u < m then f u else 0 :=
  (Ls_congr fun _ hu => (if_pos hu).symm).trans (Ls_ext (f := fun u => if u < m then f u else 0) h fun _ hu => if_neg (by omega))
theorem Ls_cmp' {Q R : ℕ} (h : Q * m < R) (hf : ∀ u < m, f u < 2 ^ Q) : Nat.mod (Ls (R + Q) m f) (Nat.sub (Nat.pow 2 R) 1) = Ls Q m f :=
  Ls_cmp (lt_of_lt_of_le (Ls_lt hf) (Nat.le_sub_one_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num)).mpr h)))
theorem Ls_inj (hf : ∀ u < m, f u < 2 ^ P) (hg : ∀ u < m, g u < 2 ^ P) (h : Ls P m f = Ls P m g) {u : ℕ} (hu : u < m) : f u = g u := by
  rw [← Ls_dig hf hu, h, Ls_dig hg hu]
/-- the digits of `q` bits at the distance `P` -/
theorem land_mask {q : ℕ} (hP : 0 < P) (hq : q ≤ P) (X : ℕ) : Nat.land X (mL q P m) = Ls P m fun v => X / 2 ^ (P * v) % 2 ^ q := by
  rw [mL_eq hP]
  apply Nat.eq_of_testBit_eq
  intro j
  have a : ∀ u < m, 2 ^ q - 1 < 2 ^ P := fun u _ => lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos q) one_pos) (Nat.pow_le_pow_right two_pos hq)
  have b : ∀ u < m, X / 2 ^ (P * u) % 2 ^ q < 2 ^ P := fun u _ => lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos q)) (Nat.pow_le_pow_right two_pos hq)
  show (X &&& Ls P m fun _ => 2 ^ q - 1).testBit j = _
  rw [Nat.testBit_and, Ls_bit hP a, Ls_bit hP b, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one, Nat.mod_add_div j P]
  cases X.testBit j <;> cases decide (j / P < m) <;> cases decide (j % P < q) <;> rfl
theorem mk_eq {w : ℕ} (X : ℕ) : mk w n X = Ls w n fun v => X / 2 ^ (w * v) % 2 ^ w := by
  have e : mk w n X = X % 2 ^ (w * n) := Nat.and_two_pow_sub_one_eq_mod X _
  rw [e, pow_mul, dsum]
  exact sum_congr rfl fun k _ => by rw [← pow_mul]
/-- the first `n` digits of `w` bits, spread -/
theorem sp_eq {w s : ℕ} (hw : w + s = 128) (h0 : 0 < w) (hn : n ≤ 32) (X : ℕ) : spr w s (mk w n X) = Ls 128 n fun v => X / 2 ^ (w * v) % 2 ^ w := by
  have h := spr_eq hw h0 (f := fun v => if v < n then X / 2 ^ (w * v) % 2 ^ w else 0) fun v => by
    (try dsimp only); split_ifs
    exacts [Nat.mod_lt _ (Nat.two_pow_pos w), Nat.two_pow_pos w]
  rw [mk_eq, Ls_cut hn, h]
  exact (Ls_cut hn).symm

/-! ### The product with 64 digits 1: sums of neighbours -/
theorem Ls_move (y : ℕ) : Ls P m f * 2 ^ (P * y) = Ls P (y + m) fun j => if j < y then 0 else f (j - y) := by
  have z : ∑ x ∈ range y, (if x < y then 0 else f (x - y)) * 2 ^ (P * x) = 0 := sum_eq_zero fun x hx => by rw [if_pos (mem_range.mp hx), Nat.zero_mul]
  unfold Ls
  rw [sum_range_add, z, Nat.zero_add, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  beta_reduce
  rw [if_neg (by omega), Nat.add_sub_cancel_left, Nat.mul_add, pow_add]
  ring
/-- the digit `j` of the product with `c` digits 1 -/
def cvl (f : ℕ → ℕ) (M c j : ℕ) : ℕ := ∑ y ∈ range c, if j < y then 0 else if j - y < M then f (j - y) else 0
theorem Ls_conv (M L : ℕ) : ∀ c, M + c ≤ L → Ls P M f * Ls P c (fun _ => 1) = Ls P L (cvl f M c)
  | 0, _ => by
    rw [Ls_zero, Nat.mul_zero]; symm
    exact sum_eq_zero fun u _ => by unfold cvl; rw [sum_range_zero, Nat.zero_mul]
  | c + 1, h => by
    have s : Ls P M f * 2 ^ (P * c) = Ls P L fun j => if j < c then 0 else if j - c < M then f (j - c) else 0 := by
      rw [show Ls P M f = Ls P M (fun u => if u < M then f u else 0) from Ls_congr fun u hu => (if_pos hu).symm, Ls_move]
      exact Ls_ext (by omega) fun u hu => by rw [if_neg (by omega), if_neg (by omega)]
    rw [Ls_succ, Nat.one_mul, Nat.mul_add, Ls_conv M L c (by omega), s]
    exact Ls_add.trans (Ls_congr fun u _ => by unfold cvl; rw [sum_range_succ])
theorem dg_e (X k : ℕ) : dg X k = X / 2 ^ (40 * k) % 2 ^ 40 := dig_eq 40 X k
theorem edE_Ls (Z : ℕ) : edE Z = Ls 40 4096 (eE Z) := by
  have h := dsum (2 ^ 40) (edE Z) 4096
  rw [← pow_mul, Nat.mod_eq_of_lt (edE_lt Z)] at h
  exact h.trans (sum_congr rfl fun k _ => by rw [← edE_dg, dg_e, pow_mul])
theorem cvl_le (Z j : ℕ) : cvl (eE Z) 4096 64 j ≤ 64 := by
  have h : cvl (eE Z) 4096 64 j ≤ ∑ _y ∈ range 64, 1 := by
    unfold cvl
    refine sum_le_sum fun y _ => ?_
    split_ifs
    exacts [Nat.zero_le _, eE_le _ _, Nat.zero_le _]
  rwa [sum_const, card_range, smul_eq_mul, Nat.mul_one] at h
set_option maxRecDepth 20000 in
/-- the sums over the rows -/
theorem eR_eq (Z : ℕ) : eR (edE Z) = Ls 128 32 fun v => cvl (eE Z) 4096 64 (63 + 128 * v) := by
  have lt (u : ℕ) : cvl (eE Z) 4096 64 u < 2 ^ 40 := lt_of_le_of_lt (cvl_le Z u) (by norm_num)
  have a : Nat.mul (edE Z) (rp 40 64) = Ls 40 4160 (cvl (eE Z) 4096 64) := by
    rw [edE_Ls, rp_eq (P := 40) (by norm_num) 64]; exact Ls_conv 4096 4160 64 (by norm_num)
  have b : Nat.land (Nat.shiftRight (Nat.mul (edE Z) (rp 40 64)) 2520) (mL 40 5120 32) = Ls (4992 + 128) 32 fun v => cvl (eE Z) 4096 64 (63 + 128 * v) := by
    rw [a, land_mask (P := 5120) (m := 32) (q := 40) (by norm_num) (by norm_num)]
    show Ls 5120 32 _ = Ls 5120 32 _
    refine Ls_congr fun v hv => ?_
    rw [shr, Nat.div_div_eq_div_mul, ← pow_add, show 2520 + 5120 * v = 40 * (63 + 128 * v) by ring]
    exact Ls_dig (fun u _ => lt u) (by omega)
  have r (R : ℕ) (hR : 128 * 32 < R) : Nat.mod (Ls (R + 128) 32 fun v => cvl (eE Z) 4096 64 (63 + 128 * v)) (Nat.sub (Nat.pow 2 R) 1) = Ls 128 32 fun v => cvl (eE Z) 4096 64 (63 + 128 * v) :=
    Ls_cmp' hR fun u _ => (lt _).trans (by norm_num)
  have r := r 4992 (by norm_num)
  rw [← b] at r
  exact r
theorem dg_lt (X k : ℕ) : dg X k < 2 ^ 40 := by rw [dg_e]; exact Nat.mod_lt _ (Nat.two_pow_pos 40)
/-- the sums over two columns -/
theorem eC_eq (Z : ℕ) : eC (edC Z) = Ls 128 32 fun v => dg (edC Z) (2 * v) + dg (edC Z) (2 * v + 1) := by
  have a : Nat.add (Nat.land (edC Z) (mL 40 80 32)) (Nat.land (Nat.shiftRight (edC Z) 40) (mL 40 80 32)) = Ls 80 32 fun v => dg (edC Z) (2 * v) + dg (edC Z) (2 * v + 1) := by
    rw [land_mask (P := 80) (m := 32) (q := 40) (by norm_num) (by norm_num), land_mask (P := 80) (m := 32) (q := 40) (by norm_num) (by norm_num), Ls_add]
    refine Ls_congr fun v _ => ?_
    rw [dg_e, dg_e, shr, Nat.div_div_eq_div_mul, ← pow_add, show 80 * v = 40 * (2 * v) by ring, show 40 + 40 * (2 * v) = 40 * (2 * v + 1) by ring]
  unfold eC
  rw [a]
  exact spr_eq (by norm_num) (by norm_num) fun v => lt_of_lt_of_le (Nat.add_lt_add (dg_lt _ _) (dg_lt _ _)) (by norm_num)
/-- the number of edges at `v`, as the lanes have it -/
def bN (Z v : ℕ) : ℕ := cvl (eE Z) 4096 64 (63 + 128 * v) + (dg (edC Z) (2 * v) + dg (edC Z) (2 * v + 1))
theorem eN_eq (Z : ℕ) : eN Z = Ls 128 32 (bN Z) := by
  unfold eN; rw [eR_eq, eC_eq]; exact Ls_add
theorem bN_lt (Z v : ℕ) : bN Z v < 2 ^ 42 := by
  have a := cvl_le Z (63 + 128 * v)
  have b := dg_lt (edC Z) (2 * v)
  have c := dg_lt (edC Z) (2 * v + 1)
  unfold bN
  norm_num at b c ⊢
  omega
theorem row_le (Z : ℕ) {v : ℕ} (hv : v < 32) : cvl (eE Z) 4096 64 (63 + 128 * v) ≤ ∑ k ∈ range 4096 with k / 128 = v, eE Z k := by
  have e : cvl (eE Z) 4096 64 (63 + 128 * v) = ∑ k ∈ (range 64).image (fun y => 63 + 128 * v - y), eE Z k := by
    rw [sum_image fun x hx y hy h => by
      have hx := mem_range.mp hx
      have hy := mem_range.mp hy
      (try dsimp only at h)
      omega]
    exact sum_congr rfl fun y hy => by
      have hy := mem_range.mp hy
      rw [if_neg (by omega), if_pos (by omega)]
  rw [e]
  refine sum_le_sum_of_subset fun k hk => ?_
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
  rw [mem_range] at hj
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
theorem col_le (Z : ℕ) {v : ℕ} (hv : v < 32) : dg (edC Z) (2 * v) + dg (edC Z) (2 * v + 1) ≤ ∑ k ∈ range 4096 with k % 64 / 2 = v, eE Z k := by
  have e0 : dg (edC Z) (2 * v) + dg (edC Z) (2 * v + 1) = ∑ k ∈ range 2, dg (edC Z) (k + 2 * v) := by
    rw [sum_range_succ, sum_range_one, Nat.zero_add, Nat.add_comm 1]
  have e : ∑ k ∈ range 2, dg (edC Z) (k + 2 * v) = ∑ k ∈ (range 2 ×ˢ range 32).image (fun p : ℕ × ℕ => 128 * p.2 + (p.1 + 2 * v)), eE Z k := by
    rw [sum_image, sum_product' (range 2) (range 32) fun b i => eE Z (128 * i + (b + 2 * v))]
    · exact sum_congr rfl fun k hk => by rw [edC_dg, if_pos (by rw [mem_range] at hk; omega)]
    · intro x hx y hy h
      have hx := (mem_product.mp hx).1; have hy := (mem_product.mp hy).1
      rw [mem_range] at hx hy
      (try dsimp only at h)
      exact Prod.ext (by omega) (by omega)
  rw [e0, e]
  refine sum_le_sum_of_subset fun k hk => ?_
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
  obtain ⟨h1, h2⟩ := mem_product.mp hj
  rw [mem_range] at h1 h2
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
theorem bN_le (Z : ℕ) {v : ℕ} (hv : v < 32) : bN Z v ≤ (∑ k ∈ range 4096 with k / 128 = v, eE Z k) + ∑ k ∈ range 4096 with k % 64 / 2 = v, eE Z k := Nat.add_le_add (row_le Z hv) (col_le Z hv)
end Lines.Forbid.V18

namespace Lines.Forbid.G
variable {Z z h n q : ℕ} {Cs : List ℕ} {LL : List (ℕ × ℕ)}
theorem Lan.nbV (H : Lan Z z h Cs LL) {R : Row} (hR : R.tab = (tbl Z).map (edG Z n q)) {v : ℕ} (hv : v < 32) : V18.bN Z v ≤ Forbid.nb R v := by
  refine (V18.bN_le Z hv).trans ?_
  unfold Forbid.nb tbl at *
  rw [hR, List.countP_map, List.countP_filter, countP_range, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  have hk := mem_range.mp hk
  have e1 := eE_le Z k
  rcases Nat.eq_zero_or_pos (eE Z k) with e0 | e0
  · rw [e0]; simp
  have e1 : eE Z k = 1 := by omega
  have m : k ∈ tbl Z := by unfold tbl; rw [List.mem_filter]; exact ⟨List.mem_range.mpr hk, Nat.beq_eq.mpr e1⟩
  have hf := H.half m
  have s : (((fun e : Ed => Nat.beq (Nat.div e.k 128) v || Nat.beq (Nat.div (Nat.mod e.k 64) 2) v) ∘ edG Z n q) k && Nat.beq (eE Z k) 1) = (decide (k / 128 = v) || decide (k % 64 / 2 = v)) := by
    rw [e1, show Nat.beq 1 1 = true from rfl, Bool.and_true]
    show (Nat.beq (k / 128) v || Nat.beq (k % 64 / 2) v) = _
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, decide_eq_true_eq, decide_eq_true_eq]
  rw [s, e1]
  by_cases a : k / 128 = v <;> by_cases b : k % 64 / 2 = v
  · exact absurd (a.trans b.symm) hf
  · rw [if_pos a, if_neg b, decide_eq_true a]; rfl
  · rw [if_neg a, if_pos b, decide_eq_true b, Bool.or_true]; rfl
  · rw [if_neg a, if_neg b]; exact Nat.zero_le _
end Lines.Forbid.G
end
#print axioms Lines.Forbid.G.Lan.nbV
