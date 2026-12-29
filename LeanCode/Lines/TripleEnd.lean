import Lines.Triple

/-! # The three-point bound: the digits of the value are the coefficients, and the end

`cfp a b e p`: the coefficient of `u ^ a v ^ b t ^ e`. If all coefficients are small, they are the digits of the value (`cof_eq`). The sum over the triples of a monomial does not depend on the order of
the exponents, so only the sums of the coefficients over the permutations count (`end_sum`). `no_lines`: the theorem. -/

noncomputable section
open Finset
namespace Lines.TriK
open Tammes
open Tammes.FaceK (force forceI and2)
open scoped RealInnerProductSpace

/-! ### Coefficients -/
def cfp (a b e : ℕ) : Poly → ℤ
  | [] => 0
  | t :: p => (if t.a = a ∧ t.b = b ∧ t.e = e then t.c else 0) + cfp a b e p
theorem cfp_le (a b e : ℕ) : ∀ p, |cfp a b e p| ≤ nrmP p
  | [] => by simp [cfp, nrmP]
  | t :: p => by
    have h := cfp_le a b e p
    have : ((nrmP (t :: p) : ℕ) : ℤ) = |t.c| + nrmP p := by show ((t.c.natAbs + nrmP p : ℕ) : ℤ) = _; push_cast; rfl
    rw [this, cfp]
    refine (abs_add_le _ _).trans (add_le_add ?_ h)
    split_ifs
    · exact le_rfl
    · simp

variable {w M : ℕ}
theorem idx_iff {a b e k : ℕ} (ha : a < M) (hb : b < M) : (a = k % M ∧ b = k / M % M ∧ e = k / M / M) ↔ k = a + M * (b + M * e) := by
  have pos : 0 < M := by omega
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; rw [Nat.mod_add_div, Nat.mod_add_div]
  · rintro rfl
    have q1 : (a + M * (b + M * e)) / M = b + M * e := by rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt ha, Nat.zero_add]
    have q2 : (b + M * e) / M = e := by rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hb, Nat.zero_add]
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · rw [q1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    · rw [q1, q2]
theorem idx_lt {a b e : ℕ} (ha : a < M) (hb : b < M) (he : e < M) : a + M * (b + M * e) < M * (M * M) := by
  have h1 : b + M * e + 1 ≤ M * M := by nlinarith
  nlinarith

/-- the value as a sum over the digits -/
theorem ev_digits : ∀ {p : Poly}, (∀ t ∈ p, t.a < M ∧ t.b < M ∧ t.e < M) →
    ev (2 ^ w : ℤ) (2 ^ (w * M)) (2 ^ (w * (M * M))) p = ∑ k ∈ range (M * (M * M)), cfp (k % M) (k / M % M) (k / M / M) p * 2 ^ (w * k)
  | [], _ => by simp [ev, cfp]
  | t :: p, h => by
    obtain ⟨ha, hb, he⟩ := h t List.mem_cons_self
    rw [ev, ev_digits fun s hs => h s (List.mem_cons_of_mem _ hs)]
    simp only [cfp, add_mul, sum_add_distrib]
    congr 1
    rw [sum_eq_single (t.a + M * (t.b + M * t.e))]
    · rw [if_pos ((idx_iff ha hb).mpr rfl), ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 2; ring
    · intro k _ ne; rw [if_neg fun q => ne ((idx_iff ha hb).mp q), zero_mul]
    · intro no; exact absurd (mem_range.mpr (idx_lt ha hb he)) no

theorem digit (w : ℕ) : ∀ (n k : ℕ) (e : ℕ → ℕ), (∀ i, e i < 2 ^ w) → k < n → (∑ i ∈ range n, e i * 2 ^ (w * i)) / 2 ^ (w * k) % 2 ^ w = e k
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, k, e, he, h => by
    have s : ∑ i ∈ range (n + 1), e i * 2 ^ (w * i) = e 0 + 2 ^ w * ∑ i ∈ range n, e (i + 1) * 2 ^ (w * i) := by
      rw [sum_range_succ', mul_sum, Nat.add_comm]; simp only [Nat.mul_zero, pow_zero, Nat.mul_one]
      congr 1; refine sum_congr rfl fun i _ => ?_; rw [Nat.mul_succ, pow_add]; ring
    rw [s]
    rcases k with _ | k
    · rw [Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (he 0)]
    · rw [Nat.mul_succ, Nat.add_comm (w * k), pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt (he 0), Nat.zero_add]
      exact digit w n k (fun i => e (i + 1)) (fun i => he _) (by omega)

/-- **The coefficients are the digits.** -/
theorem cof_eq {p : Poly} (w1 : 1 ≤ w) (hp : ∀ t ∈ p, t.a < M ∧ t.b < M ∧ t.e < M) (small : nrmP p < 2 ^ (w - 1)) {a b e : ℕ} (ha : a < M) (hb : b < M) (he : e < M) :
    cof w M (Int.toNat (ev (2 ^ w : ℤ) (2 ^ (w * M)) (2 ^ (w * (M * M))) p + (ones w (M * (M * M)) : ℕ))) a b e = cfp a b e p := by
  have two : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  let f : ℕ → ℤ := fun k => cfp (k % M) (k / M % M) (k / M / M) p
  have bd (k : ℕ) : |f k| < 2 ^ (w - 1) := (cfp_le _ _ _ p).trans_lt (by exact_mod_cast small)
  let E : ℕ → ℕ := fun k => (f k + 2 ^ (w - 1)).toNat
  have eE (k : ℕ) : ((E k : ℕ) : ℤ) = f k + 2 ^ (w - 1) := Int.toNat_of_nonneg (by have := (abs_lt.mp (bd k)).1; omega)
  have lt (k : ℕ) : E k < 2 ^ w := by
    have h1 := (abs_lt.mp (bd k)).2; have h2 := eE k
    have : ((E k : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by rw [two]; push_cast; omega
    exact_mod_cast this
  have on : ((ones w (M * (M * M)) : ℕ) : ℤ) = ∑ k ∈ range (M * (M * M)), 2 ^ (w - 1) * 2 ^ (w * k) := by
    have g : ∑ k ∈ range (M * (M * M)), (2 ^ w) ^ k = ((2 ^ w) ^ (M * (M * M)) - 1) / (2 ^ w - 1) := Nat.geomSum_eq (by rw [two]; have := Nat.two_pow_pos (w - 1); omega) _
    have : ones w (M * (M * M)) = 2 ^ (w - 1) * ∑ k ∈ range (M * (M * M)), (2 ^ w) ^ k := by rw [g, ← pow_mul]; rfl
    rw [this, ← mul_sum]; push_cast; simp only [pow_mul]
  have val : ev (2 ^ w : ℤ) (2 ^ (w * M)) (2 ^ (w * (M * M))) p + (ones w (M * (M * M)) : ℕ) = ((∑ k ∈ range (M * (M * M)), E k * 2 ^ (w * k) : ℕ) : ℤ) := by
    rw [ev_digits hp, on, ← sum_add_distrib]; push_cast
    exact sum_congr rfl fun k _ => by rw [eE, add_mul]
  rw [val, Int.toNat_natCast]
  unfold cof
  rw [Int.subNatNat_eq_coe]
  have ix := idx_lt ha hb he
  have d := digit w _ (a + M * (b + M * e)) E lt ix
  have : Nat.land (Nat.shiftRight (∑ k ∈ range (M * (M * M)), E k * 2 ^ (w * k)) (Nat.mul w (Nat.add a (Nat.mul M (Nat.add b (Nat.mul M e)))))) (Nat.sub (Nat.pow 2 w) 1) = E (a + M * (b + M * e)) := by
    rw [← d]
    show (_ >>> (w * (a + M * (b + M * e)))) &&& (2 ^ w - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  rw [this, eE]
  show f _ + 2 ^ (w - 1) - ((2 ^ (w - 1) : ℕ) : ℤ) = _
  push_cast
  obtain ⟨q1, q2, q3⟩ := (idx_iff (e := e) ha hb).mpr rfl
  show cfp _ _ _ p + _ - _ = _
  rw [← q1, ← q2, ← q3]; ring

/-! ### Sums over the exponents -/
def P3 {α : Type} [AddCommMonoid α] (M : ℕ) (φ : ℕ → ℕ → ℕ → α) : α := ∑ a ∈ range M, ∑ b ∈ range M, ∑ e ∈ range M, φ a b e
section
variable {α : Type} [AddCommMonoid α] (φ : ℕ → ℕ → ℕ → α)
theorem P3.bae : P3 M (fun a b e => φ b a e) = P3 M φ := sum_comm
theorem P3.aeb : P3 M (fun a b e => φ a e b) = P3 M φ := sum_congr rfl fun _ _ => sum_comm
theorem P3.bea : P3 M (fun a b e => φ b e a) = P3 M φ := (P3.bae fun a b e => φ a e b).trans (P3.aeb φ)
theorem P3.eab : P3 M (fun a b e => φ e a b) = P3 M φ := (P3.aeb fun a b e => φ b a e).trans (P3.bae φ)
theorem P3.eba : P3 M (fun a b e => φ e b a) = P3 M φ := (P3.bae fun a b e => φ e a b).trans (P3.eab φ)
theorem P3.add (ψ : ℕ → ℕ → ℕ → α) : P3 M (fun a b e => φ a b e + ψ a b e) = P3 M φ + P3 M ψ := by unfold P3; simp only [sum_add_distrib]
end

/-- the sum over all permutations -/
def sx {α : Type} [Add α] (φ : ℕ → ℕ → ℕ → α) (a b e : ℕ) : α := φ a b e + φ a e b + (φ b a e + φ b e a) + (φ e a b + φ e b a)

theorem P3.sx {α : Type} [AddCommMonoid α] (φ : ℕ → ℕ → ℕ → α) : P3 M (sx φ) = P3 M φ + P3 M φ + (P3 M φ + P3 M φ) + (P3 M φ + P3 M φ) := by
  unfold TriK.sx
  rw [P3.add, P3.add, P3.add, P3.add, P3.add, P3.aeb φ, P3.bae φ, P3.bea φ, P3.eab φ, P3.eba φ]

variable {n : ℕ} {u : Fin n → Fin n → ℝ}
theorem Tr.ev : ∀ {p : Poly}, (∀ t ∈ p, t.a < M ∧ t.b < M ∧ t.e < M) →
    Tr u (fun x y z => TriK.ev x y z p) = P3 M fun a b e => (cfp a b e p : ℝ) * Tr u fun x y z => x ^ a * (y ^ b * z ^ e)
  | [], _ => by simp [TriK.ev, cfp, P3, Tr.zero]
  | t :: p, h => by
    obtain ⟨ha, hb, he⟩ := h t List.mem_cons_self
    simp only [TriK.ev]
    rw [Tr.add, Tr.mul, Tr.ev fun s hs => h s (List.mem_cons_of_mem _ hs)]
    simp only [cfp, Int.cast_add, add_mul]
    rw [P3.add]
    congr 1
    unfold P3
    rw [sum_eq_single t.a, sum_eq_single t.b, sum_eq_single t.e]
    · beta_reduce; rw [if_pos ⟨rfl, rfl, rfl⟩]
    · intro k _ ne; beta_reduce; rw [if_neg fun q => ne q.2.2.symm]; simp
    · intro no; exact absurd (mem_range.mpr he) no
    · intro k _ ne; exact sum_eq_zero fun _ _ => by beta_reduce; rw [if_neg fun q => ne q.2.1.symm]; simp
    · intro no; exact absurd (mem_range.mpr hb) no
    · intro k _ ne; exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by beta_reduce; rw [if_neg fun q => ne q.1.symm]; simp
    · intro no; exact absurd (mem_range.mpr ha) no

theorem sm_eq {f : ℕ → ℕ → ℕ} {φ : ℕ → ℕ} (s : ℕ) : ∀ n, (∀ i < n, ∀ r, f i r = r + φ i) → sm f n s = s + ∑ i ∈ range n, φ i
  | 0, _ => by simp [sm]
  | n + 1, h => by
    have : sm f (n + 1) s = f n (sm f n s) := force_eq _ _
    rw [this, h n (by omega), sm_eq s n fun i hi => h i (by omega), sum_range_succ]; omega

theorem dg_slc {w M : ℕ} (N : ℕ) {a b : ℕ} (e : ℕ) (ha : a < M) (hb : b < M) : dg w M (slc w M N e) a b = cof w M N a b e := by
  unfold dg cof slc
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  have t1 : ∀ x y : ℕ, (Nat.land x y).testBit i = (x.testBit i && y.testBit i) := fun x y => Nat.testBit_and x y i
  have t2 : ∀ x k j : ℕ, (Nat.shiftRight x k).testBit j = x.testBit (k + j) := fun x k j => Nat.testBit_shiftRight x
  have t3 : ∀ x k j : ℕ, (Nat.mod x (Nat.pow 2 k)).testBit j = (decide (j < k) && x.testBit j) := fun x k j => Nat.testBit_mod_two_pow x k j
  have t4 : (Nat.sub (Nat.pow 2 w) 1).testBit i = decide (i < w) := Nat.testBit_two_pow_sub_one w i
  rw [t1, t1, t4, t2, t3, t2, t2]
  by_cases hi : i < w
  · have k1 : a + M * b + 1 ≤ M * M := by nlinarith [Nat.mul_le_mul_left M (Nat.succ_le_of_lt hb)]
    have k2 := Nat.mul_le_mul_left w k1
    have : Nat.mul w (Nat.add a (Nat.mul M b)) + i < Nat.mul w (Nat.mul M M) := by
      show w * (a + M * b) + i < w * (M * M)
      rw [Nat.mul_add, Nat.mul_one] at k2; omega
    rw [decide_eq_true this, Bool.true_and]
    congr 2
    show w * (M * (M * e)) + (w * (a + M * b) + i) = w * (a + M * (b + M * e)) + i
    ring
  · rw [decide_eq_false hi, Bool.and_false, Bool.and_false]

/-- the sum over ordered exponents -/
theorem rest_eq (M N : ℕ) : rest w (M + 1) N = ∑ a ∈ range M, ∑ b ∈ range (a + 2), ∑ e ∈ range (b + 1), (six w (M + 1) N (a + 1) b e).natAbs := by
  unfold rest
  simp only [force_eq]
  have := sm_eq (f := fun a s => sm (fun b s => sm (fun e s => Nat.add s (Int.natAbs (sixS w (M + 1) (slc w (M + 1) N (Nat.succ a)) (slc w (M + 1) N b) (slc w (M + 1) N e) (Nat.succ a) b e)))
      (Nat.succ b) s) (Nat.succ (Nat.succ a)) s)
    (φ := fun a => ∑ b ∈ range (a + 2), ∑ e ∈ range (b + 1), (six w (M + 1) N (a + 1) b e).natAbs) 0 M fun a ha r => sm_eq r _ fun b hb r => sm_eq r _ fun e he r => by
      have hb' : b < a + 2 := hb
      have he' : e < b + 1 := he
      have a1 : Nat.succ a < M + 1 := by omega
      have b1 : b < M + 1 := by omega
      have e1 : e < M + 1 := by omega
      unfold sixS six
      rw [dg_slc N e a1 b1, dg_slc N b a1 e1, dg_slc N e b1 a1, dg_slc N _ b1 e1, dg_slc N b e1 a1, dg_slc N _ e1 b1]; rfl
  rw [Nat.zero_add] at this; exact this

/-- the ordered exponents represent all -/
theorem ordered (M : ℕ) (h : ℕ → ℕ → ℕ → ℕ) (h0 : h 0 0 0 = 0) (s1 : ∀ a b e, h a b e = h b a e) (s2 : ∀ a b e, h a b e = h a e b) :
    P3 (M + 1) h ≤ 6 * ∑ a ∈ range M, ∑ b ∈ range (a + 2), ∑ e ∈ range (b + 1), h (a + 1) b e := by
  let g : ℕ → ℕ → ℕ → ℕ := fun a b e => if b ≤ a ∧ e ≤ b then h a b e else 0
  have le (a b e : ℕ) : h a b e ≤ sx g a b e := by
    unfold sx
    rcases le_total a b with ab | ab <;> rcases le_total b e with be | be <;> rcases le_total a e with ae | ae
    · have : g e b a = h a b e := by simp only [g]; rw [if_pos ⟨be, ab⟩, s2 e b a, s1 e a b, s2 a e b]
      omega
    · have : g e b a = h a b e := by simp only [g]; rw [if_pos ⟨be, ab⟩, s2 e b a, s1 e a b, s2 a e b]
      omega
    · have : g b e a = h a b e := by simp only [g]; rw [if_pos ⟨be, ae⟩, s2 b e a, s1 b a e]
      omega
    · have : g b a e = h a b e := by simp only [g]; rw [if_pos ⟨ab, ae⟩, s1 b a e]
      omega
    · have : g e a b = h a b e := by simp only [g]; rw [if_pos ⟨ae, ab⟩, s1 e a b, s2 a e b]
      omega
    · have : g a e b = h a b e := by simp only [g]; rw [if_pos ⟨ae, be⟩, s2 a e b]
      omega
    · have : g a b e = h a b e := by simp only [g]; rw [if_pos ⟨ab, be⟩]
      omega
    · have : g a b e = h a b e := by simp only [g]; rw [if_pos ⟨ab, be⟩]
      omega
  have G : P3 (M + 1) g = ∑ a ∈ range M, ∑ b ∈ range (a + 2), ∑ e ∈ range (b + 1), h (a + 1) b e := by
    have row (a : ℕ) (ha : a < M + 1) : ∑ b ∈ range (M + 1), ∑ e ∈ range (M + 1), g a b e = ∑ b ∈ range (a + 1), ∑ e ∈ range (b + 1), h a b e := by
      rw [← sum_subset (range_subset_range.mpr (by omega : a + 1 ≤ M + 1)) fun b _ hb => sum_eq_zero fun e _ => if_neg fun q => hb (mem_range.mpr (by omega))]
      refine sum_congr rfl fun b hb => ?_
      have hb := mem_range.mp hb
      rw [← sum_subset (range_subset_range.mpr (by omega : b + 1 ≤ M + 1)) fun e _ he => if_neg fun q => he (mem_range.mpr (by omega))]
      exact sum_congr rfl fun e he => if_pos ⟨by omega, by have := mem_range.mp he; omega⟩
    unfold P3
    rw [sum_congr rfl fun a ha => row a (mem_range.mp ha), sum_range_succ']
    simp [h0]
  have : P3 (M + 1) h ≤ P3 (M + 1) (sx g) := sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun e _ => le a b e
  rw [P3.sx, G] at this; omega

/-! ### The end -/
theorem end_sum {p : Poly} (d : ℕ) (n3 : 3 ≤ n) (sym : ∀ i j, u i j = u j i) (one : ∀ i j, |u i j| ≤ 1) (hp : ∀ t ∈ p, t.a < d + 1 ∧ t.b < d + 1 ∧ t.e < d + 1)
    (h : (∑ a ∈ range d, ∑ b ∈ range (a + 2), ∑ e ∈ range (b + 1), (sx (fun a b e => cfp a b e p) (a + 1) b e).natAbs : ℕ) < -cfp 0 0 0 p) : Tr u (fun x y z => ev x y z p) < 0 := by
  let S : ℕ → ℕ → ℕ → ℝ := fun a b e => Tr u fun x y z => x ^ a * (y ^ b * z ^ e)
  have s1 (a b e) : S b a e = S a b e := by
    show Tr u _ = Tr u _; rw [← Tr.swap1 sym]; congr 1; funext x y z; ring
  have s2 (a b e) : S a e b = S a b e := by
    show Tr u _ = Tr u _; rw [← Tr.swap2 sym]; congr 1; funext x y z; ring
  have pos : 0 < S 0 0 0 := by
    have : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩ ∧ k = ⟨2, by omega⟩ then (1 : ℝ) else 0) ≤ S 0 0 0 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
      by_cases q : i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩ ∧ k = ⟨2, by omega⟩
      · obtain ⟨rfl, rfl, rfl⟩ := q
        rw [if_pos ⟨rfl, rfl, rfl⟩, if_pos (by simp)]; simp
      · rw [if_neg q]; split_ifs <;> simp
    refine lt_of_lt_of_le ?_ this
    rw [sum_eq_single ⟨0, by omega⟩, sum_eq_single ⟨1, by omega⟩, sum_eq_single ⟨2, by omega⟩]
    · simp
    all_goals first | (intro x _ ne; simp [ne]) | simp
  have bd (a b e) : |S a b e| ≤ S 0 0 0 := by
    have le (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) : |x ^ a * (y ^ b * z ^ e)| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
      exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) hx) (by positivity) (mul_le_one₀ (pow_le_one₀ (abs_nonneg _) hy) (by positivity) (pow_le_one₀ (abs_nonneg _) hz))
    refine abs_le.mpr ⟨?_, Tr.mono fun i j k _ _ _ => by simpa using (abs_le.mp (le _ _ _ (one i j) (one i k) (one j k))).2⟩
    have : -S 0 0 0 = Tr u fun x y z => (-1) * (x ^ 0 * (y ^ 0 * z ^ 0)) := by rw [Tr.mul]; ring
    rw [this]
    exact Tr.mono fun i j k _ _ _ => by simpa using (abs_le.mp (le _ _ _ (one i j) (one i k) (one j k))).1
  let c : ℕ → ℕ → ℕ → ℝ := fun a b e => cfp a b e p
  let F : ℕ → ℕ → ℕ → ℤ := sx fun a b e => cfp a b e p
  let H : ℕ → ℕ → ℕ → ℕ := fun a b e => if a = 0 ∧ b = 0 ∧ e = 0 then 0 else (F a b e).natAbs
  have t6 : 6 * P3 (d + 1) (fun a b e => c a b e * S a b e) = P3 (d + 1) fun a b e => (F a b e : ℝ) * S a b e := by
    have : (fun a b e => (F a b e : ℝ) * S a b e) = sx fun a b e => c a b e * S a b e := by
      funext a b e
      simp only [F, sx, c, Int.cast_add]
      rw [s2 a b e, s1 a b e, show S b e a = S a b e by rw [s2 b a e, s1 a b e], show S e a b = S a b e by rw [s1 a e b, s2 a b e], show S e b a = S a b e by rw [s1 b e a, s2 b a e, s1 a b e]]
      ring
    rw [this, P3.sx]; ring
  have bound : P3 (d + 1) (fun a b e => (F a b e : ℝ) * S a b e) ≤ F 0 0 0 * S 0 0 0 + (P3 (d + 1) H : ℕ) * S 0 0 0 := by
    have : P3 (d + 1) (fun a b e => (F a b e : ℝ) * S a b e) ≤ P3 (d + 1) fun a b e => (if a = 0 ∧ b = 0 ∧ e = 0 then (F 0 0 0 : ℝ) * S 0 0 0 else 0) + (H a b e : ℝ) * S 0 0 0 := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun e _ => ?_
      by_cases q : a = 0 ∧ b = 0 ∧ e = 0
      · obtain ⟨rfl, rfl, rfl⟩ := q; simp [H]
      · simp only [H, if_neg q, zero_add]
        refine (le_abs_self _).trans ?_
        rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
        exact mul_le_mul_of_nonneg_left (bd a b e) (abs_nonneg _)
    refine this.trans (le_of_eq ?_)
    rw [P3.add]
    congr 1
    · unfold P3
      rw [sum_eq_single 0, sum_eq_single 0, sum_eq_single 0]
      · simp
      all_goals first | (intro x _ ne; simp [ne]) | simp
    · unfold P3; push_cast; simp only [sum_mul]
  have ord := ordered d H (by simp [H]) (fun a b e => by
      have : F a b e = F b a e := by simp only [F, sx]; ring
      simp only [H, this]; exact if_congr (by tauto) rfl rfl) fun a b e => by
      have : F a b e = F a e b := by simp only [F, sx]; ring
      simp only [H, this]; exact if_congr (by tauto) rfl rfl
  have HF : ∑ a ∈ range d, ∑ b ∈ range (a + 2), ∑ e ∈ range (b + 1), H (a + 1) b e = ∑ a ∈ range d, ∑ b ∈ range (a + 2), ∑ e ∈ range (b + 1), (sx (fun a b e => cfp a b e p) (a + 1) b e).natAbs :=
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun e _ => if_neg (by simp)
  replace ord := ord.trans (Nat.mul_le_mul_left 6 (le_of_eq HF))
  generalize (∑ a ∈ range d, ∑ b ∈ range (a + 2), ∑ e ∈ range (b + 1), (sx (fun a b e => cfp a b e p) (a + 1) b e).natAbs) = Z at ord h
  have F0 : F 0 0 0 = 6 * cfp 0 0 0 p := by simp only [F, sx]; ring
  have key : (F 0 0 0 : ℝ) + (P3 (d + 1) H : ℕ) < 0 := by
    have : F 0 0 0 + ((P3 (d + 1) H : ℕ) : ℤ) < 0 := by rw [F0]; omega
    exact_mod_cast this
  rw [Tr.ev hp]
  have := mul_neg_of_neg_of_pos key pos
  rw [add_mul] at this
  show P3 (d + 1) (fun a b e => c a b e * S a b e) < 0
  linarith

/-- **There are no `n = C.m + 2` lines whose inner products have squares at most `C.A / C.B`.** -/
theorem no_lines (C : Cert) (h : check C = true) {c : ℝ} (hn : n = C.m + 2) (n3 : 3 ≤ n) (hc : C.B * c ^ 2 ≤ C.A) : SNoneL n c := by
  intro X s
  obtain ⟨w1, h⟩ := and2_iff.mp h
  obtain ⟨sm, h⟩ := and2_iff.mp h
  obtain ⟨dg, h⟩ := and2_iff.mp h
  obtain ⟨dW, dQ⟩ := and2_iff.mp dg
  simp only [force_eq, forceI_eq] at h
  have w1 : 1 ≤ C.w := Nat.le_of_ble_eq_true w1
  have sm : nrm C < 2 ^ (C.w - 1) := Eq.mp Nat.blt_eq sm
  have g := good_Q (w := C.w) (M := 2 * C.d + 1) s.1 hc s.2 dQ (good_W s.1 hn dW ⟨_, Rep.zero, by rw [Tr.zero]⟩)
  obtain ⟨f, ⟨p, p1, p2, p3, p4⟩, pos⟩ := g
  have hp : ∀ t ∈ p, t.a < 2 * C.d + 1 ∧ t.b < 2 * C.d + 1 ∧ t.e < 2 * C.d + 1 := fun t ht => by have := p4 t ht; omega
  have cof {a b e : ℕ} (ha : a < 2 * C.d + 1) (hb : b < 2 * C.d + 1) (he : e < 2 * C.d + 1) := cof_eq w1 hp (p3.trans_lt sm) ha hb he
  rw [p1] at cof
  have neg := end_sum (u := fun i j => ⟪X i, X j⟫) (2 * C.d) n3 (fun i j => real_inner_comm _ _) (fun i j => by
    have := abs_real_inner_le_norm (X i) (X j); rwa [s.1 i, s.1 j, one_mul] at this) hp ?_
  · rw [funext fun x => funext fun y => funext fun z => p2 x y z] at neg; exact absurd pos (not_le.mpr neg)
  · unfold small at h
    rw [force_eq] at h
    set N := Int.toNat (Int.add (value C) (Int.ofNat (ones C.w (Nat.mul (Nat.succ (Nat.mul 2 C.d)) (Nat.mul (Nat.succ (Nat.mul 2 C.d)) (Nat.succ (Nat.mul 2 C.d))))))) with hN
    have r := rest_eq (w := C.w) (2 * C.d) N
    have c0 : TriK.cof C.w (2 * C.d + 1) N 0 0 0 = cfp 0 0 0 p := cof (by omega) (by omega) (by omega)
    have e : ∑ a ∈ range (2 * C.d), ∑ b ∈ range (a + 2), ∑ e ∈ range (b + 1), (sx (fun a b e => cfp a b e p) (a + 1) b e).natAbs = rest C.w (2 * C.d + 1) N := by
      rw [r]
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun e he => congrArg _ ?_
      have ha := mem_range.mp ha; have hb := mem_range.mp hb; have he := mem_range.mp he
      have a1 : a + 1 < 2 * C.d + 1 := by omega
      have b1 : b < 2 * C.d + 1 := by omega
      have e1 : e < 2 * C.d + 1 := by omega
      have C {a b e : ℕ} (ha : a < 2 * C.d + 1) (hb : b < 2 * C.d + 1) (he : e < 2 * C.d + 1) := (cof ha hb he).symm
      show cfp _ _ _ p + cfp _ _ _ p + (cfp _ _ _ p + cfp _ _ _ p) + (cfp _ _ _ p + cfp _ _ _ p) = _
      rw [C a1 b1 e1, C a1 e1 b1, C b1 a1 e1, C b1 e1 a1, C e1 a1 b1, C e1 b1 a1]; rfl
    rw [e, ← c0]
    revert h
    show Int.rec (motive := fun _ => Bool) _ _ (TriK.cof C.w (2 * C.d + 1) N 0 0 0) = true → _
    rcases TriK.cof C.w (2 * C.d + 1) N 0 0 0 with k | k
    · intro h; exact absurd h (by simp)
    · intro h
      have : rest C.w (2 * C.d + 1) N ≤ k := Nat.le_of_ble_eq_true h
      omega

end Lines.TriK
end
#print axioms Lines.TriK.no_lines
