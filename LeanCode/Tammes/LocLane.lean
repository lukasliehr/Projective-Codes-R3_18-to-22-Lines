import Tammes.LocPassK
import Tammes.Lib

/-! # Lanes of 160 bits: sums, products, minimum and maximum of all lanes at once -/

namespace Tammes.Loc.K.Ps

/-- not proved by `rfl`, so that `simp` leaves a proof term and the kernel compares nothing with large numerals -/
theorem fc_eq {α : Type} (e : ℕ) (f : ℕ → α) : fc e f = f e := by cases e <;> rfl
theorem nadd (a b : ℕ) : Nat.add a b = a + b := by cases b <;> rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := by cases b <;> rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := by cases b <;> rfl
theorem fcI_eq {α : Type} (e : ℤ) (f : ℤ → α) : fcI e f = f e := by cases e <;> rfl
theorem nd_iff {a b : Bool} : nd a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [nd]
theorem leI_eq (a b : ℤ) : leI a b = decide (a ≤ b) := by
  unfold leI
  rw [show Int.sub b a = b - a from rfl]
  rcases h : b - a with n | n
  · have : a ≤ b := by have := Int.natCast_nonneg n; simp only [Int.ofNat_eq_natCast] at h; omega
    simp [this]
  · have : ¬ a ≤ b := by have := Int.negSucc_lt_zero n; omega
    simp [this]
theorem ltI_eq (a b : ℤ) : ltI a b = decide (a < b) := by
  unfold ltI
  rw [show Int.sub a b = a - b from rfl]
  rcases h : a - b with n | n
  · have : ¬ a < b := by have := Int.natCast_nonneg n; simp only [Int.ofNat_eq_natCast] at h; omega
    simp [this]
  · have : a < b := by have := Int.negSucc_lt_zero n; omega
    simp [this]
theorem mnI_eq (a b : ℤ) (k : ℤ → Bool) : mnI a b k = k (min a b) := by
  unfold mnI; rw [leI_eq]
  by_cases h : a ≤ b
  · rw [min_eq_left h]; simp [h]
  · rw [min_eq_right (by omega)]; simp [h]
theorem mxI_eq (a b : ℤ) (k : ℤ → Bool) : mxI a b k = k (max a b) := by
  unfold mxI; rw [leI_eq]
  by_cases h : a ≤ b
  · rw [max_eq_right h]; simp [h]
  · rw [max_eq_left (by omega)]; simp [h]

theorem B_eq : B = 2 ^ 160 := by unfold B; norm_num
theorem HB_eq : HB = 2 ^ 159 := by unfold HB; norm_num
theorem B_two : B = 2 * HB := by unfold B HB; norm_num
theorem HB_pos : 0 < HB := by unfold HB; norm_num
theorem B_pos : 0 < B := by unfold B; norm_num

/-- the number with the lanes `f W`, `W` in `l`, first lane lowest -/
def pk (l : List ℕ) (f : ℕ → ℕ) : ℕ := l.foldr (fun W s => f W + B * s) 0

@[simp] theorem pk_nil (f : ℕ → ℕ) : pk [] f = 0 := rfl
@[simp] theorem pk_cons (W : ℕ) (l : List ℕ) (f : ℕ → ℕ) : pk (W :: l) f = f W + B * pk l f := rfl

theorem pk_congr {l : List ℕ} {f g : ℕ → ℕ} (h : ∀ W ∈ l, f W = g W) : pk l f = pk l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [pk_cons, pk_cons, h a List.mem_cons_self, ih fun W hW => h W (List.mem_cons_of_mem _ hW)]

theorem ones_eq (l : List ℕ) : ones l = pk l fun _ => 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [pk_cons, ← ih]; rfl
theorem col_eq (m v : ℕ) (l : List ℕ) : col m v l = pk l fun W => (W >>> (m * v)) % 2 ^ m := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [pk_cons, ← ih]; rfl

theorem pk_add (l : List ℕ) (f g : ℕ → ℕ) : pk l f + pk l g = pk l fun W => f W + g W := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [pk_cons, ← ih]; ring
theorem pk_mul (c : ℕ) (l : List ℕ) (f : ℕ → ℕ) : c * pk l f = pk l fun W => c * f W := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [pk_cons, ← ih]; ring
theorem pk_one (c : ℕ) (l : List ℕ) : c * ones l = pk l fun _ => c := by rw [ones_eq, pk_mul]; simp
theorem pk_sub {l : List ℕ} {f g : ℕ → ℕ} (h : ∀ W ∈ l, g W ≤ f W) : pk l f - pk l g = pk l fun W => f W - g W := by
  have : pk l g + (pk l fun W => f W - g W) = pk l f := by
    rw [pk_add]; exact pk_congr fun W hW => by have := h W hW; omega
  omega

theorem land_two (a b c d : ℕ) (ha : a < B) (hc : c < B) : Nat.land (a + B * b) (c + B * d) = Nat.land a c + B * Nat.land b d := by
  rw [B_eq] at *
  show (a + 2 ^ 160 * b) &&& (c + 2 ^ 160 * d) = (a &&& c) + 2 ^ 160 * (b &&& d)
  have p : 0 < 2 ^ 160 := by positivity
  have h1 : ((a + 2 ^ 160 * b) &&& (c + 2 ^ 160 * d)) % 2 ^ 160 = a &&& c := by
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]
  have h2 : ((a + 2 ^ 160 * b) &&& (c + 2 ^ 160 * d)) / 2 ^ 160 = b &&& d := by
    rw [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ p, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hc, zero_add, zero_add]
  have := Nat.mod_add_div ((a + 2 ^ 160 * b) &&& (c + 2 ^ 160 * d)) (2 ^ 160)
  rw [h1, h2] at this
  exact this.symm

theorem pk_land {l : List ℕ} {f g : ℕ → ℕ} (hf : ∀ W ∈ l, f W < B) (hg : ∀ W ∈ l, g W < B) : Nat.land (pk l f) (pk l g) = pk l fun W => Nat.land (f W) (g W) := by
  induction l with
  | nil => exact Nat.and_self 0
  | cons a l ih =>
    simp only [pk_cons]
    rw [land_two _ _ _ _ (hf a List.mem_cons_self) (hg a List.mem_cons_self), ih (fun W hW => hf W (List.mem_cons_of_mem _ hW)) fun W hW => hg W (List.mem_cons_of_mem _ hW)]

theorem land_top {x : ℕ} (h : x < B) : Nat.land x HB = if HB ≤ x then HB else 0 := by
  rw [B_eq] at h
  rw [HB_eq]
  show x &&& 2 ^ 159 = _
  rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  have e : (2:ℕ) ^ 160 = 2 * 2 ^ 159 := by norm_num
  rw [e] at h
  have p : 0 < 2 ^ 159 := by positivity
  split
  · next g =>
    have : x / 2 ^ 159 = 1 := by
      apply Nat.div_eq_of_lt_le
      · rw [one_mul]; exact g
      · exact h
    rw [this]; simp
  · next g => rw [Nat.div_eq_of_lt (not_le.mp g)]; simp
theorem land_low {x : ℕ} (h : HB ≤ x) (h' : x < B) : Nat.land x (HB - 1) = x - HB := by
  rw [B_eq] at h'
  rw [HB_eq] at h ⊢
  show x &&& (2 ^ 159 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have e : (2:ℕ) ^ 160 = 2 * 2 ^ 159 := by norm_num
  rw [e] at h'
  rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

/-- **Minimum and maximum of all lanes.** -/
theorem mm_eq {l : List ℕ} {f g : ℕ → ℕ} (hf : ∀ W ∈ l, f W < HB) (hg : ∀ W ∈ l, g W < HB) (k : ℕ → ℕ → Bool) :
    mm (HB * ones l) (pk l f) (pk l g) k = k (pk l fun W => min (f W) (g W)) (pk l fun W => max (f W) (g W)) := by
  have two := B_two
  have pos := HB_pos
  unfold mm
  simp only [fc_eq]
  have d : Nat.sub (Nat.add (pk l f) (HB * ones l)) (pk l g) = pk l fun W => f W + HB - g W := by
    show pk l f + HB * ones l - pk l g = _
    rw [pk_one, pk_add]; exact pk_sub fun W hW => by have := hg W hW; omega
  rw [d]
  have c : Nat.land (pk l fun W => f W + HB - g W) (HB * ones l) = pk l fun W => HB * if g W ≤ f W then 1 else 0 := by
    rw [pk_one, pk_land (fun W hW => by have := hf W hW; omega) fun W _ => by omega]
    refine pk_congr fun W hW => ?_
    have h1 := hf W hW
    have h2 := hg W hW
    rw [land_top (by omega)]
    by_cases h : g W ≤ f W
    · rw [if_pos (by omega), if_pos h, mul_one]
    · rw [if_neg (by omega), if_neg h, mul_zero]
  rw [c]
  have s : Nat.shiftRight (pk l fun W => HB * if g W ≤ f W then 1 else 0) 159 = pk l fun W => if g W ≤ f W then 1 else 0 := by
    rw [← pk_mul]
    show (HB * _) >>> 159 = _
    rw [Nat.shiftRight_eq_div_pow, ← HB_eq, Nat.mul_div_cancel_left _ pos]
  rw [s]
  have t : Nat.sub (pk l fun W => HB * if g W ≤ f W then 1 else 0) (pk l fun W => if g W ≤ f W then 1 else 0) = pk l fun W => (HB - 1) * if g W ≤ f W then 1 else 0 := by
    show pk l _ - pk l _ = _
    rw [pk_sub fun W _ => by split <;> omega]
    exact pk_congr fun W _ => by split <;> omega
  rw [t]
  have e : Nat.land (pk l fun W => f W + HB - g W) (pk l fun W => (HB - 1) * if g W ≤ f W then 1 else 0) = pk l fun W => f W - g W := by
    rw [pk_land (fun W hW => by have := hf W hW; omega) fun W _ => by split <;> omega]
    refine pk_congr fun W hW => ?_
    have h1 := hf W hW
    by_cases h : g W ≤ f W
    · rw [if_pos h, mul_one, land_low (by omega) (by omega)]; omega
    · rw [if_neg h, mul_zero]
      show _ &&& 0 = _
      rw [Nat.and_zero]; omega
  rw [e]
  have a : Nat.sub (pk l f) (pk l fun W => f W - g W) = pk l fun W => min (f W) (g W) := by
    show pk l f - pk l _ = _
    rw [pk_sub fun W _ => by omega]
    exact pk_congr fun W _ => by omega
  have b : Nat.add (pk l g) (pk l fun W => f W - g W) = pk l fun W => max (f W) (g W) := by
    show pk l g + pk l _ = _
    rw [pk_add]
    exact pk_congr fun W _ => by omega
  rw [a, b]

/-- one lane -/
theorem gt_eq {l : List ℕ} {f : ℕ → ℕ} (hf : ∀ W ∈ l, f W < B) : ∀ {r : ℕ} (h : r < l.length), gt r (pk l f) = f l[r] := by
  induction l with
  | nil => intro r h; simp at h
  | cons a l ih =>
    intro r h
    have ha := hf a List.mem_cons_self
    cases r with
    | zero =>
      show ((f a + B * pk l f) >>> (160 * 0)) % B = f a
      rw [mul_zero, Nat.shiftRight_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    | succ r =>
      have := ih (fun W hW => hf W (List.mem_cons_of_mem _ hW)) (r := r) (by simpa using h)
      rw [List.getElem_cons_succ, ← this]
      show ((f a + B * pk l f) >>> (160 * (r + 1))) % B = (pk l f >>> (160 * r)) % B
      rw [show 160 * (r + 1) = 160 + 160 * r by ring, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 160, ← B_eq, Nat.add_mul_div_left _ _ B_pos,
        Nat.div_eq_of_lt ha, zero_add]

end Tammes.Loc.K.Ps
