import Tammes.CertKernel
import Tammes.Lib

/-! # Lanes: soundness of the packed comparison -/

namespace Tammes.CertK
open FaceK (force and2)

theorem force_eq {α : Type} (e : ℕ) (f : ℕ → α) : force e f = f e := rfl
theorem and2_iff {a b : Bool} : and2 a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [and2]

/-- the number with the lanes `l`, first lane lowest -/
def ofL (l : List ℕ) : ℕ := l.foldr (fun a s => a + 4294967296 * s) 0

@[simp] theorem ofL_nil : ofL [] = 0 := rfl
@[simp] theorem ofL_cons (a : ℕ) (l : List ℕ) : ofL (a :: l) = a + 4294967296 * ofL l := rfl

theorem ofL_append (l r : List ℕ) : ofL (l ++ r) = ofL l + 4294967296 ^ l.length * ofL r := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, ofL_cons, ih, List.length_cons, pow_succ]; ring

theorem ofL_lt {l : List ℕ} (h : ∀ a ∈ l, a < 4294967296) : ofL l < 4294967296 ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h a (List.mem_cons_self ..)
    simp only [ofL_cons, List.length_cons, pow_succ]; omega

theorem ofL_split {l : List ℕ} (h : ∀ a ∈ l, a < 4294967296) (k : ℕ) (hk : k ≤ l.length) :
    ofL l % 4294967296 ^ k = ofL (l.take k) ∧ ofL l / 4294967296 ^ k = ofL (l.drop k) := by
  have e : ofL l = ofL (l.take k) + 4294967296 ^ k * ofL (l.drop k) := by
    conv_lhs => rw [← List.take_append_drop k l, ofL_append]
    rw [List.length_take, min_eq_left hk]
  have b : ofL (l.take k) < 4294967296 ^ k := by
    have := ofL_lt (l := l.take k) fun a ha => h a (List.mem_of_mem_take ha)
    rwa [List.length_take, min_eq_left hk] at this
  constructor
  · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b]
  · rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt b, zero_add]

section
variable {ι : Type}
theorem ofL_add (l : List ι) (f g : ι → ℕ) : ofL (l.map f) + ofL (l.map g) = ofL (l.map fun x => f x + g x) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, ofL_cons, ← ih]; ring
theorem ofL_mul (c : ℕ) (l : List ι) (f : ι → ℕ) : c * ofL (l.map f) = ofL (l.map fun x => c * f x) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, ofL_cons, ← ih]; ring

theorem land_split (a b c d : ℕ) (ha : a < 4294967296) (hc : c < 4294967296) :
    Nat.land (a + 4294967296 * b) (c + 4294967296 * d) = Nat.land a c + 4294967296 * Nat.land b d := by
  have e : (4294967296 : ℕ) = 2 ^ 32 := by norm_num
  show (a + 4294967296 * b) &&& (c + 4294967296 * d) = (a &&& c) + 4294967296 * (b &&& d)
  have h1 : ((a + 4294967296 * b) &&& (c + 4294967296 * d)) % 2 ^ 32 = a &&& c := by
    rw [Nat.and_mod_two_pow, ← e, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]
  have h2 : ((a + 4294967296 * b) &&& (c + 4294967296 * d)) / 2 ^ 32 = b &&& d := by
    rw [Nat.and_div_two_pow, ← e, Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hc, zero_add, zero_add]
  have := Nat.mod_add_div ((a + 4294967296 * b) &&& (c + 4294967296 * d)) (2 ^ 32)
  rw [h1, h2, ← e] at this
  exact this.symm

/-- **The comparison of all lanes.** -/
theorem le_sound {l : List ι} {f : ι → ℕ} {M : ℕ} (hM : M ≤ 2147483647) (hf : ∀ x ∈ l, f x ≤ 2147483648)
    (h : le (ofL (l.map fun _ => 1)) (ofL (l.map f)) M = true) : ∀ x ∈ l, f x ≤ M := by
  have h' : Nat.land ((2147483648 + M) * ofL (l.map fun _ => 1) - ofL (l.map f)) (2147483648 * ofL (l.map fun _ => 1)) = 2147483648 * ofL (l.map fun _ => 1) :=
    Nat.eq_of_beq_eq_true h
  clear h
  rw [ofL_mul, ofL_mul] at h'
  have e : ofL (l.map fun _ => (2147483648 + M) * 1) - ofL (l.map f) = ofL (l.map fun x => 2147483648 + M - f x) := by
    have : ofL (l.map f) + ofL (l.map fun x => 2147483648 + M - f x) = ofL (l.map fun _ => (2147483648 + M) * 1) := by
      rw [ofL_add]; congr 1; exact List.map_congr_left fun x hx => by have := hf x hx; omega
    omega
  rw [e] at h'
  clear e
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    simp only [List.map_cons, ofL_cons] at h'
    have ha := hf a (List.mem_cons_self ..)
    rw [land_split _ _ _ _ (by omega) (by norm_num)] at h'
    have b1 : Nat.land (2147483648 + M - f a) (2147483648 * 1) ≤ 2147483648 * 1 := Nat.and_le_right
    have b2 : Nat.land (2147483648 + M - f a) (2147483648 * 1) ≤ 2147483648 + M - f a := Nat.and_le_left
    have b3 : Nat.land (ofL (l.map fun x => 2147483648 + M - f x)) (ofL (l.map fun _ => 2147483648 * 1)) ≤ ofL (l.map fun _ => 2147483648 * 1) := Nat.and_le_right
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (by omega) x hx
end

/-! ### The packed tables -/

/-- the pairs `(i, j)`, `i + j < n` -/
def idx (n : ℕ) : List (ℕ × ℕ) := (List.range' 0 n).flatMap fun i => (List.range (n - i)).map fun j => (i, j)

theorem mem_idx {n i j : ℕ} (h : i + j < n) : (i, j) ∈ idx n := by
  simp only [idx, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨i, List.mem_range'_1.mpr ⟨by omega, by omega⟩, j, by omega, rfl, rfl⟩

theorem asc_eq (g : ℕ → ℕ) (n : ℕ) : asc g n = ofL ((List.range n).map g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : asc g (n + 1) = asc g n + g n * 4294967296 ^ n := rfl
    rw [this, ih, List.range_succ, List.map_append, ofL_append]; simp; ring

theorem desc_eq (g : ℕ → ℕ) (n : ℕ) : desc g n = ofL ((List.range n).map g).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : desc g (n + 1) = g n + 4294967296 * desc g n := rfl
    rw [this, ih, List.range_succ, List.map_append, List.reverse_append]; rfl

theorem blocks_eq {n : ℕ} {h : ℕ → ℕ} {H : ℕ → List ℕ} : ∀ (c i : ℕ), i + c ≤ n → (∀ i < n, h i = ofL (H i) ∧ (H i).length = n - i) →
    blocks n h c i = ofL ((List.range' i c).flatMap H) := by
  intro c
  induction c with
  | zero => intro i _ _; rfl
  | succ c ih =>
    intro i hi hh
    have : blocks n h (c + 1) i = h i + 4294967296 ^ (n - i) * blocks n h c (i + 1) := rfl
    rw [this, ih (i + 1) (by omega) hh, (hh i (by omega)).1, List.range'_succ, List.flatMap_cons, ofL_append, (hh i (by omega)).2]

theorem idx_map (n : ℕ) (v : ℕ × ℕ → ℕ) : (idx n).map v = (List.range' 0 n).flatMap fun i => (List.range (n - i)).map fun j => v (i, j) := by
  simp only [idx, List.map_flatMap, List.map_map]; rfl

theorem lev0_eq (n : ℕ) (g : ℕ → ℕ) : lev0 n g = ofL ((idx n).map fun p => g p.1) := by
  rw [idx_map]
  refine blocks_eq n 0 (by omega) fun i hi => ⟨?_, by simp⟩
  show g i * (asc (fun _ => 1) n % 4294967296 ^ (n - i)) = _
  rw [asc_eq, (ofL_split (l := (List.range n).map fun _ => 1) (by simp) (n - i) (by simp)).1, ← List.map_take, List.take_range, min_eq_left (by omega), ofL_mul]
  simp

theorem lev1_eq (n : ℕ) (g : ℕ → ℕ) (hg : ∀ i < n, g i < 4294967296) : lev1 n g = ofL ((idx n).map fun p => g p.2) := by
  rw [idx_map]
  refine blocks_eq n 0 (by omega) fun i hi => ⟨?_, by simp⟩
  show asc g n % 4294967296 ^ (n - i) = _
  rw [asc_eq, (ofL_split (l := (List.range n).map g) (by simpa using hg) (n - i) (by simp)).1, ← List.map_take, List.take_range, min_eq_left (by omega)]

theorem lev2_eq (n : ℕ) (g : ℕ → ℕ) (hg : ∀ i < n, g i < 4294967296) : lev2 n g = ofL ((idx n).map fun p => g (n - 1 - p.1 - p.2)) := by
  rw [idx_map]
  refine blocks_eq n 0 (by omega) fun i hi => ⟨?_, by simp⟩
  show desc g n / 4294967296 ^ i = _
  rw [desc_eq, (ofL_split (l := ((List.range n).map g).reverse) (by simpa using hg) i (by simp; omega)).2]
  congr 1
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp only [List.getElem_drop, List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  congr 1; omega

/-- all lanes: row and pair -/
def lan (n : ℕ) (l : List ℕ) : List (ℕ × ℕ × ℕ) := l.flatMap fun r => (idx n).map fun p => (r, p)

theorem mem_lan {n : ℕ} {l : List ℕ} {r i j : ℕ} (hr : r ∈ l) (h : i + j < n) : (r, i, j) ∈ lan n l :=
  List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨(i, j), mem_idx h, rfl⟩⟩

theorem levs_eq {n : ℕ} (hn : (idx n).length = lanes n) {h : ℕ → ℕ} {v : ℕ → ℕ × ℕ → ℕ} (l : List ℕ) (hv : ∀ r ∈ l, h r = ofL ((idx n).map (v r))) :
    levs (4294967296 ^ lanes n) h l = ofL ((lan n l).map fun x => v x.1 x.2) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    have : levs (4294967296 ^ lanes n) h (r :: l) = h r + 4294967296 ^ lanes n * levs (4294967296 ^ lanes n) h l := rfl
    have e : lan n (r :: l) = ((idx n).map fun p => (r, p)) ++ lan n l := List.flatMap_cons
    rw [this, ih fun x hx => hv x (List.mem_cons_of_mem _ hx), hv r (List.mem_cons_self ..), e, List.map_append, ofL_append, List.length_map, List.length_map, hn, List.map_map]
    rfl

end Tammes.CertK
