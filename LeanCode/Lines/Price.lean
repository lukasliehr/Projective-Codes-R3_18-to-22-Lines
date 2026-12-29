import Lines.PriceK
import Lines.GeoPair
import Tammes.WideFaceStar

/-! # Prices of the stars of the quotient for one class of degrees: soundness

`dict_prices`: for a hull of antipodal points in the class `c, dg, q` (`IsClass`: `2 q i` vertices of the degree `dg i`) there are prices `s` of the vertices, equal for `v` and `τ v`, with the sum
at most `2 B` (`B` for the `n` lines), and every entry of the dictionary of the search that fits to the star of `v` has a price at most `s v`. `no_class`: a class with a negative budget is empty. -/

noncomputable section
open Finset
namespace Lines.Price
open Tammes Tammes.Hull27 Tammes.Hull27.Atlas Tammes.CertK
open Tammes.Wide.Star4 (nb_l nb_r)

/-! ### What the search gets -/
/-- **The entry `key` stands for the star `w` of a vertex of degree `d`**: the digits to the base 16 are `d` and the letters of `w`, or 0 for a letter that is not known. -/
def Fit (key d : ℕ) (w : List ℕ) : Prop := key / 16 ^ d = d ∧ ∀ i < d, key / 16 ^ i % 16 = 0 ∨ key / 16 ^ i % 16 = w.getD (d - 1 - i) 0

def DictP {N : ℕ} (τ : Equiv.Perm (Fin N)) (T : Atlas N) (dict B : ℕ) : Prop :=
  ∃ s : Fin N → ℕ, (∀ v, s (τ v) = s v) ∧ ∑ v, s v ≤ 2 * B ∧
    ∀ v u, T.edge v u → ∀ i, Fit (ent dict i % 2 ^ 40) (T.nbr v).card (T.word v u) → ent dict i / 2 ^ 40 ≤ s v

/-- the vertices belong to the class: every degree is one of the `c` degrees `dg i`, and `2 q i` vertices have it -/
def IsClass {N : ℕ} (T : Atlas N) (c dg q : ℕ) : Prop :=
  (∀ v, ∃ i < c, (T.nbr v).card = dgr dg i) ∧ ∀ i < c, (univ.filter fun v => (T.nbr v).card = dgr dg i).card = 2 * cnt q i

/-! ### Numbers of the letters -/
theorem cnt_eq (q i : ℕ) : cnt q i = q / 256 ^ i % 256 := by
  show q >>> (8 * i) % 256 = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul]; norm_num

theorem cnt_sub {q i : ℕ} (h : 0 < cnt q i) (j : ℕ) : cnt (q - 256 ^ i) j = if j = i then cnt q i - 1 else cnt q j := by
  simp only [cnt_eq] at h ⊢
  have p (k : ℕ) : 0 < 256 ^ k := by positivity
  rcases lt_trichotomy j i with a | rfl | a
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt a
    rw [if_neg (by omega), show 256 ^ (j + k + 1) = 256 ^ j * (256 * 256 ^ k) by ring]
    rw [show 256 ^ (j + k + 1) = 256 ^ j * (256 * 256 ^ k) by ring, ← Nat.div_div_eq_div_mul] at h
    have l : 256 * 256 ^ k ≤ q / 256 ^ j := by
      by_contra no
      rw [Nat.div_eq_of_lt (not_le.mp no)] at h; simp at h
    rw [Nat.sub_mul_div]
    generalize q / 256 ^ j = a at *; omega
  · rw [if_pos rfl]
    have := Nat.sub_mul_div q (256 ^ j) 1
    rw [mul_one] at this
    rw [this]; generalize q / 256 ^ j = a at *; omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt a
    have := Nat.sub_mul_div q (256 ^ i) 1
    rw [mul_one] at this
    have e (X : ℕ) : X / 256 ^ (i + k + 1) = X / 256 ^ i / 256 / 256 ^ k := by rw [show 256 ^ (i + k + 1) = 256 ^ i * (256 * 256 ^ k) by ring, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    rw [if_neg (by omega), e, e, this, show (q / 256 ^ i - 1) / 256 = q / 256 ^ i / 256 by generalize q / 256 ^ i = a at *; omega]

theorem cnt_low {q x i : ℕ} (h : x ≤ i) : cnt ((q >>> (8 * x)) <<< (8 * x)) i = cnt q i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have p : 0 < 256 ^ x := by positivity
  have e : (2 : ℕ) ^ (8 * x) = 256 ^ x := by rw [pow_mul]; norm_num
  rw [cnt_eq, cnt_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, e, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ p]

/-- the letters fit into the numbers `q` -/
structure Fits (c q : ℕ) (l : List ℕ) : Prop where
  lt : ∀ d ∈ l, d < c
  le : ∀ i < c, l.count i ≤ cnt q i

variable {c dg q : ℕ}
theorem pick_ok {k : ℕ → ℕ → Bool} (h : pick c k q = true) {d : ℕ} {l : List ℕ} (F : Fits c q (d :: l)) : k d (q - 256 ^ d) = true ∧ Fits c (q - 256 ^ d) l := by
  have hd := F.lt d (by simp)
  have pos : 0 < cnt q d := lt_of_lt_of_le (by simp) (F.le d hd)
  have a := all_iff.mp h d hd
  have z : Nat.beq (cnt q d) 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
  rw [z] at a
  refine ⟨a, fun x hx => F.lt x (by simp [hx]), fun i hi => ?_⟩
  have b := F.le i hi
  rw [cnt_sub pos]
  rw [List.count_cons] at b
  by_cases e : i = d
  · subst e; rw [if_pos rfl]; simp at b; omega
  · rw [if_neg e]; exact le_trans (Nat.le_add_right _ _) b

theorem pickP_ok {p : ℕ} {k : ℕ → ℕ → Bool} (h : pickP c dg p k q = true) {d : ℕ} {l : List ℕ} (F : Fits c q (d :: l)) (hp : p = 0 ∨ p = dgr dg d) :
    k d (q - 256 ^ d) = true ∧ Fits c (q - 256 ^ d) l := by
  obtain ⟨h, F⟩ := pick_ok h F
  refine ⟨?_, F⟩
  by_cases z : p = 0
  · subst z; exact h
  · have e : Nat.beq p (dgr dg d) = true := by rw [Nat.beq_eq]; omega
    have z : Nat.beq p 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact z
    simp only [e, z] at h; exact h

/-! ### The walk along a word -/
theorem digit_eq (key i : ℕ) : digit key i = key / 16 ^ i % 16 := by
  show key >>> (4 * i) % 16 = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul]; norm_num

/-- the sum of the shares for all windows of four letters; `W` the three letters before -/
def win (c M G : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | W, d :: l => fld G (c * W + d) + win c M G ((c * W + d) % M) l
/-- the digits of `key` fit to the last letters `l` -/
def Let (dg key : ℕ) : List ℕ → Prop
  | [] => True
  | d :: l => (digit key l.length = 0 ∨ digit key l.length = dgr dg d) ∧ Let dg key l
theorem force_eq {α : Type} (e : ℕ) (f : ℕ → α) : FaceK.force e f = f e := rfl

variable {M G L x y z key : ℕ}
theorem walk_ok : ∀ {l : List ℕ} {W s q : ℕ}, walk c dg M G L x y z key l.length W s q = true → Fits c q l → Let dg key l → L ≤ s + win c M G W (l ++ [x, y, z])
  | [], W, s, _, h, _, _ => by
    have h : Nat.ble L (s + fld G (c * W + x) + fld G (c * ((c * W + x) % M) + y) + fld G (c * ((c * ((c * W + x) % M) + y) % M) + z)) = true := h
    have h := Nat.le_of_ble_eq_true h
    simp only [List.nil_append, win]; omega
  | d :: l, W, s, _, h, F, D => by
    obtain ⟨h, F⟩ := pickP_ok (k := fun d q => put c M G W s d fun W s => walk c dg M G L x y z key l.length W s q) h F D.1
    have h : walk c dg M G L x y z key l.length ((c * W + d) % M) (s + fld G (c * W + d)) _ = true := h
    have := walk_ok h F D.2
    rw [List.cons_append, win]; omega

theorem rest_ok {n q : ℕ} (h : rest c dg M G L key n x q = true) {l : List ℕ} (F : Fits c q (y :: z :: l)) (hl : l.length = n) (D : Let dg key (y :: z :: l)) :
    L ≤ win c M G (c * (c * x + y) + z) (l ++ [x, y, z]) := by
  subst hl
  obtain ⟨Dy, Dz, D⟩ := D
  unfold rest at h
  rw [force_eq] at h
  obtain ⟨h, F⟩ := pickP_ok h F Dy
  rw [force_eq] at h
  obtain ⟨h, F⟩ := pickP_ok h F Dz
  have := walk_ok h F D
  rwa [Nat.zero_add] at this

theorem mod_three {a b e f : ℕ} (hb : b < c) (he : e < c) (hf : f < c) : (c * (c * (c * a + b) + e) + f) % c ^ 3 = c * (c * b + e) + f := by
  rw [show c * (c * (c * a + b) + e) + f = c ^ 3 * a + (c * (c * b + e) + f) by ring, Nat.mul_add_mod]
  refine Nat.mod_eq_of_lt ?_
  calc c * (c * b + e) + f < c * (c * b + e) + c := by omega
    _ = c * (c * b + e + 1) := by ring
    _ ≤ c * (c * c) := Nat.mul_le_mul_left _ (by calc c * b + e + 1 ≤ c * b + c := by omega
                                                  _ = c * (b + 1) := by ring
                                                  _ ≤ c * c := Nat.mul_le_mul_left _ hb)
    _ = c ^ 3 := by ring

theorem win_range (G : ℕ) (a : ℕ → ℕ) (ha : ∀ i, a i < c) : ∀ m k, win c (c ^ 3) G (c * (c * a k + a (k + 1)) + a (k + 2)) ((List.range m).map fun i => a (k + 3 + i)) =
    ∑ i ∈ range m, fld G (c * (c * (c * a (k + i) + a (k + i + 1)) + a (k + i + 2)) + a (k + i + 3))
  | 0, k => by simp [win]
  | m + 1, k => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, win, sum_range_succ']
    have := win_range G a ha m (k + 1)
    rw [show ((fun i => a (k + 3 + i)) ∘ Nat.succ) = fun i => a (k + 1 + 3 + i) from funext fun i => by simp only [Function.comp]; congr 1; omega]
    rw [Nat.add_zero, mod_three (ha _) (ha _) (ha _), show c * (c * a (k + 1) + a (k + 2)) + a (k + 3) = c * (c * a (k + 1) + a (k + 1 + 1)) + a (k + 1 + 2) from rfl, this, Nat.add_comm]
    congr 1
    exact sum_congr rfl fun i _ => by rw [show k + 1 + i = k + (i + 1) by omega]

/-- the part of `F` for one letter -/
theorem fld_part (F d i : ℕ) (hi : i < c ^ 4) : fld (part c F d) i = fld F (c ^ 4 * d + i) := by
  show (F >>> (32 * (c ^ 4 * d)) % 4294967296 ^ (c ^ 4)) >>> (32 * i) % 4294967296 = F >>> (32 * (c ^ 4 * d + i)) % 4294967296
  rw [show (4294967296 : ℕ) = 2 ^ 32 by norm_num, ← pow_mul]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : j < 32
  · rw [show 32 * (c ^ 4 * d) + (32 * i + j) = 32 * (c ^ 4 * d + i) + j by ring]
    simp only [h, show 32 * i + j < 32 * c ^ 4 by omega, decide_true, Bool.true_and]
  · simp only [h, decide_false, Bool.false_and]

theorem ix_eq (d p q r s : ℕ) : ix c d p q r s = c ^ 4 * d + (c * (c * (c * p + q) + r) + s) := by
  show c * (c * (c * (c * d + p) + q) + r) + s = _
  ring
theorem ix_lt {p q r s : ℕ} (hp : p < c) (hq : q < c) (hr : r < c) (hs : s < c) : c * (c * (c * p + q) + r) + s < c ^ 4 := by
  have a : c * p + q + 1 ≤ c * c := by calc c * p + q + 1 ≤ c * p + c := by omega
                                          _ = c * (p + 1) := by ring
                                          _ ≤ c * c := Nat.mul_le_mul_left _ hp
  have b : c * (c * p + q) + r + 1 ≤ c * (c * c) := by calc c * (c * p + q) + r + 1 ≤ c * (c * p + q) + c := by omega
                                                          _ = c * (c * p + q + 1) := by ring
                                                          _ ≤ c * (c * c) := Nat.mul_le_mul_left _ a
  calc c * (c * (c * p + q) + r) + s < c * (c * (c * p + q) + r) + c := by omega
    _ = c * (c * (c * p + q) + r + 1) := by ring
    _ ≤ c * (c * (c * c)) := Nat.mul_le_mul_left _ b
    _ = c ^ 4 := by ring

/-! ### Around a vertex -/
variable {N : ℕ} {T : Atlas N} {κ : Fin N → ℕ} {F : ℕ}
/-- the letters of the vertices -/
def Letters (T : Atlas N) (c dg : ℕ) (κ : Fin N → ℕ) : Prop := ∀ v, κ v < c ∧ dgr dg (κ v) = (T.nbr v).card
/-- the share of a corner of `v` with four neighbours in a row -/
def gg (c F : ℕ) (κ : Fin N → ℕ) (v p q r s : Fin N) : ℕ := fld F (ix c (κ v) (κ p) (κ q) (κ r) (κ s))
/-- the corner of `x` in the tile at the dart `x u` -/
def cs (T : Atlas N) (c F : ℕ) (κ : Fin N → ℕ) (x u : Fin N) : ℕ := gg c F κ x (T.turn u x) u (T.turn x u) (T.turn x (T.turn x u))
/-- the shares around `v` -/
def pay (T : Atlas N) (c F : ℕ) (κ : Fin N → ℕ) (v : Fin N) : ℕ := ∑ u ∈ T.nbr v, cs T c F κ v u

theorem symOK_sound (h : symOK c F = true) {d p q r s : ℕ} (hd : d < c) (hp : p < c) (hq : q < c) (hr : r < c) (hs : s < c) : fld F (ix c d p q r s) = fld F (ix c d s r q p) :=
  Nat.eq_of_beq_eq_true (all_iff.mp (all_iff.mp (all_iff.mp (all_iff.mp (all_iff.mp h d hd) p hp) q hq) r hr) s hs)

theorem pay_forw (r : T.Regular) (k : Letters T c dg κ) (sy : symOK c F = true) (v : Fin N) :
    ∑ x ∈ T.nbr v, gg c F κ v x (T.turn x v) (T.turn (T.turn x v) v) (T.turn (T.turn (T.turn x v) v) v) = pay T c F κ v := by
  refine sum_bij' (fun x _ => T.turn (T.turn x v) v) (fun u _ => T.turn v (T.turn v u)) (fun x hx => (nb_l r (nb_l r hx).1).1) (fun u hu => (nb_r r (nb_r r hu).1).1)
    (fun x hx => by rw [(nb_l r (nb_l r hx).1).2, (nb_l r hx).2]) (fun u hu => by rw [(nb_r r (nb_r r hu).1).2, (nb_r r hu).2]) fun x hx => ?_
  unfold cs; rw [(nb_l r (nb_l r hx).1).2, (nb_l r hx).2]
  exact symOK_sound sy (k _).1 (k _).1 (k _).1 (k _).1 (k _).1

/-- the shares along the word from `u` on -/
theorem star_win (r : T.Regular) (k : Letters T c dg κ) {v u : Fin N} (ed : T.edge v u) {m : ℕ} (hm : (T.nbr v).card = m + 3) :
    win c (c ^ 3) (part c F (κ v)) (c * (c * κ (T.ringAt v u 0) + κ (T.ringAt v u 1)) + κ (T.ringAt v u 2)) (((List.range m).map fun i => κ (T.ringAt v u (3 + i))) ++
      [κ (T.ringAt v u 0), κ (T.ringAt v u 1), κ (T.ringAt v u 2)]) = ∑ x ∈ T.nbr v, gg c F κ v x (T.turn x v) (T.turn (T.turn x v) v) (T.turn (T.turn (T.turn x v) v) v) := by
  classical
  let a := fun i => κ (T.ringAt v u i)
  have ha : ∀ i, a i < c := fun i => (k _).1
  have per (i : ℕ) : a (3 + (m + i)) = a i := by
    show κ (T.ringAt v u _) = κ (T.ringAt v u i)
    rw [show 3 + (m + i) = i + (T.nbr v).card by omega, ringAt_add_card r ed]
  have z : (((List.range m).map fun i => a (3 + i)) ++ [a 0, a 1, a 2]) = (List.range (T.nbr v).card).map fun i => a (0 + 3 + i) := by
    rw [hm, List.range_add, List.map_append, List.map_map]
    refine congrArg₂ _ (List.map_congr_left fun i _ => by rw [Nat.zero_add]) ?_
    have q0 := per 0; have q1 := per 1; have q2 := per 2
    simp only [List.range_succ_eq_map, List.range_zero, List.map_nil, List.map_cons, Function.comp, Nat.zero_add]
    rw [q0, q1, q2]
  have G0 : ∀ i < (T.nbr v).card, fld (part c F (κ v)) (c * (c * (c * a (0 + i) + a (0 + i + 1)) + a (0 + i + 2)) + a (0 + i + 3)) =
      gg c F κ v (T.ringAt v u i) (T.turn (T.ringAt v u i) v) (T.turn (T.turn (T.ringAt v u i) v) v) (T.turn (T.turn (T.turn (T.ringAt v u i) v) v) v) := fun i _ => by
    rw [fld_part F (κ v) _ (ix_lt (ha _) (ha _) (ha _) (ha _)), ← ix_eq, ← ringAt_succ, ← ringAt_succ, ← ringAt_succ, Nat.zero_add]; rfl
  have K := win_range (part c F (κ v)) a ha (T.nbr v).card 0
  rw [sum_congr rfl fun i hi => G0 i (mem_range.mp hi)] at K
  rw [← ringAt_image r ed, sum_image (ringAt_injOn r ed), ← K, ← z]

theorem ring_split {v u : Fin N} {m : ℕ} (hm : (T.nbr v).card = m + 3) :
    (List.range (T.nbr v).card).map (fun i => κ (T.ringAt v u i)) = κ (T.ringAt v u 0) :: κ (T.ringAt v u 1) :: κ (T.ringAt v u 2) :: (List.range m).map fun i => κ (T.ringAt v u (3 + i)) := by
  rw [hm, List.range_succ_eq_map, List.range_succ_eq_map, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  refine congrArg _ (congrArg _ (congrArg _ (List.map_congr_left fun i _ => ?_)))
  simp only [Function.comp]; congr 2; omega

theorem let_word (k : Letters T c dg κ) {v u : Fin N} (h : ∀ i < (T.nbr v).card, key / 16 ^ i % 16 = 0 ∨ key / 16 ^ i % 16 = (T.word v u).getD ((T.nbr v).card - 1 - i) 0) :
    ∀ m j, j + m = (T.nbr v).card → Let dg key ((List.range m).map fun i => κ (T.ringAt v u (j + i)))
  | 0, _, _ => trivial
  | m + 1, j, e => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨?_, ?_⟩
    · rw [List.length_map, List.length_range, digit_eq]
      have a := h m (by omega)
      have b : (T.word v u).getD ((T.nbr v).card - 1 - m) 0 = dgr dg (κ (T.ringAt v u (j + 0))) := by
        have q : (T.nbr v).card - 1 - m = j := by omega
        rw [q, List.getD_eq_getElem?_getD]
        unfold Atlas.word
        rw [List.getElem?_map, List.getElem?_range (by omega), (k _).2]
        simp
      rwa [b] at a
    · have := let_word k h m (j + 1) (by omega)
      refine cast (congrArg _ (List.map_congr_left fun i _ => ?_)) this
      show _ = κ (T.ringAt v u (j + (i + 1))); congr 2; omega

/-- **The entry of a star** -/
theorem ent_ok (r : T.Regular) (k : Letters T c dg κ) {den price : ℕ} {V p2 : List ℤ} {v u : Fin N} (ed : T.edge v u)
    (fit : Fits c q (κ v :: (List.range (T.nbr v).card).map fun i => κ (T.ringAt v u i))) (h : entP den F V p2 c dg q key price = true)
    (K : Fit key (T.nbr v).card (T.word v u)) :
    den * price + (cst dg V p2 (κ v)).toNat ≤ ∑ x ∈ T.nbr v, gg c F κ v x (T.turn x v) (T.turn (T.turn x v) v) (T.turn (T.turn (T.turn x v) v) v) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (r.degree v)
  have D := let_word k K.2 (T.nbr v).card 0 (by omega)
  simp only [Nat.zero_add] at D
  rw [ring_split hm] at D fit
  unfold entP at h
  obtain ⟨h, F2⟩ := pick_ok h fit
  rw [force_eq, (k v).2] at h
  have top : Nat.beq (Nat.shiftRight key (Nat.mul 4 (T.nbr v).card)) (T.nbr v).card = true := by
    rw [Nat.beq_eq]
    show key >>> (4 * (T.nbr v).card) = _
    rw [Nat.shiftRight_eq_div_pow, pow_mul]; exact K.1
  simp only [top] at h
  rw [force_eq, force_eq, force_eq, force_eq] at h
  obtain ⟨h, F3⟩ := pickP_ok h F2 (by have := D.1; simp only [List.length_cons, List.length_map, List.length_range] at this; rwa [show Nat.sub (T.nbr v).card 1 = m + 1 + 1 from by show (T.nbr v).card - 1 = _; omega])
  rw [← star_win (dg := dg) r k ed hm]
  exact rest_ok h F3 (by rw [List.length_map, List.length_range]; show m = (T.nbr v).card - 3; omega) D.2

/-! ### The tiles -/
/-- the bounds of the tiles that the shares need; the letters are taken modulo `c` -/
def bnd (c F : ℕ) (p q r : ℕ × ℕ) : ℤ := 3221225472 - (fee c F (p.1 % c) (p.2 % c) (q.1 % c) (q.2 % c) (r.1 % c) (r.2 % c) : ℤ)

theorem fee_rot (c F x x' y y' z z' : ℕ) : fee c F x x' y y' z z' = fee c F y y' z z' x x' := by
  have : shr c F x x' y y' z z' = shr c F y y' z z' x x' := by
    show fld F (ix c x z' y z y') + (fld F (ix c y x' z x z') + fld F (ix c z y' x y x')) = fld F (ix c y x' z x z') + (fld F (ix c z y' x y x') + fld F (ix c x z' y z y'))
    omega
  unfold fee; rw [this]
theorem fee_swap (sy : symOK c F = true) {x x' y y' z z' : ℕ} (h1 : x < c) (h2 : x' < c) (h3 : y < c) (h4 : y' < c) (h5 : z < c) (h6 : z' < c) : fee c F x x' y y' z z' = fee c F z z' y y' x x' := by
  have : shr c F x x' y y' z z' = shr c F z z' y y' x x' := by
    show fld F (ix c x z' y z y') + (fld F (ix c y x' z x z') + fld F (ix c z y' x y x')) = fld F (ix c z x' y x y') + (fld F (ix c y z' x z x') + fld F (ix c x y' z y z'))
    rw [symOK_sound sy h1 h6 h3 h5 h4, symOK_sound sy h3 h2 h5 h1 h6, symOK_sound sy h5 h4 h1 h3 h2]; omega
  unfold fee; rw [this]

variable {c0 : ℝ} {n : ℕ} {l : List ℕ} {Tt : Tb} {A E : ℕ}
theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem tileAt_sound (g : Grid c0 n l) (h : Small n l) (t : TbOk n l Tt) {K x x' y y' z z' p : ℕ} (ok : tileAt Tt K A E c x x' y y' z z' p = true) :
    TileBound c0 (cof (wt A x + wt A y) (cE c E x y z z') (cO z z')) (cof (wt A y + wt A z) (cE c E y z x x') (cO x x')) (cof (wt A z + wt A x) (cE c E z x y y') (cO y y')) (K - (p : ℤ)) := by
  unfold tileAt at ok
  simp only [force_eq, sd_eq, and2_iff, nadd, nsub, nmul] at ok
  obtain ⟨hN, hp, hM, hl⟩ := ok
  have hN := Nat.le_of_ble_eq_true hN
  have hp := Nat.le_of_ble_eq_true hp
  have hM := Nat.le_of_ble_eq_true hM
  refine g _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ fun r hr i0 i1 i2 hi => ?_
  iterate 6 exact Int.natCast_nonneg _
  refine (face_nodes h t hN hM hl hr hi).trans (le_of_eq ?_)
  rw [Nat.cast_sub hp]; push_cast; ring
theorem tileRow_sound (g : Grid c0 n l) (h : Small n l) (t : TbOk n l Tt) {i j k : ℕ} (ok : tileRow Tt c A E F i j k = true) :
    TileBound c0 (cof (wt A (i / c) + wt A (j / c)) (cE c E (i / c) (j / c) (k / c) (k % c)) (cO (k / c) (k % c)))
      (cof (wt A (j / c) + wt A (k / c)) (cE c E (j / c) (k / c) (i / c) (i % c)) (cO (i / c) (i % c)))
      (cof (wt A (k / c) + wt A (i / c)) (cE c E (k / c) (i / c) (j / c) (j % c)) (cO (j / c) (j % c))) (3221225472 - (fee c F (i / c) (i % c) (j / c) (j % c) (k / c) (k % c) : ℤ)) := by
  unfold tileRow at ok
  rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq] at ok
  exact tileAt_sound g h t ok

/-- **The check of all tiles**: the hypothesis of `sum_colours` -/
theorem tileOK_sound (g : Grid c0 n l) (h : Small n l) (t : TbOk n l Tt) (sy : symOK c F = true) (ok : tileOK Tt c A E F = true) (p q r : ℕ × ℕ) (hp : p.1 < c ∧ p.2 < c) (hq : q.1 < c ∧ q.2 < c)
    (hr : r.1 < c ∧ r.2 < c) : ColTile c0 (colW c A E) (bnd c F) p q r := by
  have hc : 0 < c := by omega
  have m (x : ℕ) : x % c < c := Nat.mod_lt _ hc
  let code : ℕ × ℕ → ℕ := fun p => c * p.1 + p.2
  have lt (p : ℕ × ℕ) (hp : p.1 < c ∧ p.2 < c) : code p < c * c := by
    calc c * p.1 + p.2 < c * p.1 + c := by omega
      _ = c * (p.1 + 1) := by ring
      _ ≤ c * c := Nat.mul_le_mul_left _ hp.1
  have dv (p : ℕ × ℕ) (hp : p.1 < c ∧ p.2 < c) : code p / c = p.1 := by
    show (c * p.1 + p.2) / c = _
    rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hp.2, Nat.add_zero]
  have md (p : ℕ × ℕ) (hp : p.1 < c ∧ p.2 < c) : code p % c = p.2 := by
    show (c * p.1 + p.2) % c = _
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2]
  refine ColTile.of_sorted (colW_ok c A E) code (ok := fun p => p.1 < c ∧ p.2 < c) (fun p q r => ?_) (fun p q r => ?_) (fun p q r hp hq hr a b => ?_) p q r hp hq hr
  · unfold bnd; rw [fee_rot]
  · unfold bnd; rw [fee_swap sy (m _) (m _) (m _) (m _) (m _) (m _)]
  · have key := tileRow_sound g h t (rec_true (all_iff.mp (rec_true (all_iff.mp (all_iff.mp ok _ (lt p hp)) _ (lt q hq)) (Nat.ble_eq.mpr a)) _ (lt r hr)) (Nat.ble_eq.mpr b))
    rw [dv p hp, dv q hq, dv r hr, md p hp, md q hq, md r hr] at key
    have f (x y z : ℕ × ℕ) (hx : x.1 < c ∧ x.2 < c) (hy : y.1 < c ∧ y.2 < c) (hz : z.1 < c ∧ z.2 < c) : cof (wt A x.1 + wt A y.1) (cE c E x.1 y.1 z.1 z.2) (cO z.1 z.2) = (colW c A E).f x y z := by
      unfold cof ColW.f colW; simp only [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1, Nat.mod_eq_of_lt hz.1, Nat.mod_eq_of_lt hz.2, Prod.mk.injEq, and_true]; push_cast; ring
    have b' : bnd c F p q r = 3221225472 - (fee c F p.1 p.2 q.1 q.2 r.1 r.2 : ℤ) := by
      unfold bnd; rw [Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hp.2, Nat.mod_eq_of_lt hq.1, Nat.mod_eq_of_lt hq.2, Nat.mod_eq_of_lt hr.1, Nat.mod_eq_of_lt hr.2]
    rw [f p q r hp hq hr, f q r p hq hr hp, f r p q hr hp hq, ← b'] at key
    exact key

/-! ### All stars together -/
variable {τ : Equiv.Perm (Fin N)} {V p2 : List ℤ} {Y : Fin N → Tammes.V} {R g : Fin N → Fin N → ℝ}

theorem leI_iff {a b : ℤ} : FaceK.leI a b = true ↔ a ≤ b := by
  have : FaceK.leI a b = match b - a with | Int.ofNat _ => true | Int.negSucc _ => false := by
    show Int.rec (motive := fun _ => Bool) (fun _ => true) (fun _ => false) (b - a) = _
    cases b - a <;> rfl
  rw [this]
  cases k : b - a with
  | ofNat n => have := Int.natCast_nonneg n; rw [Int.ofNat_eq_natCast] at k; simp; omega
  | negSucc n => simp; omega

theorem angOK_sound (h : angOK A V c = true) (i : ℕ) (hi : i < c) : ((V.getD i 0 : ℤ) : ℝ) ≤ 2 * Real.pi * ((colW c A E).w i : ℝ) * 2 ^ 16 := by
  have a : V.getD i 0 * 10000000000 + ((4117748322926592 * wt A i : ℕ) : ℤ) ≤ 0 := leI_iff.mp (all_iff.mp h i hi)
  have a : ((V.getD i 0 * 10000000000 + ((4117748322926592 * wt A i : ℕ) : ℤ) : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := by exact_mod_cast a
  push_cast at a
  have b : (0 : ℝ) ≤ (wt A i : ℝ) := Nat.cast_nonneg _
  have d := mul_le_mul_of_nonneg_left pi_hi.le b
  show ((V.getD i 0 : ℤ) : ℝ) ≤ 2 * Real.pi * ((-(wt A (i % c) : ℤ) : ℤ) : ℝ) * 2 ^ 16
  rw [Nat.mod_eq_of_lt hi]
  push_cast
  linarith

/-- the slack of a vertex -/
def slk (T : Atlas N) (c dg F : ℕ) (V p2 : List ℤ) (κ : Fin N → ℕ) (v : Fin N) : ℤ := pay T c F κ v - cst dg V p2 (κ v)

/-- **The slacks of all vertices together** are at most the sum of the constants `p2` -/
theorem slk_sum (H : IsHull T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) (k : Letters T c dg κ) (tl : ∀ p q r : ℕ × ℕ, p.1 < c ∧ p.2 < c → q.1 < c ∧ q.2 < c → r.1 < c ∧ r.2 < c → ColTile c0 (colW c A E) (bnd c F) p q r)
    (an : angOK A V c = true) : ∑ v, slk T c dg F V p2 κ v ≤ ∑ v, p2.getD (κ v) 0 := by
  have r := H.sphere.toRegular
  have P := sum_colours_int r H.toMetric s h1 (colW_ok c A E) κ (ok := (· < c)) (fun v => (k v).1) (fun p q r a b d => tl p q r a b d) (V := fun i => V.getD i 0) fun i hi => angOK_sound an i hi
  -- one tile
  have f (x u : Fin N) (e : T.edge x u) : ((cs T c F κ x u : ℤ) + cs T c F κ u (T.turn x u) + cs T c F κ (T.turn x u) x) ≤ 6442450944 -
      2 * bnd c F (pairs T κ x u).1 (pairs T κ x u).2.1 (pairs T κ x u).2.2 := by
    have t := r.corner e
    have m (v) : κ v % c = κ v := Nat.mod_eq_of_lt (k v).1
    unfold bnd pairs
    simp only [m]
    have a : shr c F (κ x) (κ (T.turn (T.turn x u) u)) (κ u) (κ (T.turn x (T.turn x u))) (κ (T.turn x u)) (κ (T.turn u x)) = cs T c F κ x u + (cs T c F κ u (T.turn x u) + cs T c F κ (T.turn x u) x) := by
      unfold cs gg; rw [t.b.next, t.c.next]; rfl
    have b : fee c F (κ x) (κ (T.turn (T.turn x u) u)) (κ u) (κ (T.turn x (T.turn x u))) (κ (T.turn x u)) (κ (T.turn u x)) = (cs T c F κ x u + (cs T c F κ u (T.turn x u) + cs T c F κ (T.turn x u) x) + 1) / 2 := by
      rw [← a]; rfl
    rw [b]; omega
  have a1 : ∑ x, ∑ u ∈ T.nbr x, (cs T c F κ u (T.turn x u) : ℤ) = ∑ x, ∑ u ∈ T.nbr x, (cs T c F κ x u : ℤ) := Wide.sum_turn r fun x u => (cs T c F κ x u : ℤ)
  have a2 : ∑ x, ∑ u ∈ T.nbr x, (cs T c F κ (T.turn x u) x : ℤ) = ∑ x, ∑ u ∈ T.nbr x, (cs T c F κ x u : ℤ) := by
    rw [← a1, ← Wide.sum_turn r fun x u => (cs T c F κ u (T.turn x u) : ℤ)]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u hu => by rw [(r.corner (mem_nbr.mp hu)).b.next]
  have key := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun u (hu : u ∈ T.nbr x) => f x u (mem_nbr.mp hu)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at key
  rw [a1, a2] at key
  have b : ∑ x, ∑ u ∈ T.nbr x, (6442450944 : ℤ) = 3 * ∑ x, 2147483648 * ((T.nbr x).card : ℤ) := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [sum_const, nsmul_eq_mul]; ring
  rw [b] at key
  have k (v) : cst dg V p2 (κ v) = 2147483648 * ((T.nbr v).card : ℤ) - p2.getD (κ v) 0 - 2 * V.getD (κ v) 0 := by
    show ((dgr dg (κ v) * 2147483648 : ℕ) : ℤ) - (p2.getD (κ v) 0 + 2 * V.getD (κ v) 0) = _
    rw [(k v).2]; push_cast; ring
  have s : ∑ v, (pay T c F κ v : ℤ) = ∑ x, ∑ u ∈ T.nbr x, (cs T c F κ x u : ℤ) := by unfold pay; push_cast; rfl
  unfold slk
  simp only [k, sum_sub_distrib, ← mul_sum] at key P ⊢
  rw [s]
  linarith

theorem bud_eq (p2 : List ℤ) (q : ℕ) : ∀ c, bud p2 q c = ∑ i ∈ range c, (cnt q i : ℤ) * p2.getD i 0
  | 0 => rfl
  | c + 1 => by
    rw [sum_range_succ, ← bud_eq p2 q c]; rfl

/-! ### The quotient -/
/-- the letters of a star fit into the numbers of the quotient -/
theorem fits_quot (r : T.Regular) (m : AntiMap τ T) (inv : ∀ k, τ (τ k) = k) (dis : ∀ v, Disjoint (insert v (T.nbr v)) (insert (τ v) (T.nbr (τ v))))
    (k : Letters T c dg κ) (hq : ∀ i < c, (univ.filter fun v => (T.nbr v).card = dgr dg i).card = 2 * cnt q i) {v u : Fin N} (e : T.edge v u) :
    Fits c q (κ v :: (List.range (T.nbr v).card).map fun i => κ (T.ringAt v u i)) := by
  classical
  set L : List (Fin N) := v :: (List.range (T.nbr v).card).map (T.ringAt v u) with hL
  have eL : κ v :: (List.range (T.nbr v).card).map (fun i => κ (T.ringAt v u i)) = L.map κ := by rw [hL, List.map_cons, List.map_map]; rfl
  have nd : L.Nodup := by
    rw [hL, List.nodup_cons]
    refine ⟨fun h => ?_, List.Nodup.map_on (fun i hi j hj h => ringAt_injOn r e (by simpa using hi) (by simpa using hj) h) List.nodup_range⟩
    obtain ⟨i, -, hi⟩ := List.mem_map.mp h
    exact r.ne (ringAt_edge r e i) hi.symm
  have inS : ∀ x ∈ L, x ∈ insert v (T.nbr v) := fun x hx => by
    rw [hL, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact mem_insert_self _ _
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact mem_insert_of_mem (mem_nbr.mpr (ringAt_edge r e i))
  rw [eL]
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hd
    exact (k x).1
  · have a := hq d hd
    set S := (L.filter fun x => decide (κ x = d)).toFinset with hS
    have cS : (L.map κ).count d = S.card := by
      rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter, hS, List.toFinset_card_of_nodup (nd.filter _)]
      congr 1
    have mS : ∀ x ∈ S, x ∈ insert v (T.nbr v) ∧ (T.nbr x).card = dgr dg d := fun x hx => by
      have h := List.mem_filter.mp (List.mem_toFinset.mp hx)
      have h2 : κ x = d := by simpa using h.2
      exact ⟨inS x h.1, by rw [← h2, (k x).2]⟩
    have dj : Disjoint S (S.image τ) := disjoint_left.mpr fun x hx hy => by
      obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
      refine disjoint_left.mp (dis v) (mS _ hx).1 ?_
      have := (mS y hy').1
      rw [mem_insert] at this ⊢
      rcases this with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (mem_nbr.mpr (m.edge (mem_nbr.mp h)))
    have b : S.card + S.card ≤ (univ.filter fun v => (T.nbr v).card = dgr dg d).card := by
      calc S.card + S.card = S.card + (S.image τ).card := by rw [card_image_of_injective _ τ.injective]
        _ = (S ∪ S.image τ).card := (card_union_of_disjoint dj).symm
        _ ≤ _ := card_le_card fun x hx => by
          rcases mem_union.mp hx with h | h
          · exact mem_filter.mpr ⟨mem_univ _, (mS x h).2⟩
          · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
            exact mem_filter.mpr ⟨mem_univ _, by rw [m.degree inv]; exact (mS y hy).2⟩
    rw [cS]; omega

/-- antipodal vertices pay the same -/
theorem pay_anti (r : T.Regular) (m : AntiMap τ T) (inv : ∀ k, τ (τ k) = k) (k : Letters T c dg κ) (kt : ∀ v, κ (τ v) = κ v) (sy : symOK c F = true) (v : Fin N) : pay T c F κ (τ v) = pay T c F κ v := by
  unfold pay
  rw [m.sum_nbr inv]
  refine sum_bij' (fun u _ => T.turn u v) (fun u _ => T.turn v u) (fun u hu => (nb_l r hu).1) (fun u hu => (nb_r r hu).1) (fun u hu => (nb_l r hu).2) (fun u hu => (nb_r r hu).2) fun u hu => ?_
  have e := mem_nbr.mp hu
  have e' := mem_nbr.mp (nb_l r hu).1
  unfold cs
  rw [(nb_l r hu).2, m.turn e, m.turn_right inv r e, m.turn_right inv r e']
  unfold gg
  simp only [kt]
  exact symOK_sound sy (k _).1 (k _).1 (k _).1 (k _).1 (k _).1

/-- an invariant sum over all labels is even -/
theorem sum_even (inv : ∀ k, τ (τ k) = k) (ne : ∀ k, τ k ≠ k) (f : Fin N → ℕ) (h : ∀ k, f (τ k) = f k) : ∃ m, ∑ k, f k = 2 * m := by
  classical
  refine ⟨∑ k ∈ univ.filter fun k => k < τ k, f k, ?_⟩
  rw [← sum_filter_add_sum_filter_not univ (fun k => k < τ k), two_mul]
  congr 1
  refine sum_bij' (fun k _ => τ k) (fun k _ => τ k) (fun k hk => ?_) (fun k hk => ?_) (fun k _ => inv k) (fun k _ => inv k) fun k _ => (h k).symm
  · have a := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [inv]; exact lt_of_le_of_ne (not_lt.mp a) (ne k)⟩
  · have a := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [inv]; exact not_lt.mpr a.le⟩

theorem dgOK_sound {i j : ℕ} (h : dgOK c dg = true) (hi : i < c) (hj : j < c) (e : dgr dg i = dgr dg j) : i = j := by
  have a := all_iff.mp (and2_iff.mp (all_iff.mp h i hi)).2 j hj
  by_contra no
  have b : Nat.beq (dgr dg i) (dgr dg j) = true := by rw [Nat.beq_eq]; exact e
  have d : Nat.beq i j = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact no
  simp only [b, d] at a; cases a

/-- what the checks of a class say about a hull in this class -/
structure Prices (T : Atlas N) (τ : Equiv.Perm (Fin N)) (c dg q F : ℕ) (V p2 : List ℤ) (κ : Fin N → ℕ) : Prop where
  let' : Letters T c dg κ
  inv : ∀ v, slk T c dg F V p2 κ (τ v) = slk T c dg F V p2 κ v
  sum : ∑ v, slk T c dg F V p2 κ v ≤ 2 * bud p2 q c
  nonneg : ∀ v, 0 ≤ slk T c dg F V p2 κ v
  ent : ∀ den key price, entP den F V p2 c dg q key price = true → ∀ v u, T.edge v u → Fit key (T.nbr v).card (T.word v u) → ((den * price : ℕ) : ℤ) ≤ slk T c dg F V p2 κ v

theorem prices_of (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) (G : Grid c0 n l) (sm : Small n l) (t : TbOk n l Tt)
    (ok : clsOK Tt A E F V p2 c dg q = true) (cl : IsClass T c dg q) : ∃ κ, Prices T τ c dg q F V p2 κ := by
  classical
  unfold clsOK at ok
  simp only [and2_iff] at ok
  obtain ⟨od, oa, sy, ot, op⟩ := ok
  choose κ hκ using cl.1
  have k : Letters T c dg κ := fun v => ⟨(hκ v).1, (hκ v).2.symm⟩
  have r := H.reg
  have fit {v u} (e : T.edge v u) := fits_quot r H.map H.anti.inv (H.star_disjoint h0 h2) k cl.2 e
  have kt v : κ (τ v) = κ v := dgOK_sound od (k _).1 (k _).1 (by rw [(k _).2, (k _).2, H.degree])
  have lc : ∀ v, FaceK.leI 0 (cst dg V p2 (κ v)) = true := fun v => by
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by have := r.degree v; omega)
    exact (and2_iff.mp (pick_ok op (fit (mem_nbr.mp hu))).1).1
  have co v : ((cst dg V p2 (κ v)).toNat : ℤ) = cst dg V p2 (κ v) := Int.toNat_of_nonneg (leI_iff.mp (lc v))
  refine ⟨κ, k, fun v => ?_, ?_, fun v => ?_, fun den key price h v u e K => ?_⟩
  · unfold slk; rw [pay_anti r H.map H.anti.inv k kt sy, kt]
  · refine (slk_sum H.toIsHull s h1 k (tileOK_sound G sm t sy ot) oa).trans (le_of_eq ?_)
    have a := sum_fiberwise_of_maps_to (s := univ) (t := range c) (g := κ) (fun v _ => mem_range.mpr (k v).1) fun v => p2.getD (κ v) 0
    rw [← a, bud_eq, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have e : (univ.filter fun v => κ v = i) = univ.filter fun v => (T.nbr v).card = dgr dg i := filter_congr fun v _ => ⟨fun e => by rw [← e, (k v).2], fun e => dgOK_sound od (k v).1 (mem_range.mp hi) (by rw [(k v).2, e])⟩
    rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], sum_const, e, cl.2 i (mem_range.mp hi), nsmul_eq_mul]
    push_cast; ring
  · obtain ⟨u0, hu0⟩ := card_pos.mp (show 0 < (T.nbr v).card by have := r.degree v; omega)
    obtain ⟨u, hu, mn⟩ := exists_min_image (T.nbr v) κ ⟨u0, hu0⟩
    have e := mem_nbr.mp hu
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (r.degree v)
    have F1 := fit e
    rw [ring_split hm] at F1
    obtain ⟨h, F2⟩ := pick_ok op F1
    obtain ⟨-, h⟩ := and2_iff.mp h
    rw [force_eq, force_eq, force_eq] at h
    obtain ⟨h, F3⟩ := pick_ok h F2
    have low : ∀ i, κ (T.ringAt v u 0) ≤ κ (T.ringAt v u i) := fun i => mn _ (mem_nbr.mpr (ringAt_edge r e i))
    have F4 : Fits c ((q - 256 ^ κ v - 256 ^ κ (T.ringAt v u 0)) >>> (8 * κ (T.ringAt v u 0)) <<< (8 * κ (T.ringAt v u 0))) (κ (T.ringAt v u 1) :: κ (T.ringAt v u 2) :: (List.range m).map fun i => κ (T.ringAt v u (3 + i))) := by
      refine ⟨F3.lt, fun i hi => ?_⟩
      by_cases a : κ (T.ringAt v u 0) ≤ i
      · rw [cnt_low a]; exact F3.le i hi
      · rw [List.count_eq_zero_of_not_mem]
        · exact Nat.zero_le _
        · intro no
          simp only [List.mem_cons, List.mem_map] at no
          rcases no with rfl | rfl | ⟨j, -, rfl⟩ <;> exact a (low _)
    have D0 : ∀ l : List ℕ, Let dg 0 l := fun l => by
      induction l with
      | nil => trivial
      | cons d l ih => exact ⟨Or.inl (by rw [digit_eq]; simp), ih⟩
    have b : (cst dg V p2 (κ v)).toNat ≤ win c (c ^ 3) (part c F (κ v)) _ _ := rest_ok h F4 (by rw [List.length_map, List.length_range, (k v).2]; show m = (T.nbr v).card - 3; omega) (D0 _)
    rw [star_win (dg := dg) r k e hm, pay_forw r k sy] at b
    unfold slk; rw [← co v]
    have : ((cst dg V p2 (κ v)).toNat : ℤ) ≤ pay T c F κ v := by exact_mod_cast b
    linarith
  · have a := ent_ok r k e (fit e) h K
    rw [pay_forw r k sy] at a
    unfold slk; rw [← co v]
    have a : ((den * price + (cst dg V p2 (κ v)).toNat : ℕ) : ℤ) ≤ pay T c F κ v := by exact_mod_cast a
    push_cast at a ⊢; linarith

/-- **The prices of the search for one class of degrees.** -/
theorem Prices.dict {κ : Fin N → ℕ} (P : Prices T τ c dg q F V p2 κ) (inv : ∀ k, τ (τ k) = k) (ne : ∀ k, τ k ≠ k) {den B dict len : ℕ} (dc : dictOK den F V p2 c dg q dict len = true) (hb : bud p2 q c < den * (B + 1)) :
    DictP τ T dict B := by
  have co (v) : (((slk T c dg F V p2 κ v).toNat : ℕ) : ℤ) = slk T c dg F V p2 κ v := Int.toNat_of_nonneg (P.nonneg v)
  have sm : (∑ v, ((slk T c dg F V p2 κ v).toNat : ℤ)) ≤ 2 * bud p2 q c := (sum_congr rfl fun v _ => co v).trans_le P.sum
  have d0 : 0 < den := by
    rcases Nat.eq_zero_or_pos den with h | h
    · subst h
      have : (0 : ℤ) ≤ ∑ v, ((slk T c dg F V p2 κ v).toNat : ℤ) := sum_nonneg fun v _ => Int.natCast_nonneg _
      simp at hb; omega
    · exact h
  obtain ⟨dz, dc⟩ := and2_iff.mp dc
  have dz : dict >>> (64 * len) = 0 := Nat.eq_of_beq_eq_true dz
  have iv v : (slk T c dg F V p2 κ (τ v)).toNat / den = (slk T c dg F V p2 κ v).toNat / den := by rw [P.inv]
  refine ⟨fun v => (slk T c dg F V p2 κ v).toNat / den, iv, ?_, fun v u e i K => ?_⟩
  · obtain ⟨m, hm⟩ := sum_even inv ne (fun v => (slk T c dg F V p2 κ v).toNat / den) iv
    rw [hm]
    have a : (∑ v, (slk T c dg F V p2 κ v).toNat / den) * den ≤ ∑ v, (slk T c dg F V p2 κ v).toNat := by rw [sum_mul]; exact sum_le_sum fun v _ => Nat.div_mul_le_self _ _
    rw [hm] at a
    have a : ((2 * m * den : ℕ) : ℤ) ≤ ∑ v, ((slk T c dg F V p2 κ v).toNat : ℤ) := by exact_mod_cast a
    push_cast at a
    have : (m : ℤ) * den < (B + 1) * den := by linarith
    have : m < B + 1 := by
      have := lt_of_mul_lt_mul_right this (Int.natCast_nonneg _); omega
    omega
  · rw [Nat.le_div_iff_mul_le d0, Nat.mul_comm]
    by_cases hi : i < len
    · have a := all_iff.mp dc i hi
      rw [force_eq] at a
      have a : entP den F V p2 c dg q (Price.ent dict i % 2 ^ 40) (Price.ent dict i >>> 40) = true := a
      rw [Nat.shiftRight_eq_div_pow] at a
      have := P.ent _ _ _ a v u e K
      rw [← co] at this; exact_mod_cast this
    · have : Price.ent dict i = 0 := by
        show dict >>> (64 * i) % 18446744073709551616 = 0
        rw [show 64 * i = 64 * len + 64 * (i - len) by omega, Nat.shiftRight_add, dz]; simp
      rw [this]; simp

/-- **A class with a negative budget is empty.** -/
theorem Prices.empty {κ : Fin N → ℕ} (P : Prices T τ c dg q F V p2 κ) (hb : bud p2 q c < 0) : False := by
  have : (0 : ℤ) ≤ ∑ v, slk T c dg F V p2 κ v := sum_nonneg fun v _ => P.nonneg v
  have := P.sum
  omega

end Lines.Price
end
#print axioms Lines.Price.prices_of
#print axioms Lines.Price.Prices.dict
#print axioms Lines.Price.Prices.empty
