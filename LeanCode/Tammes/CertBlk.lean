import Tammes.CertBlkK
import Tammes.CertSign

/-! # Box certificates in blocks of levels: soundness of one face

`Good l d n L`: the blocks `L` contain all nodes of the table with the rows `l`. `face_ok`: an accepted face bounds the sum of the three sides at every node that counts (`KF`),
and the theorem `box_of_nodes4` makes a bound for all tiles out of it. -/

noncomputable section
namespace Tammes.CertK.Blk
open FaceK (force and2 nd)
open Grid (ndv4)

/-! ### Lanes of 36 bits -/
/-- the lanes `l`, first one lowest -/
def ofB (l : List ℕ) : ℕ := l.foldr (fun a s => a + 68719476736 * s) 0
@[simp] theorem ofB_nil : ofB [] = 0 := rfl
@[simp] theorem ofB_cons (a : ℕ) (l : List ℕ) : ofB (a :: l) = a + 68719476736 * ofB l := rfl
section
variable {ι : Type}
theorem ofB_add (l : List ι) (f g : ι → ℕ) : ofB (l.map f) + ofB (l.map g) = ofB (l.map fun x => f x + g x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ofB_cons, ← ih]; ring
theorem ofB_mul (c : ℕ) (l : List ι) (f : ι → ℕ) : c * ofB (l.map f) = ofB (l.map fun x => c * f x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ofB_cons, ← ih]; ring

/-- the bits of a lane -/
theorem bit_ofB : ∀ (l : List ℕ), (∀ a ∈ l, a < 68719476736) → ∀ i b, b < 36 → (ofB l).testBit (36 * i + b) = (l.getD i 0).testBit b
  | [], _, i, b, _ => by simp
  | a :: l, h, i, b, hb => by
    have ha : a < 2 ^ 36 := h a (List.mem_cons_self ..)
    have e : ofB (a :: l) = 2 ^ 36 * ofB l + a := by rw [ofB_cons, add_comm]; norm_num
    rw [e, Nat.testBit_two_pow_mul_add _ ha]
    cases i with
    | zero => simp [hb]
    | succ i =>
      rw [if_neg (by omega), show 36 * (i + 1) + b - 36 = 36 * i + b by omega, bit_ofB l (fun a h' => h a (List.mem_cons_of_mem _ h')) i b hb]
      simp
theorem bit35 {v : ℕ} (h : v < 68719476736) : v.testBit 35 = true ↔ 34359738368 ≤ v := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]; omega
theorem bit17 {v : ℕ} : v.testBit 17 = true ↔ 131072 ≤ v % 262144 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]; omega

/-- lane `i` of the list `J` -/
theorem lane {J : List ι} {f : ι → ℕ} (h : ∀ x ∈ J, f x < 68719476736) {i : ℕ} (hi : i < J.length) {b : ℕ} (hb : b < 36) :
    (ofB (J.map f)).testBit (36 * i + b) = (f J[i]).testBit b := by
  rw [bit_ofB _ (fun a ha => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact h x hx) i b hb]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
end

/-! ### The tables -/
/-- the packed tables of a side, `p` the place of a node on this side -/
structure SdOk (l d : List ℕ) (J : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ × ℕ → ℕ) (T : Sd) : Prop where
  AU : T.AU = ofB (J.map fun x => up 0 (l.getD x.1 0) (p x))
  AL : T.AL = ofB (J.map fun x => lw 1 (l.getD x.1 0) (p x))
  XU : T.XU = ofB (J.map fun x => up 2 (l.getD x.1 0) (p x))
  XL : T.XL = ofB (J.map fun x => lw 3 (l.getD x.1 0) (p x))
  NU : T.NU = ofB (J.map fun x => up 4 (l.getD x.1 0) (p x))
  QU : T.QU = ofB (J.map fun x => up 6 (l.getD x.1 0) (p x))
  QL : T.QL = ofB (J.map fun x => lw 7 (l.getD x.1 0) (p x))
  R : T.R = ofB (J.map fun x => rd (d.getD x.1 0) (p x))
/-- the nodes of the block `B` are `J` -/
structure BkOk (n : ℕ) (l d : List ℕ) (J : List (ℕ × ℕ × ℕ)) (B : Bk) : Prop where
  mem : ∀ x ∈ J, x.1 < l.length ∧ x.2.1 + x.2.2 < n
  a : SdOk l d J (fun x => x.2.1) B.a
  b : SdOk l d J (fun x => x.2.2) B.b
  c : SdOk l d J (fun x => n - 1 - x.2.1 - x.2.2) B.c
  one : B.one = ofB (J.map fun _ => 1)
  hi : B.hi = 34359738368 * B.one
  fu : B.fu = 34359869440 * B.one
/-- everything about a table with `m` parts that the certificates use -/
structure Good (c0 : ℝ) (m : ℕ) (l d : List ℕ) (L : List Bk) : Prop where
  cov : Grid.Cov c0 m l
  m0 : 0 < m
  sl : Small (m + 1) l
  len : d.length = l.length
  dil : Dil (m + 1) l d
  bk : ∀ k i j, k < l.length → i + j < m + 1 → ∃ B ∈ L, ∃ J, BkOk (m + 1) l d J B ∧ (k, i, j) ∈ J

/-! ### One side -/
/-- the coefficients of an edge in the direction `o` -/
def co (E o : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  (if bit E 2147483648 = true then (eW E : ℤ) else -(eW E : ℤ), (en E : ℤ), if bit E 8589934592 = true then (eq E : ℤ) else -(eq E : ℤ),
    if (Nat.beq o 1 = true ↔ bit E 4294967296 = true) then (eb E : ℤ) else -(eb E : ℤ))
/-- the value of a side at a node as it is stored -/
def sv (E o r i : ℕ) : ℕ :=
  eW E * (if bit E 2147483648 = true then up 0 r i else lw 1 r i) + eb E * (if (Nat.beq o 1 = true ↔ bit E 4294967296 = true) then up 2 r i else lw 3 r i)
    + en E * up 4 r i + eq E * (if bit E 8589934592 = true then up 6 r i else lw 7 r i)

theorem sel_eq (s : Bool) (P M : ℕ) : sel s P M = if s = true then P else M := by cases s <;> rfl
theorem tm_spec {α : Type} (c : ℕ) (t g : Sd → ℕ) (f : (Sd → ℕ) → α) : ∃ h : Sd → ℕ, tm c t g f = f h ∧ ∀ T, h T = g T + c * t T := by
  unfold tm
  cases e : Nat.beq c 0 with
  | false => exact ⟨fun k => g k + c * t k, rfl, fun _ => rfl⟩
  | true => obtain rfl : c = 0 := Nat.eq_of_beq_eq_true e
            exact ⟨g, rfl, fun T => by simp⟩
theorem side_spec {α : Type} (E o : ℕ) (f : (Sd → ℕ) → α) : ∃ h : Sd → ℕ, side E o f = f h ∧ ∀ T, h T =
    eW E * (if bit E 2147483648 = true then T.AU else T.AL) + eb E * (if (Nat.beq o 1 = true ↔ bit E 4294967296 = true) then T.XU else T.XL)
      + en E * T.NU + eq E * (if bit E 8589934592 = true then T.QU else T.QL) := by
  unfold side
  obtain ⟨h1, e1, k1⟩ := tm_spec (eb E) (fun k => Bool.rec (motive := fun _ => ℕ) (sel (bit E 4294967296) k.XL k.XU) (sel (bit E 4294967296) k.XU k.XL) (Nat.beq o 1))
    (fun k => Nat.mul (eW E) (sel (bit E 2147483648) k.AU k.AL)) (fun g => tm (en E) (fun k => k.NU) g fun g => tm (eq E) (fun k => sel (bit E 8589934592) k.QU k.QL) g f)
  obtain ⟨h2, e2, k2⟩ := tm_spec (en E) (fun k => k.NU) h1 fun g => tm (eq E) (fun k => sel (bit E 8589934592) k.QU k.QL) g f
  obtain ⟨h3, e3, k3⟩ := tm_spec (eq E) (fun k => sel (bit E 8589934592) k.QU k.QL) h2 f
  refine ⟨h3, by rw [e1, e2, e3], fun T => ?_⟩
  rw [k3, k2, k1]
  have x : (Bool.rec (motive := fun _ => ℕ) (sel (bit E 4294967296) T.XL T.XU) (sel (bit E 4294967296) T.XU T.XL) (Nat.beq o 1) : ℕ)
      = if (Nat.beq o 1 = true ↔ bit E 4294967296 = true) then T.XU else T.XL := by
    cases Nat.beq o 1 <;> cases bit E 4294967296 <;> rfl
  rw [x, sel_eq, sel_eq]; rfl

variable {c0 : ℝ} {m : ℕ} {l d : List ℕ}
theorem side_pack {J : List (ℕ × ℕ × ℕ)} {p : ℕ × ℕ × ℕ → ℕ} {T : Sd} (H : SdOk l d J p T) (E o : ℕ) :
    eW E * (if bit E 2147483648 = true then T.AU else T.AL) + eb E * (if (Nat.beq o 1 = true ↔ bit E 4294967296 = true) then T.XU else T.XL)
      + en E * T.NU + eq E * (if bit E 8589934592 = true then T.QU else T.QL) = ofB (J.map fun x => sv E o (l.getD x.1 0) (p x)) := by
  have i {c : Prop} [Decidable c] (f g : ℕ × ℕ × ℕ → ℕ) : (if c then ofB (J.map f) else ofB (J.map g)) = ofB (J.map fun x => if c then f x else g x) := by split_ifs <;> rfl
  rw [H.AU, H.AL, H.XU, H.XL, H.NU, H.QU, H.QL, i, i, i, ofB_mul, ofB_mul, ofB_mul, ofB_mul, ofB_add, ofB_add, ofB_add]
  rfl

/-- a stored value is the value of the side plus `2^18` times the sum of the absolute values -/
theorem sv_val {n : ℕ} (h : Small n l) {r i : ℕ} (hr : r ∈ l) (hi : i < n) (E o : ℕ) :
    ((sv E o r i : ℕ) : ℤ) = ndv4 r i (co E o) + 262144 * (ab E : ℕ) ∧ sv E o r i ≤ 524287 * ab E := by
  obtain ⟨u0, v0⟩ := up_eq h hr hi (c := 0) (by norm_num)
  obtain ⟨u1, v1⟩ := lw_eq h hr hi (c := 1) (by norm_num)
  obtain ⟨u2, v2⟩ := up_eq h hr hi (c := 2) (by norm_num)
  obtain ⟨u3, v3⟩ := lw_eq h hr hi (c := 3) (by norm_num)
  obtain ⟨u4, v4⟩ := up_eq h hr hi (c := 4) (by norm_num)
  obtain ⟨u6, v6⟩ := up_eq h hr hi (c := 6) (by norm_num)
  obtain ⟨u7, v7⟩ := lw_eq h hr hi (c := 7) (by norm_num)
  norm_num at u0 u1 u2 u3 u4 u6 u7
  have key (s : Prop) [Decidable s] (a : ℕ) (U L : ℕ) (u l : ℤ) (hU : (U : ℤ) = 262144 + u) (hL : (L : ℤ) = 262144 - l) :
      ((a * (if s then U else L) : ℕ) : ℤ) = (if 0 ≤ (if s then (a : ℤ) else -(a : ℤ)) then (if s then (a : ℤ) else -(a : ℤ)) * u else (if s then (a : ℤ) else -(a : ℤ)) * l) + 262144 * a := by
    have a0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
    by_cases c : s
    · rw [if_pos c, if_pos c, if_pos a0]; push_cast; rw [hU]; ring
    · rw [if_neg c, if_neg c]
      by_cases z : a = 0
      · subst z; simp
      · rw [if_neg (by omega)]; push_cast; rw [hL]; ring
  constructor
  · unfold sv ndv4 co ab
    push_cast [Nat.add_eq]
    have k0 := key (bit E 2147483648 = true) (eW E) _ _ _ _ u0 u1
    have k1 := key (Nat.beq o 1 = true ↔ bit E 4294967296 = true) (eb E) _ _ _ _ u2 u3
    have k2 := key (bit E 8589934592 = true) (eq E) _ _ _ _ u6 u7
    push_cast at k0 k1 k2
    rw [k0, k1, k2, u4, if_pos (Int.natCast_nonneg (en E))]
    ring
  · unfold sv ab
    have b {s : Prop} [Decidable s] {a U L : ℕ} (hU : U ≤ 524287) (hL : L ≤ 524287) : a * (if s then U else L) ≤ 524287 * a := by
      rw [mul_comm 524287]; exact Nat.mul_le_mul_left _ (by split_ifs <;> assumption)
    have b0 := b (s := bit E 2147483648 = true) (a := eW E) v0 v1
    have b1 := b (s := (Nat.beq o 1 = true ↔ bit E 4294967296 = true)) (a := eb E) v2 v3
    have b2 := b (s := bit E 8589934592 = true) (a := eq E) v6 v7
    have b3 : en E * up 4 r i ≤ 524287 * en E := by rw [mul_comm 524287]; exact Nat.mul_le_mul_left _ v4
    simp only [Nat.add_eq]
    omega

/-! ### The intervals -/
/-- the lane of an interval test -/
theorem fl_lane {f r i : ℕ} (hf : f < 16777216) (h1 : f % 4096 = 0 ∨ 64 * ((f % 4096 : ℕ) : ℤ) ≤ nd r i 7) (h2 : f / 4096 = 3072 ∨ nd r i 8 ≤ 64 * ((f / 4096 : ℕ) : ℤ)) :
    rd r i + cst f < 68719476736 ∧ (rd r i + cst f).testBit 17 = true ∧ (rd r i + cst f).testBit 35 = true := by
  have e : cst f = (131072 - f % 4096) + 262144 * (126977 + f / 4096) := rfl
  have e' : rd r i = min 4095 ((raw r i 7 - 274877906944) / 64) + 262144 * (4095 - min 3072 ((raw r i 8 + 63 - 274877906944) / 64)) := rfl
  rw [nd_raw] at h1 h2
  have a0 : f / 4096 < 4096 := by omega
  have a1 : f % 4096 < 4096 := by omega
  have l0 : f % 4096 ≤ min 4095 ((raw r i 7 - 274877906944) / 64) := by omega
  have l1 : min 3072 ((raw r i 8 + 63 - 274877906944) / 64) ≤ f / 4096 := by omega
  rw [e, e']
  have b0 : min 4095 ((raw r i 7 - 274877906944) / 64) ≤ 4095 := min_le_left _ _
  have b1 : min 3072 ((raw r i 8 + 63 - 274877906944) / 64) ≤ 3072 := min_le_left _ _
  generalize min 4095 ((raw r i 7 - 274877906944) / 64) = u at *
  generalize min 3072 ((raw r i 8 + 63 - 274877906944) / 64) = v at *
  generalize f % 4096 = lo at *
  generalize f / 4096 = hi at *
  have lt : u + 262144 * (4095 - v) + (131072 - lo + 262144 * (126977 + hi)) < 68719476736 := by omega
  refine ⟨lt, bit17.mpr (by omega), (bit35 lt).mpr (by omega)⟩

theorem mg {L : List ℕ} {k : ℕ} (h : k < L.length) : L.getD k 0 ∈ L := by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

/-- a node that counts is inside the interval -/
theorem kf_in {n : ℕ} (H : Dil n l d) {k i f : ℕ} (hk : k < l.length) (hi : i < n) (hf : f < 16777216) (K : KF l n k i f) :
    rd (d.getD k 0) i + cst f < 68719476736 ∧ (rd (d.getD k 0) i + cst f).testBit 17 = true ∧ (rd (d.getD k 0) i + cst f).testBit 35 = true := by
  obtain ⟨K1, K2⟩ := K
  refine fl_lane hf ?_ ?_
  · by_cases c : f % 4096 = 0
    · exact .inl c
    · obtain ⟨k', i', b1, b2, b3, b4, b5, b6, b7⟩ := K1 c
      have := (H.2 k hk i hi k' i' b1 b2 b3 b4 b5 b6).1
      right; push_cast at b7; omega
  · by_cases c : f / 4096 = 3072
    · exact .inl c
    · obtain ⟨k', i', b1, b2, b3, b4, b5, b6, b7⟩ := K2 c
      have := (H.2 k hk i hi k' i' b1 b2 b3 b4 b5 b6).2
      right; push_cast at b7; omega

/-- all lanes of an interval test are below `2 ^ 36`, whatever the interval -/
theorem fl_lt {f r i : ℕ} (hf : f < 16777216) : rd r i + cst f < 68719476736 := by
  have e : cst f = (131072 - f % 4096) + 262144 * (126977 + f / 4096) := rfl
  have e' : rd r i = min 4095 ((raw r i 7 - 274877906944) / 64) + 262144 * (4095 - min 3072 ((raw r i 8 + 63 - 274877906944) / 64)) := rfl
  have b0 : min 4095 ((raw r i 7 - 274877906944) / 64) ≤ 4095 := min_le_left _ _
  rw [e, e']; omega

/-- one more interval keeps the lane of a node inside -/
theorem an_bit {n : ℕ} {J : List (ℕ × ℕ × ℕ)} {p : ℕ × ℕ × ℕ → ℕ} {T : Sd} (S : SdOk l d J p T) (H : Dil n l d) {o f q : ℕ} (ho : o = ofB (J.map fun _ => 1)) (hf : f < 16777216)
    {t : ℕ} (ht : t < J.length) (hk : (J[t]).1 < l.length) (hi : p J[t] < n) (K : KF l n (J[t]).1 (p J[t]) f) {b : ℕ} (hb : b = 17 ∨ b = 35)
    (hq : q.testBit (36 * t + b) = true) : (an f o T.R q).testBit (36 * t + b) = true := by
  unfold an
  cases Nat.beq f 12582912 with
  | true => exact hq
  | false =>
    show (Nat.land q (fl f o T.R)).testBit _ = true
    have e : fl f o T.R = ofB (J.map fun x => rd (d.getD x.1 0) (p x) + cst f * 1) := by
      show T.R + cst f * o = _
      rw [S.R, ho, ofB_mul, ofB_add]
    have := kf_in H hk hi hf K
    rw [show Nat.land q (fl f o T.R) = q &&& fl f o T.R from rfl, Nat.testBit_and, hq, e, lane (fun x _ => by rw [mul_one]; exact fl_lt hf) ht (by omega), mul_one]
    rcases hb with rfl | rfl
    · rw [this.2.1]; rfl
    · rw [this.2.2]; rfl

variable {L : List Bk}
/-- the highest bit of the lane of a node that counts for the three sides -/
theorem ins_bit {n : ℕ} {J : List (ℕ × ℕ × ℕ)} {B : Bk} (S : BkOk n l d J B) (H : Dil n l d) {f0 f1 f2 : ℕ} (h0 : f0 < 16777216) (h1 : f1 < 16777216) (h2 : f2 < 16777216)
    {t : ℕ} (ht : t < J.length) (K0 : KF l n (J[t]).1 (J[t]).2.1 f0) (K1 : KF l n (J[t]).1 (J[t]).2.2 f1) (K2 : KF l n (J[t]).1 (n - 1 - (J[t]).2.1 - (J[t]).2.2) f2) :
    (ins f0 f1 f2 B).testBit (36 * t + 35) = true := by
  have me := S.mem _ (List.getElem_mem ht)
  have fu (b : ℕ) (hb : b = 17 ∨ b = 35) : B.fu.testBit (36 * t + b) = true := by
    rw [S.fu, S.one, ofB_mul, lane (fun x _ => by norm_num) ht (by omega)]
    rcases hb with rfl | rfl <;> decide
  have key (b : ℕ) (hb : b = 17 ∨ b = 35) : (an f0 B.one B.a.R (an f1 B.one B.b.R (an f2 B.one B.c.R B.fu))).testBit (36 * t + b) = true :=
    an_bit S.a H S.one h0 ht me.1 (by omega) K0 hb (an_bit S.b H S.one h1 ht me.1 (by omega) K1 hb
      (an_bit S.c H S.one h2 ht me.1 (by omega) K2 hb (fu b hb)))
  have hi : B.hi.testBit (36 * t + 35) = true := by
    rw [S.hi, S.one, ofB_mul, lane (fun x _ => by norm_num) ht (by omega)]; decide
  show ((an f0 B.one B.a.R (an f1 B.one B.b.R (an f2 B.one B.c.R B.fu)) &&& (an f0 B.one B.a.R (an f1 B.one B.b.R (an f2 B.one B.c.R B.fu))) <<< 18) &&& B.hi).testBit _ = true
  rw [Nat.testBit_and, Nat.testBit_and, hi, key 35 (.inr rfl), Nat.testBit_shiftLeft, show 36 * t + 35 - 18 = 36 * t + 17 by omega, key 17 (.inl rfl)]
  simp

/-- all blocks pass -/
theorem loop_spec {g : Bk → ℕ} {D f0 f1 f2 : ℕ} : ∀ {L : List Bk}, loop g D f0 f1 f2 L = true → ∀ B ∈ L, (g B + D * B.one) &&& ins f0 f1 f2 B = 0
  | [], _, B, h => by simp at h
  | k :: L, h, B, hB => by
    have h : (Bool.rec (motive := fun _ => Bool) (and2 (Nat.beq (Nat.land (Nat.add (g k) (Nat.mul D k.one)) (ins f0 f1 f2 k)) 0) (loop g D f0 f1 f2 L)) (loop g D f0 f1 f2 L)
      (Nat.beq (ins f0 f1 f2 k) 0) : Bool) = true := h
    rcases List.mem_cons.mp hB with rfl | hB
    · cases e : Nat.beq (ins f0 f1 f2 B) 0 with
      | true => rw [Nat.eq_of_beq_eq_true e]; exact Nat.and_zero _
      | false => rw [e] at h; exact Nat.eq_of_beq_eq_true (and2_iff.mp h).1
    · refine loop_spec ?_ B hB
      cases e : Nat.beq (ins f0 f1 f2 k) 0 with
      | true => rw [e] at h; exact h
      | false => rw [e] at h; exact (and2_iff.mp h).2

/-- **One face**: the bound at the nodes -/
theorem face_ok (H : Good c0 m l d L) {E0 o0 E1 o1 E2 o2 M f0 f1 f2 : ℕ} (h0 : f0 < 16777216) (h1 : f1 < 16777216) (h2 : f2 < 16777216)
    (h : face L E0 o0 E1 o1 E2 o2 M f0 f1 f2 = true) : BoxBound c0 f0 f1 f2 (co E0 o0) (co E1 o1) (co E2 o2) ((M : ℤ) - 17179869184) := by
  refine box_of_nodes4 H.cov H.m0 fun k hk i0 i1 i2 hi K0 K1 K2 => ?_
  unfold face at h
  simp only [fast_force, and2_iff] at h
  obtain ⟨a, b, h⟩ := h
  have a : ab E0 + (ab E1 + ab E2) ≤ 65535 := Nat.le_of_ble_eq_true a
  have b : 17179869184 ≤ M + 262144 * (ab E0 + (ab E1 + ab E2)) := Nat.le_of_ble_eq_true b
  obtain ⟨g0, e0, k0⟩ := side_spec E0 o0 fun g0 => side E1 o1 fun g1 => side E2 o2 fun g2 =>
    loop (fun k => Nat.add (g0 k.a) (Nat.add (g1 k.b) (g2 k.c))) (Nat.sub 51539607551 (Nat.add M (Nat.mul 262144 (Nat.add (ab E0) (Nat.add (ab E1) (ab E2)))))) f0 f1 f2 L
  obtain ⟨g1, e1, k1⟩ := side_spec E1 o1 fun g1 => side E2 o2 fun g2 =>
    loop (fun k => Nat.add (g0 k.a) (Nat.add (g1 k.b) (g2 k.c))) (Nat.sub 51539607551 (Nat.add M (Nat.mul 262144 (Nat.add (ab E0) (Nat.add (ab E1) (ab E2)))))) f0 f1 f2 L
  obtain ⟨g2, e2, k2⟩ := side_spec E2 o2 fun g2 =>
    loop (fun k => Nat.add (g0 k.a) (Nat.add (g1 k.b) (g2 k.c))) (Nat.sub 51539607551 (Nat.add M (Nat.mul 262144 (Nat.add (ab E0) (Nat.add (ab E1) (ab E2)))))) f0 f1 f2 L
  rw [e0, e1, e2] at h
  obtain ⟨B, hB, J, S, me⟩ := H.bk k i0 i1 hk (by omega)
  have z : (g0 B.a + (g1 B.b + g2 B.c) + (51539607551 - (M + 262144 * (ab E0 + (ab E1 + ab E2)))) * B.one) &&& ins f0 f1 f2 B = 0 := loop_spec h B hB
  obtain ⟨t, ht, et⟩ := List.getElem_of_mem me
  have i2e : m + 1 - 1 - i0 - i1 = i2 := by omega
  have bt := ins_bit S H.dil h0 h1 h2 ht (by rw [et]; exact K0) (by rw [et]; exact K1) (by rw [et]; simp only; rw [i2e]; exact K2)
  rw [k0, k1, k2, side_pack S.a, side_pack S.b, side_pack S.c, S.one, ofB_mul, ofB_add, ofB_add, ofB_add] at z
  have r := mg hk
  have v0 := sv_val H.sl r (show i0 < m + 1 by omega) E0 o0
  have v1 := sv_val H.sl r (show i1 < m + 1 by omega) E1 o1
  have v2 := sv_val H.sl r (show i2 < m + 1 by omega) E2 o2
  have lt : ∀ x ∈ J, sv E0 o0 (l.getD x.1 0) x.2.1 + (sv E1 o1 (l.getD x.1 0) x.2.2 + sv E2 o2 (l.getD x.1 0) (m + 1 - 1 - x.2.1 - x.2.2))
      + (51539607551 - (M + 262144 * (ab E0 + (ab E1 + ab E2)))) * 1 < 68719476736 := fun x hx => by
    obtain ⟨q1, q2⟩ := S.mem x hx
    have u0 := (sv_val H.sl (mg q1) (show x.2.1 < m + 1 by omega) E0 o0).2
    have u1 := (sv_val H.sl (mg q1) (show x.2.2 < m + 1 by omega) E1 o1).2
    have u2 := (sv_val H.sl (mg q1) (show m + 1 - 1 - x.2.1 - x.2.2 < m + 1 by omega) E2 o2).2
    omega
  have bz := congrArg (fun a => a.testBit (36 * t + 35)) z
  simp only [Nat.testBit_and, bt, Bool.and_true, Nat.zero_testBit] at bz
  rw [lane lt ht (by omega)] at bz
  have l0 := lt _ (List.getElem_mem ht)
  rw [et] at bz l0
  simp only [i2e] at bz l0
  have nb : ¬ 34359738368 ≤ _ := fun c => by rw [(bit35 l0).mpr c] at bz; exact absurd bz (by decide)
  have w0 := v0.1; have w1 := v1.1; have w2 := v2.1
  omega
end Tammes.CertK.Blk
