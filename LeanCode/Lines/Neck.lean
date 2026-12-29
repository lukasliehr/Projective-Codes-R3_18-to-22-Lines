import Lines.NeckK
import Lines.SatCover

/-! # The stars of the lines of degree `r` are in a list

`star`: soundness of the test `neckOK` (Lines/NeckK.lean): in a triangulation whose degrees are one of the lists `qs`, the star of EVERY line of degree `r`, read from any neighbour, is one of the stars `R`, up to
rotation and reflection. Only counting: the letters of a star are degrees of the list, each one at most as often as the list allows. `cover`, `coverG`: the hypothesis `cov` of `DvR.searchFree` (Lines/FamMix.lean) for
the families `InF`, `InG`; `every`, `everyG`: the same for all lines of degree `r`. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Count.Neck
open Tammes Hull27 Hull27.Atlas Lines.Gen Lines.Price
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c dg q r : ℕ}

theorem sel (b : Bool) (x y : ℕ) : (Bool.rec x y b : ℕ) = if b = true then y else x := by cases b <;> rfl
theorem forceN {α : Type} (e : ℕ) (f : ℕ → α) : Tammes.FaceK.force e f = f e := by cases e <;> rfl
theorem and2T {x y : Bool} : Tammes.FaceK.and2 x y = true ↔ x = true ∧ y = true := by cases x <;> cases y <;> simp [Tammes.FaceK.and2]
/-! ### The tables -/
theorem bits_ok {f : ℕ → Bool} : ∀ {qs : List ℕ} {t : ℕ}, qs[t]? = some q → f q = true → (bits f qs).testBit t = true
  | [], t, h, _ => by simp at h
  | a :: qs, 0, h, e => by
    have : a = q := by simpa using h
    subst this
    show (Bool.rec 0 1 (f a) + 2 * bits f qs : ℕ).testBit 0 = true
    rw [e, Nat.testBit_zero]; simp
  | a :: qs, t + 1, h, e => by
    have ih := bits_ok (qs := qs) (t := t) (by simpa using h) e
    show (Bool.rec 0 1 (f a) + 2 * bits f qs : ℕ).testBit (t + 1) = true
    rw [Nat.testBit_succ, show (Bool.rec 0 1 (f a) + 2 * bits f qs : ℕ) / 2 = bits f qs by cases f a <;> simp <;> omega]
    exact ih
theorem tab_ok {L i t k : ℕ} {qs : List ℕ} (hq : qs[t]? = some q) (h : k + (if dgr dg i = r then 1 else 0) < cnt q i) : ∀ {m : ℕ}, k < m → (tab r dg L qs i m).testBit (L * k + t) = true
  | 0, l => absurd l (Nat.not_lt_zero _)
  | m + 1, l => by
    show (tab r dg L qs i m ||| bits (fun q => Nat.blt (m + (Bool.rec 0 1 (Nat.beq (dgr dg i) r))) (cnt q i)) qs <<< (L * m)).testBit (L * k + t) = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l | rfl
    · exact Or.inl (tab_ok hq h l)
    · right
      rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, bits_ok hq, Bool.and_true, decide_eq_true_eq]
      · omega
      · rw [Nat.blt_eq, sel]; simp only [Nat.beq_eq]
        exact h

/-- the lists of the letters `l` allow the word `w`, in the list number `t` -/
def Good (L t : ℕ) (l : List (ℕ × ℕ)) (w : List ℕ) : Prop := (∀ a ∈ w, ∃ p ∈ l, p.1 = a) ∧ ∀ p ∈ l, ∀ k < w.count p.1, p.2.testBit (L * k + t) = true

theorem lets_mem {L : ℕ} {qs : List ℕ} : ∀ {c : ℕ} {l : List (ℕ × ℕ)} {p : ℕ × ℕ}, p ∈ lets r dg L qs c l ↔ (∃ i < c, p = (dgr dg i, tab r dg L qs i r)) ∨ p ∈ l
  | 0, l, p => by show p ∈ l ↔ _; simp
  | c + 1, l, p => by
    show p ∈ Tammes.FaceK.force (dgr dg c) (fun a => Tammes.FaceK.force (tab r dg L qs c r) fun t => lets r dg L qs c ((a, t) :: l)) ↔ _
    rw [forceN, forceN, lets_mem, List.mem_cons]
    constructor
    · rintro (⟨i, hi, e⟩ | e | e)
      · exact Or.inl ⟨i, by omega, e⟩
      · exact Or.inl ⟨c, by omega, e⟩
      · exact Or.inr e
    · rintro (⟨i, hi, e⟩ | e)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact Or.inl ⟨i, h, e⟩
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)

theorem good_start {L t : ℕ} {qs : List ℕ} (hq : qs[t]? = some q) {w : List ℕ} (hl : w.length = r) (a : Lett c dg w) (f : Fit' c dg q (r :: w)) : Good L t (lets r dg L qs c []) w := by
  refine ⟨fun x hx => ?_, fun p hp k hk => ?_⟩
  · obtain ⟨i, hi, e⟩ := a x hx
    exact ⟨_, lets_mem.mpr (Or.inl ⟨i, hi, rfl⟩), e.symm⟩
  · rcases lets_mem.mp hp with ⟨i, hi, rfl⟩ | h
    · refine tab_ok hq ?_ (hk.trans_le ((List.count_le_length).trans hl.le))
      have := f i hi
      rw [List.count_cons] at this
      have e : (if (r == dgr dg i) = true then 1 else 0) = if dgr dg i = r then 1 else 0 := if_congr (by rw [beq_iff_eq]; exact eq_comm) rfl rfl
      rw [e] at this
      simp only at hk
      omega
    · simp at h

theorem back_mem : ∀ {p s : List (ℕ × ℕ)} {y : ℕ × ℕ}, y ∈ back p s ↔ y ∈ p ∨ y ∈ s
  | [], s, y => by show y ∈ s ↔ _; simp
  | x :: p, s, y => by
    show y ∈ back p (x :: s) ↔ _
    rw [back_mem, List.mem_cons, List.mem_cons]; tauto

theorem good_next {L t : ℕ} {p l : List (ℕ × ℕ)} {x : ℕ × ℕ} {w : List ℕ} (g : Good L t (back p (x :: l)) (x.1 :: w)) : Good L t (back p ((x.1, x.2 >>> L) :: l)) w := by
  obtain ⟨g1, g2⟩ := g
  refine ⟨fun a ha => ?_, fun y hy k hk => ?_⟩
  · obtain ⟨y, hy, e⟩ := g1 a (List.mem_cons_of_mem _ ha)
    rw [back_mem, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · exact ⟨y, back_mem.mpr (Or.inl hy), e⟩
    · exact ⟨_, back_mem.mpr (Or.inr (List.mem_cons_self ..)), e⟩
    · exact ⟨y, back_mem.mpr (Or.inr (List.mem_cons_of_mem _ hy)), e⟩
  · rw [back_mem, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · exact g2 y (back_mem.mpr (Or.inl hy)) k (hk.trans_le List.count_le_count_cons)
    · have := g2 x (back_mem.mpr (Or.inr (List.mem_cons_self ..))) (k + 1) (by rw [List.count_cons_self]; exact Nat.succ_lt_succ hk)
      rw [Nat.testBit_shiftRight, show L + (L * k + t) = L * (k + 1) + t by ring]; exact this
    · exact g2 y (back_mem.mpr (Or.inr (List.mem_cons_of_mem _ hy))) k (hk.trans_le List.count_le_count_cons)

/-! ### The walk -/
/-- the word, if it is in the window from `lo` to `hi`, is one of the stars, or a rotation of it or of its reflection is smaller -/
def Found (lo hi : ℕ) (R : List ℕ) (M : ℕ) (w : List ℕ) : Prop := lo ≤ val w → val w < hi → (∃ j < M, wd R j = val w) ∨ ∃ k, val (w.rotate k) < val w ∨ val (w.reverse.rotate k) < val w

theorem val_split (x y : List ℕ) (hy : ∀ a ∈ y, a < 16) : val (x ++ y) / 16 ^ y.length = val x ∧ val (x ++ y) % 16 ^ y.length = val y := by
  have h := val_lt hy
  have pos : 0 < 16 ^ y.length := by positivity
  rw [val_append]
  exact ⟨by rw [Nat.mul_add_div pos, Nat.div_eq_of_lt h, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
theorem cut_step (w n h p : ℕ) : cutK w (n + 1) h p = (Nat.blt (w % (p / 16)) (h / 16) || cutK w n (h / 16) (p / 16)) := by
  show Tammes.FaceK.force (h / 16) (fun h => Tammes.FaceK.force (p / 16) fun p => orB (Nat.blt (w % p) h) (cutK w n h p)) = _
  rw [forceB, forceB, orB_eq]
theorem cut_zero (w : ℕ) : ∀ n p, cutK w n 0 p = false
  | 0, _ => rfl
  | n + 1, p => by
    rw [cut_step, Nat.zero_div, cut_zero w n, Bool.or_false, Bool.eq_false_iff]
    exact fun e => absurd (Nat.blt_eq.mp e) (Nat.not_lt_zero _)
theorem cut_ok {u : List ℕ} (h : ∀ a ∈ u, a < 16) : ∀ n s, s ≤ u.length → cutK (val u) n (val (u.take (u.length - s))) (16 ^ (u.length - s)) = true → ∃ i ≤ u.length, val (u.drop i) < val (u.take (u.length - i))
  | 0, _, _, e => by simp [cutK] at e
  | n + 1, s, hs, e => by
    rcases Nat.eq_or_lt_of_le hs with z | z
    · rw [z, Nat.sub_self, List.take_zero, show val [] = 0 by simp [Gen.val], cut_zero] at e
      simp at e
    · rw [cut_step, Bool.or_eq_true, Nat.blt_eq] at e
      obtain ⟨k, hk⟩ : ∃ k, u.length - s = k + 1 := ⟨u.length - s - 1, by omega⟩
      have ek : u.length - (s + 1) = k := by omega
      have e1 : val (u.take (k + 1)) / 16 = val (u.take k) := by
        have kl : k < u.length := by omega
        have e : u.take (k + 1) = u.take k ++ [u[k]] := by simp
        have a := (val_split (u.take k) [u[k]] (by simpa using h _ (List.getElem_mem kl))).1
        rw [List.length_singleton, pow_one] at a
        rw [e]; exact a
      rw [hk, e1, pow_succ, Nat.mul_div_cancel _ (by norm_num : 0 < 16)] at e
      rcases e with e | e
      · refine ⟨s + 1, z, ?_⟩
        rw [ek]
        have := (val_split (u.take (s + 1)) (u.drop (s + 1)) fun a ha => h a (List.mem_of_mem_drop ha)).2
        rw [List.take_append_drop, List.length_drop, ek] at this
        rwa [this] at e
      · exact cut_ok h n (s + 1) z (by rw [ek]; exact e)

/-- an end of the beginning `u` is less than its beginning: a rotation is smaller -/
theorem cut_found {lo hh : ℕ} {R : List ℕ} {M : ℕ} {u w : List ℕ} (hw : ∀ x ∈ u ++ w, x < 16) {i : ℕ} (hi : i ≤ u.length) (h : val (u.drop i) < val (u.take (u.length - i))) : Found lo hh R M (u ++ w) := by
  refine fun _ _ => Or.inr ⟨i, Or.inl ?_⟩
  rw [List.rotate_eq_drop_append_take (by rw [List.length_append]; omega), List.drop_append_of_le_length hi, List.take_append_of_le_length hi, List.append_assoc, val_append]
  have e : u ++ w = u.take (u.length - i) ++ (u.drop (u.length - i) ++ w) := by rw [← List.append_assoc, List.take_append_drop]
  rw [e, val_append (u.take (u.length - i))]
  have l : (w ++ u.take i).length = (u.drop (u.length - i) ++ w).length := by simp only [List.length_append, List.length_take, List.length_drop]; omega
  have b : val (w ++ u.take i) < 16 ^ (w ++ u.take i).length := val_lt fun x hx => hw x (by
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_right _ hx
    · exact List.mem_append_left _ (List.mem_of_mem_take hx))
  rw [← l]
  have : 16 ^ (w ++ u.take i).length * (val (u.drop i) + 1) ≤ 16 ^ (w ++ u.take i).length * val (u.take (u.length - i)) := Nat.mul_le_mul_left _ h
  rw [mul_add] at this
  omega

theorem leaf_ok {lo hi : ℕ} {R : List ℕ} {M j : ℕ} {w : List ℕ} (h : ∀ a ∈ w, a < 16) (hw : w ≠ []) (e : leafN M R (16 ^ (w.length - 1)) w.length (val w) (val w.reverse) j ≤ M) : j ≤ M ∧ Found lo hi R M w := by
  unfold leafN at e
  rw [sel, sel] at e
  split_ifs at e with a b
  · have e : j + 1 ≤ M := e
    exact ⟨by omega, fun _ _ => Or.inl ⟨j, by omega, Nat.eq_of_beq_eq_true a⟩⟩
  · obtain ⟨k, -, l⟩ := less_ok h hw w.length 0 (by simpa using b)
    exact ⟨e, fun _ _ => Or.inr ⟨k, l⟩⟩
  · exact absurd e (by show ¬ M + 1 ≤ M; omega)

variable {lo hh L M t : ℕ} {R : List ℕ}
/-- what a step of the walk needs from the step after it -/
def Step (lo hh L : ℕ) (R : List ℕ) (M t n : ℕ) (u : List ℕ) (k : ℕ → ℕ → ℕ → List (ℕ × ℕ) → ℕ → ℕ) : Prop :=
  ∀ (A a : ℕ) (l : List (ℕ × ℕ)) (j : ℕ), (∀ x ∈ l, x.1 < 16) → a < 16 → k A (val (u ++ [a])) (val (u ++ [a]).reverse) l j ≤ M →
    j ≤ M ∧ ∀ w, w.length = n → (∀ x ∈ w, x < 16) → A.testBit t = true → Good L t l w → Found lo hh R M (u ++ [a] ++ w)

theorem orB_true {x y : Bool} : Lines.Gen.orB x y = true ↔ x = true ∨ y = true := by cases x <;> cases y <;> simp [Lines.Gen.orB]
theorem out_ok {n : ℕ} {u w : List ℕ} (h : outK lo hh (16 ^ n) (val u) = true) (hw : w.length = n) (lt : ∀ x ∈ w, x < 16) : ¬ (lo ≤ val (u ++ w) ∧ val (u ++ w) < hh) := by
  have a : val (u ++ w) = 16 ^ n * val u + val w := by rw [val_append, hw]
  have b : val w < 16 ^ n := hw ▸ val_lt lt
  rw [outK, orB_true] at h
  rintro ⟨c, d⟩
  rcases h with h | h
  · have h : hh ≤ val u * 16 ^ n := Nat.le_of_ble_eq_true h
    rw [mul_comm] at h; omega
  · have h : (val u + 1) * 16 ^ n ≤ lo := Nat.le_of_ble_eq_true h
    rw [add_mul, one_mul, mul_comm] at h; omega
theorem row_ok {n m A : ℕ} {u : List ℕ} {k : ℕ → ℕ → ℕ → List (ℕ × ℕ) → ℕ → ℕ} (hu : ∀ x ∈ u, x < 16) (K : Step lo hh L R M t n u k) :
    ∀ (l p : List (ℕ × ℕ)) (j : ℕ), (∀ x ∈ l, x.1 < 16) → (∀ x ∈ p, x.1 < 16) → row L lo hh (16 ^ n) m A (val u) (val u.reverse) (16 ^ u.length) (16 ^ (u.length + 1)) k l p j ≤ M →
      j ≤ M ∧ ∀ x ∈ l, ∀ w, w.length = n → (∀ y ∈ x.1 :: w, y < 16) → A.testBit t = true → Good L t (back p l) (x.1 :: w) → Found lo hh R M (u ++ x.1 :: w)
  | [], p, j, _, _, h => ⟨h, by simp⟩
  | x :: l, p, j, hl, hp, h => by
    have h : (Tammes.FaceK.force (A &&& x.2) fun B => Bool.rec (Tammes.FaceK.force (16 * val u + x.1) fun w' => Bool.rec (Tammes.FaceK.force (x.1 * 16 ^ u.length + val u.reverse) fun v' => Tammes.FaceK.force (x.2 >>> L) fun t =>
        Tammes.FaceK.force (k B w' v' (back p ((x.1, t) :: l)) j) fun j => row L lo hh (16 ^ n) m A (val u) (val u.reverse) (16 ^ u.length) (16 ^ (u.length + 1)) k l (x :: p) j)
        (row L lo hh (16 ^ n) m A (val u) (val u.reverse) (16 ^ u.length) (16 ^ (u.length + 1)) k l (x :: p) j) (Lines.Gen.orB (outK lo hh (16 ^ n) w') (cutK w' m w' (16 ^ (u.length + 1)))))
        (row L lo hh (16 ^ n) m A (val u) (val u.reverse) (16 ^ u.length) (16 ^ (u.length + 1)) k l (x :: p) j) (Nat.beq B 0) : ℕ) ≤ M := h
    simp only [forceN] at h
    rw [sel, sel] at h
    have hx := hl x (List.mem_cons_self ..)
    have hl' : ∀ y ∈ l, y.1 < 16 := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have e1 : 16 * val u + x.1 = val (u ++ [x.1]) := by rw [val_append, val_single]; simp
    have hu' : ∀ y ∈ u ++ [x.1], y < 16 := fun y hy => (List.mem_append.mp hy).elim (hu y) fun hy => by rw [List.mem_singleton.mp hy]; exact hx
    -- the other letters
    have other : ∀ {j'}, row L lo hh (16 ^ n) m A (val u) (val u.reverse) (16 ^ u.length) (16 ^ (u.length + 1)) k l (x :: p) j' ≤ M → j' ≤ M ∧ ∀ y ∈ l, ∀ w, w.length = n → (∀ z ∈ y.1 :: w, z < 16) → A.testBit t = true →
        Good L t (back p (x :: l)) (y.1 :: w) → Found lo hh R M (u ++ y.1 :: w) := fun {j'} h => row_ok hu K l (x :: p) j' hl' (fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ hx) (hp y)) h
    split_ifs at h with h1 h2
    · obtain ⟨a, b⟩ := other h
      refine ⟨a, fun y hy w hw lt hA g => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exfalso
        have h1 := Nat.eq_of_beq_eq_true h1
        have := g.2 y (back_mem.mpr (Or.inr (List.mem_cons_self ..))) 0 (by rw [List.count_cons_self]; omega)
        rw [mul_zero, zero_add] at this
        have z : (A &&& y.2).testBit t = true := by rw [Nat.testBit_and, hA, this]; rfl
        rw [h1] at z; simp at z
      · exact b y hy w hw lt hA g
    · obtain ⟨a, b⟩ := other h
      refine ⟨a, fun y hy w hw lt hA g => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [e1, orB_true] at h2
        rcases h2 with h2 | h2
        · have := out_ok h2 (w := w) hw fun z hz => lt z (List.mem_cons_of_mem _ hz)
          rw [List.append_assoc, List.singleton_append] at this
          exact fun a b => absurd ⟨a, b⟩ this
        obtain ⟨i, hi, c⟩ := cut_ok hu' m 0 (Nat.zero_le _) (by rw [Nat.sub_zero, List.take_length, List.length_append, List.length_singleton]; exact h2)
        have := cut_found (lo := lo) (hh := hh) (R := R) (M := M) (u := u ++ [y.1]) (w := w) (fun z hz => (List.mem_append.mp hz).elim (hu' z) fun hz => lt z (List.mem_cons_of_mem _ hz)) hi c
        rwa [List.append_assoc, List.singleton_append] at this
      · exact b y hy w hw lt hA g
    · obtain ⟨a, b⟩ := other h
      have e2 : x.1 * 16 ^ u.length + val u.reverse = val (u ++ [x.1]).reverse := by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append, val_cons, List.length_reverse, mul_comm]
      rw [e1, e2] at a
      obtain ⟨c1, c2⟩ := K _ x.1 _ j (fun y hy => by
        rw [back_mem, List.mem_cons] at hy
        rcases hy with hy | rfl | hy
        · exact hp y hy
        · exact hx
        · exact hl' y hy) hx a
      refine ⟨c1, fun y hy w hw lt hA g => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · have := g.2 y (back_mem.mpr (Or.inr (List.mem_cons_self ..))) 0 (by rw [List.count_cons_self]; omega)
        rw [mul_zero, zero_add] at this
        have := c2 w hw (fun z hz => lt z (List.mem_cons_of_mem _ hz)) (by rw [Nat.testBit_and, hA, this]; rfl) (good_next g)
        rwa [List.append_assoc, List.singleton_append] at this
      · exact b y hy w hw lt hA g

theorem go_ok (r0 : 0 < r) : ∀ (n A : ℕ) (u : List ℕ) (l : List (ℕ × ℕ)) (j : ℕ), u.length + n = r → (∀ x ∈ u, x < 16) → (∀ x ∈ l, x.1 < 16) →
    go L lo hh M R (16 ^ (r - 1)) r n A (val u) (val u.reverse) (16 ^ u.length) l j ≤ M →
    j ≤ M ∧ ∀ w, w.length = n → (∀ x ∈ w, x < 16) → A.testBit t = true → Good L t l w → Found lo hh R M (u ++ w)
  | 0, A, u, l, j, e, hu, hl, h => by
    have e : u.length = r := e
    subst e
    obtain ⟨a, b⟩ := leaf_ok hu (by rintro rfl; simp at r0) (show leafN M R (16 ^ (u.length - 1)) u.length (val u) (val u.reverse) j ≤ M from h)
    exact ⟨a, fun w hw _ _ _ => by rw [List.length_eq_zero_iff.mp hw, List.append_nil]; exact b⟩
  | n + 1, A, u, l, j, e, hu, hl, h => by
    have h : Tammes.FaceK.force (16 * 16 ^ u.length) (fun q' => Tammes.FaceK.force (r - n) fun m => Tammes.FaceK.force (16 ^ n) fun P => row L lo hh P m A (val u) (val u.reverse) (16 ^ u.length) q' (fun B w v l j => go L lo hh M R (16 ^ (r - 1)) r n B w v q' l j) l [] j) ≤ M := h
    rw [forceN, forceN, forceN, show 16 * 16 ^ u.length = 16 ^ (u.length + 1) by rw [pow_succ, mul_comm]] at h
    obtain ⟨a, b⟩ := row_ok (t := t) (n := n) hu (fun A a l j hl ha h => go_ok r0 n A (u ++ [a]) l j (by simp; omega)
      (fun x hx => (List.mem_append.mp hx).elim (hu x) fun hx => by rw [List.mem_singleton.mp hx]; exact ha) hl (by
        rw [List.length_append, List.length_singleton]; exact h)) l [] j hl (by simp) h
    refine ⟨a, fun w hw lt hA g => ?_⟩
    cases w with
    | nil => simp at hw
    | cons x w =>
      obtain ⟨p, hp, rfl⟩ := g.1 x (List.mem_cons_self ..)
      exact b p hp w (by simpa using hw) lt hA g

/-! ### The words -/
theorem allN_ok {f : ℕ → Bool} : ∀ {l : List ℕ}, allN l f = true → ∀ x ∈ l, f x = true
  | [], _ => by simp
  | a :: l, h => by
    have h : Tammes.FaceK.and2 (f a) (allN l f) = true := h
    rw [and2T] at h
    exact fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ h.1) (allN_ok h.2 x)
theorem bits_top : ∀ {L t : ℕ}, t < L → (1 <<< L - 1).testBit t = true := fun h => by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; simpa using h
theorem lenN_eq : ∀ l : List ℕ, lenN l = l.length
  | [] => rfl
  | a :: l => by show lenN l + 1 = _; rw [lenN_eq l]; rfl

/-- `W` is `w`, up to rotation and reflection -/
def Rel (W w : List ℕ) : Prop := ∃ s, W = w.rotate s ∨ W = w.reverse.rotate s
theorem Rel.rot {W w : List ℕ} {k : ℕ} (h : Rel W (w.rotate k)) : Rel W w := by
  obtain ⟨s, h | h⟩ := h
  · exact ⟨k + s, Or.inl (by rw [h, List.rotate_rotate])⟩
  · exact ⟨_, Or.inr (by rw [h, List.reverse_rotate, List.rotate_rotate])⟩
theorem Rel.rev {W w : List ℕ} (h : Rel W w.reverse) : Rel W w := by
  obtain ⟨s, h | h⟩ := h
  · exact ⟨s, Or.inr h⟩
  · exact ⟨s, Or.inl (by rw [h, List.reverse_reverse])⟩
theorem rot_back {l : List ℕ} (h : l ≠ []) (s : ℕ) : ∃ k < l.length, (l.rotate s).rotate k = l := by
  have p : 0 < l.length := List.length_pos_iff.mpr h
  refine ⟨(l.length - s % l.length) % l.length, Nat.mod_lt _ p, ?_⟩
  have e := List.rotate_mod (l.rotate s) (l.length - s % l.length)
  rw [List.length_rotate] at e
  rw [e, ← List.rotate_mod l s, List.rotate_rotate, Nat.add_sub_cancel' (Nat.mod_lt _ p).le, List.rotate_length]
theorem Rel.same {W w : List ℕ} (h : Rel W w) (h0 : w ≠ []) : same W w = true := by
  unfold Gen.same
  rw [List.any_eq_true]
  obtain ⟨s, rfl | rfl⟩ := h
  · obtain ⟨k, hk, e⟩ := rot_back h0 s
    exact ⟨k, List.mem_range.mpr (by rwa [List.length_rotate]), by rw [e]; simp⟩
  · have e : (w.reverse.rotate s).reverse = w.rotate (w.length - s % w.length) := by rw [List.reverse_rotate, List.reverse_reverse, List.length_reverse]
    obtain ⟨k, hk, e'⟩ := rot_back h0 (w.length - s % w.length)
    exact ⟨k, List.mem_range.mpr (by rwa [List.length_rotate, List.length_reverse]), by rw [e, e']; simp⟩

/-- the words from `a` to `b` have been looked at -/
def Win (i r c dg : ℕ) (qs R : List ℕ) (M a b : ℕ) : Prop := (0 < r ∧ i < c ∧ dgr dg i = r ∧ ∀ q ∈ qs, 0 < cnt q i) ∧
  ∀ q ∈ qs, ∀ w : List ℕ, w.length = r → Lett c dg w → Fit' c dg q (r :: w) → Found a b R M w
theorem Win.join {i M x y z : ℕ} {qs R : List ℕ} (a : Win i r c dg qs R M x y) (b : Win i r c dg qs R M y z) : Win i r c dg qs R M x z :=
  ⟨a.1, fun q hq w hl L F h1 h2 => (Nat.lt_or_ge (val w) y).elim (fun h => a.2 q hq w hl L F h1 h) fun h => b.2 q hq w hl L F h h2⟩
theorem lett_lt {w : List ℕ} (L : Lett c dg w) : ∀ a ∈ w, a < 16 := fun a ha => by obtain ⟨i, -, rfl⟩ := L a ha; exact Nat.mod_lt _ (by norm_num)
theorem win {i M a b j : ℕ} {qs R : List ℕ} (ok : neckOK i r c dg qs R M a b j = true) : Win i r c dg qs R M a b := by
  unfold neckOK at ok
  rw [and2T, and2T, and2T, and2T, forceN, forceN, Nat.blt_eq, Nat.blt_eq] at ok
  obtain ⟨r0, hi, hr, hn, ok⟩ := ok
  refine ⟨⟨r0, hi, Nat.eq_of_beq_eq_true hr, fun q hq => Nat.blt_eq.mp (allN_ok hn q hq)⟩, fun q hq w hl L F => ?_⟩
  have ok := Nat.le_of_ble_eq_true ok
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hq
  have tl : t < lenN qs := by rw [lenN_eq]; exact (List.getElem?_eq_some_iff.mp ht).1
  have := (go_ok (lo := a) (hh := b) (L := lenN qs) (R := R) (M := M) (t := t) r0 r (1 <<< lenN qs - 1) [] (lets r dg (lenN qs) qs c []) j (by simp) (by simp) (fun x hx => by
    rcases lets_mem.mp hx with ⟨i, hi, rfl⟩ | h
    · exact Nat.mod_lt _ (by norm_num)
    · simp at h) ok).2 w hl (lett_lt L) (bits_top tl) (good_start ht hl L F)
  simpa using this

/-- **Every word that fits a list is one of the stars**, up to rotation and reflection -/
theorem word_ok {i M : ℕ} {R : List ℕ} {qs : List ℕ} (hq : q ∈ qs) (ok : Win i r c dg qs R M 0 (16 ^ r)) : ∀ (n : ℕ) (w : List ℕ), w.length = r → Lett c dg w → Fit' c dg q (r :: w) → val w < n →
    ∃ W, Rel W w ∧ W.length = r ∧ (∀ a ∈ W, a < 16) ∧ ∃ j < M, wd R j = val W := by
  intro n
  induction n with
  | zero => intro w _ _ _ h; omega
  | succ n ih =>
    intro w hl L F hn
    have lt16 : ∀ a ∈ w, a < 16 := fun a ha => by obtain ⟨i, -, rfl⟩ := L a ha; exact Nat.mod_lt _ (by norm_num)
    have this := ok.2 q hq w hl L F (Nat.zero_le _) (hl ▸ val_lt lt16)
    have perm : ∀ w', List.Perm w' w → val w' < val w → ∃ W, Rel W w' ∧ W.length = r ∧ (∀ a ∈ W, a < 16) ∧ ∃ j < M, wd R j = val W := fun w' p h =>
      ih w' (p.length_eq.trans hl) (fun a ha => L a (p.mem_iff.mp ha)) (fun i hi => by rw [(p.cons r).count_eq]; exact F i hi) (by omega)
    rcases this with ⟨j, hj, a⟩ | ⟨s, a | a⟩
    · exact ⟨w, ⟨0, Or.inl (List.rotate_zero w).symm⟩, hl, lt16, j, hj, a⟩
    · obtain ⟨W, x, y⟩ := perm _ (List.rotate_perm w s) a
      exact ⟨W, x.rot, y⟩
    · obtain ⟨W, x, y⟩ := perm _ ((List.rotate_perm _ s).trans (List.reverse_perm w)) a
      exact ⟨W, x.rot.rev, y⟩

/-! ### The list of the stars -/
/-- the first `M` numbers of `R` are words of the list `Ws` -/
def Parts (r : ℕ) (R : List ℕ) (M : ℕ) (Ws : List (List ℕ)) : Prop := ∀ j < M, ∃ W ∈ Ws, W.length = r ∧ (∀ a ∈ W, a < 16) ∧ wd R j = val W
/-- the same for one entry of `R` -/
def Part (r R M : ℕ) (Ws : List (List ℕ)) : Prop := ∀ j < M, ∃ W ∈ Ws, W.length = r ∧ (∀ a ∈ W, a < 16) ∧ R >>> (40 * j) % 1099511627776 = val W
theorem same_get {k : ℕ → Bool} {R : ℕ} : ∀ {Ws : List (List ℕ)} {s : ℕ}, sameK r Ws k (R >>> (40 * s)) = true →
    (∀ j, s ≤ j → j < s + Ws.length → ∃ W ∈ Ws, W.length = r ∧ (∀ a ∈ W, a < 16) ∧ R >>> (40 * j) % 1099511627776 = val W)
  | [], s, h => fun j a b => by simp at b; omega
  | w :: Ws, s, h => by
    have h : Tammes.FaceK.and2 (Nat.beq (R >>> (40 * s) % 1099511627776) (valK w 0)) (Tammes.FaceK.and2 (Nat.beq (lenK w) r) (Tammes.FaceK.and2 (allK w fun a => Nat.blt a 16) (Tammes.FaceK.force (R >>> (40 * s) >>> 40) fun R => sameK r Ws k R))) = true := h
    rw [and2T, and2T, and2T, forceB, ← Nat.shiftRight_add, show 40 * s + 40 = 40 * (s + 1) by ring, allK_eq, List.all_eq_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have a := same_get h4
    intro j sj js
    rcases Nat.eq_or_lt_of_le sj with rfl | sj
    · exact ⟨w, List.mem_cons_self .., (lenK_eq w).symm.trans (Nat.eq_of_beq_eq_true h2), fun a ha => Nat.blt_eq.mp (h3 a ha), (Nat.eq_of_beq_eq_true h1).trans (valK_eq w 0)⟩
    · obtain ⟨W, hW, x⟩ := a j sj (by rw [List.length_cons] at js; omega)
      exact ⟨W, List.mem_cons_of_mem _ hW, x⟩
theorem part {R M : ℕ} {Ws : List (List ℕ)} (l : M ≤ Ws.length) (h : sameK r Ws (fun _ => true) R = true) : Part r R M Ws := fun j hj =>
  same_get (R := R) (s := 0) (by simpa using h) j (Nat.zero_le _) (by omega)
theorem wd_eq (R : List ℕ) (j : ℕ) : wd R j = nth R (j / 500) >>> (40 * (j % 500)) % 1099511627776 := forceN _ _
theorem Parts.last {S M : ℕ} {Ws : List (List ℕ)} (a : Part r S M Ws) (l : M ≤ 500) : Parts r [S] M Ws := fun j hj => by
  obtain ⟨W, hW, x, y, z⟩ := a j hj
  exact ⟨W, hW, x, y, by rw [wd_eq, Nat.div_eq_of_lt (show j < 500 by omega), Nat.mod_eq_of_lt (show j < 500 by omega)]; exact z⟩
/-- one entry more -/
theorem Parts.cons {R : List ℕ} {S m M : ℕ} {Ws Ws' : List (List ℕ)} (a : Part r S 500 Ws) (b : Parts r R m Ws') (l : M ≤ 500 + m) : Parts r (S :: R) M (Ws ++ Ws') := fun j hj => by
  rcases Nat.lt_or_ge j 500 with h | h
  · obtain ⟨W, hW, x, y, z⟩ := a j h
    exact ⟨W, List.mem_append_left _ hW, x, y, by rw [wd_eq, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; exact z⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨W, hW, x, y, z⟩ := b i (by omega)
    refine ⟨W, List.mem_append_right _ hW, x, y, ?_⟩
    rw [← z, wd_eq, wd_eq, Nat.add_mod_left, Nat.add_div_left _ (by norm_num)]; rfl
theorem star (E : Quo T τ) (k : IsClass T c dg q) {i M : ℕ} {R : List ℕ} {qs : List ℕ} {Ws : List (List ℕ)} (hq : q ∈ qs) (ok : Win i r c dg qs R M 0 (16 ^ r)) (p : Parts r R M Ws) {v u : Fin N} (e : T.edge v u) (hv : (T.nbr v).card = r) :
    ∃ W ∈ Ws, same W (T.word v u) = true := by
  have hl : (T.word v u).length = r := (word_length v u).trans hv
  have F := word_fit E k e
  rw [hv] at F
  obtain ⟨W, x, l, a, j, hj, y⟩ := word_ok hq ok _ _ hl (word_let k v u) F (Nat.lt_succ_self _)
  obtain ⟨W', hW, l', a', y'⟩ := p j hj
  obtain rfl : W = W' := val_inj a a' (l.trans l'.symm) (y.symm.trans y')
  exact ⟨W, hW, x.same fun e => by rw [e] at hl; have := ok.1.1; simp at hl; omega⟩
/-- there is a line of degree `r` -/
theorem exists_line (k : IsClass T c dg q) {i M : ℕ} {R : List ℕ} {qs : List ℕ} (hq : q ∈ qs) (ok : Win i r c dg qs R M 0 (16 ^ r)) : ∃ v, (T.nbr v).card = r := by
  obtain ⟨-, hi, hr, hn⟩ := ok.1
  have a := k.2 i hi
  have b := hn q hq
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (univ.filter fun v => (T.nbr v).card = dgr dg i).card by omega)
  exact ⟨v, (mem_filter.mp hv).2.trans hr⟩
theorem occ_of (E : Quo T τ) (k : IsClass T c dg q) {i M : ℕ} {R : List ℕ} {qs : List ℕ} {Ws : List (List ℕ)} (hq : q ∈ qs) (ok : Win i r c dg qs R M 0 (16 ^ r)) (p : Parts r R M Ws) : ∃ W ∈ Ws, Occ T W := by
  obtain ⟨v, hv⟩ := exists_line k hq ok
  obtain ⟨u, hu⟩ : (T.nbr v).Nonempty := card_pos.mp (by have := E.reg.degree v; omega)
  obtain ⟨W, hW, s⟩ := star E k hq ok p (mem_nbr.mp hu) hv
  exact ⟨W, hW, same_ok E (mem_nbr.mp hu) s⟩

section
variable {n : ℕ} {h : N = n + n} [NeZero N] {c0 : ℝ} {Dm low i M : ℕ} {R : List ℕ} {tips : List (ℕ × ℕ × ℕ)} {p3 cq : Prop} {qs : List ℕ} {Ws : List (List ℕ)}
/-- **The hypothesis `cov` of the join**, for the family `InF` -/
theorem cover (h0 : 0 ≤ c0) (h2 : 1 ≤ 2 * c0 ^ 2) (ok : Win i r c dg qs R M 0 (16 ^ r)) (p : Parts r R M Ws) : ∀ T, InF h c0 Dm low c dg qs T → ∃ W ∈ Ws, Occ T W := by
  rintro T ⟨Y, R, g, H, s, K, q, hq, k⟩
  exact occ_of ⟨H.reg, H.linked, H.map, H.anti.inv, H.not_tau h0 h2, fun e => H.not_both h0 h2 e⟩ k hq ok p
/-- the same for all lines of degree `r` -/
theorem every (h0 : 0 ≤ c0) (h2 : 1 ≤ 2 * c0 ^ 2) (ok : Win i r c dg qs R M 0 (16 ^ r)) (p : Parts r R M Ws) : ∀ T, InF h c0 Dm low c dg qs T → ∀ v u, T.edge v u → (T.nbr v).card = r → ∃ W ∈ Ws, same W (T.word v u) = true := by
  rintro T ⟨Y, R, g, H, s, K, q, hq, k⟩ v u e hv
  exact star ⟨H.reg, H.linked, H.map, H.anti.inv, H.not_tau h0 h2, fun e => H.not_both h0 h2 e⟩ k hq ok p e hv
end
end Lines.Count.Neck
end
#print axioms Lines.Count.Neck.cover
#print axioms Lines.Count.Neck.every
