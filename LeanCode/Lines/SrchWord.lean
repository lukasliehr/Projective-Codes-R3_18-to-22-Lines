import Lines.SrchWordK
import Lines.SrchJoin

/-! # The start words of a search: soundness of `startWords`

`startWords_ok`: the fast test gives the test `every` of Lines/GenRoot.lean. `clsOk_of`: the tests of a class from the start words (one test for all classes of a family) and the rest `clsR`. -/

noncomputable section
namespace Lines.Gen
open Lines.Pair Lines.Price
variable {D n p B v r k : ℕ} {ds : List ℕ} {Ws : List (List ℕ)}

theorem orB_eq {a b : Bool} : orB a b = (a || b) := by cases a <;> rfl
theorem forceB (e : ℕ) (g : ℕ → Bool) : Tammes.FaceK.force e g = g e := by cases e <;> rfl
theorem allK_eq (f : ℕ → Bool) : ∀ l : List ℕ, allK l f = l.all f
  | [] => rfl
  | a :: l => by
    show (Bool.rec false (allK l f) (f a) : Bool) = _
    rw [allK_eq f l, List.all_cons]; cases f a <;> rfl

theorem foldl_val (w : List ℕ) : ∀ k, w.foldl (fun k d => 16 * k + d) k = 16 ^ w.length * k + val w := by
  unfold val
  induction w with
  | nil => intro k; simp
  | cons a w ih => intro k; rw [List.foldl_cons, List.foldl_cons, ih, ih (16 * 0 + a), List.length_cons, pow_succ]; ring
theorem val_append (x y : List ℕ) : val (x ++ y) = 16 ^ y.length * val x + val y := by
  rw [val, List.foldl_append, foldl_val]; rfl
theorem val_single (d : ℕ) : val [d] = d := by simp [val]
theorem val_cons (a : ℕ) (w : List ℕ) : val (a :: w) = 16 ^ w.length * a + val w := by
  rw [← List.singleton_append, val_append, val_single]
theorem val_lt : ∀ {w : List ℕ}, (∀ a ∈ w, a < 16) → val w < 16 ^ w.length
  | [], _ => by simp [val]
  | a :: w, h => by
    have h1 := h a (by simp); have h2 := val_lt (w := w) fun b hb => h b (by simp [hb])
    rw [val_cons, List.length_cons, pow_succ]; nlinarith
theorem val_inj : ∀ {w w' : List ℕ}, (∀ a ∈ w, a < 16) → (∀ a ∈ w', a < 16) → w.length = w'.length → val w = val w' → w = w'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, l, _ => by simp at l
  | _ :: _, [], _, _, l, _ => by simp at l
  | a :: w, b :: w', h, h', l, e => by
    have l' : w.length = w'.length := by simpa using l
    have h2 := val_lt (w := w) fun b hb => h b (by simp [hb])
    have h3 := val_lt (w := w') fun b hb => h' b (by simp [hb])
    rw [val_cons, val_cons, ← l'] at e; rw [← l'] at h3
    have pos : 0 < 16 ^ w.length := by positivity
    have ab : a = b := by
      have := congrArg (· / 16 ^ w.length) e
      simpa [Nat.mul_add_div pos, Nat.div_eq_of_lt h2, Nat.div_eq_of_lt h3] using this
    subst ab
    rw [val_inj (w := w) (w' := w') (fun b hb => h b (by simp [hb])) (fun b hb => h' b (by simp [hb])) l' (by omega)]

theorem rot_ok {w : List ℕ} (h : ∀ a ∈ w, a < 16) (hw : w ≠ []) : rot (16 ^ (w.length - 1)) (val w) = val (w.rotate 1) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a w =>
    have h2 := val_lt (w := w) fun b hb => h b (by simp [hb])
    have pos : 0 < 16 ^ w.length := by positivity
    show 16 * (val (a :: w) % 16 ^ ((a :: w).length - 1)) + val (a :: w) / 16 ^ ((a :: w).length - 1) = _
    rw [List.rotate_cons_succ, List.rotate_zero, val_append, val_single, val_cons, List.length_cons, Nat.add_sub_cancel, Nat.mul_add_mod, Nat.mod_eq_of_lt h2, Nat.mul_add_div pos, Nat.div_eq_of_lt h2]
    simp

theorem less_ok {w : List ℕ} (h : ∀ a ∈ w, a < 16) (hw : w ≠ []) : ∀ i s, less (16 ^ (w.length - 1)) v i (val (w.rotate s)) (val (w.reverse.rotate s)) = true →
    ∃ j < s + i, val (w.rotate j) < v ∨ val (w.reverse.rotate j) < v
  | 0, _, e => by simp [less] at e
  | i + 1, s, e => by
    have e : orB (Nat.blt (val (w.rotate s)) v) (orB (Nat.blt (val (w.reverse.rotate s)) v) (Tammes.FaceK.force (rot (16 ^ (w.length - 1)) (val (w.rotate s))) fun a =>
      Tammes.FaceK.force (rot (16 ^ (w.length - 1)) (val (w.reverse.rotate s))) fun b => less (16 ^ (w.length - 1)) v i a b)) = true := e
    rw [orB_eq, orB_eq, Bool.or_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.blt_eq, forceB, forceB] at e
    rcases e with e | e | e
    · exact ⟨s, by omega, Or.inl e⟩
    · exact ⟨s, by omega, Or.inr e⟩
    · have r1 := rot_ok (w := w.rotate s) (fun a ha => h a (List.mem_rotate.mp ha)) (by simpa [List.rotate_eq_nil_iff] using hw)
      have r2 := rot_ok (w := w.reverse.rotate s) (fun a ha => h a (List.mem_reverse.mp (List.mem_rotate.mp ha))) (by simpa [List.rotate_eq_nil_iff] using hw)
      rw [List.length_rotate, List.rotate_rotate] at r1 r2
      rw [List.length_reverse] at r2
      rw [r1, r2] at e
      obtain ⟨j, hj, k⟩ := less_ok h hw i (s + 1) e
      exact ⟨j, by omega, k⟩

theorem valK_eq (w : List ℕ) : ∀ k, valK w k = w.foldl (fun k d => 16 * k + d) k := by
  induction w with
  | nil => intro k; rfl
  | cons a w ih => intro k; exact ih _
theorem lenK_eq : ∀ w : List ℕ, lenK w = w.length
  | [] => rfl
  | a :: w => by show lenK w + 1 = _; rw [lenK_eq w]; rfl
theorem bits_ok : ∀ {l : List (List ℕ)}, (bitsK l).testBit k = true → ∃ w ∈ l, val w = k
  | [], h => by change (0 : ℕ).testBit k = true at h; simp at h
  | w :: l, h => by
    change (1 <<< valK w 0 ||| bitsK l).testBit k = true at h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · have : k - valK w 0 = 0 := by
        by_contra z
        rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow z)] at h2; simp at h2
      exact ⟨w, by simp, by have e := valK_eq w 0; change valK w 0 = val w at e; omega⟩
    · obtain ⟨w', hw, e⟩ := bits_ok h
      exact ⟨w', by simp [hw], e⟩

theorem leafK_ok {w : List ℕ} (hW : ∀ w ∈ Ws, w.length = n ∧ ∀ a ∈ w, a < 16) (h : ∀ a ∈ w, a < 16) (hn : w.length = n) (h0 : w ≠ []) (e : leafK (bitsK Ws) n (16 ^ (n - 1)) (val w) (val w.reverse) = true) : leaf Ws w = true := by
  unfold leafK at e
  rw [orB_eq, Bool.or_eq_true] at e
  unfold leaf
  rw [Bool.or_eq_true]
  rcases e with e | e
  · have e : (bitsK Ws >>> val w) % 2 = 1 := Nat.eq_of_beq_eq_true e
    have : (bitsK Ws).testBit (val w) = true := by rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, e]; rfl
    obtain ⟨w', hw, e⟩ := bits_ok this
    obtain ⟨l, h'⟩ := hW w' hw
    exact Or.inl (by rw [← val_inj h' h (l.trans hn.symm) e]; simpa using hw)
  · subst hn
    have := less_ok h h0 (v := val w) w.length 0 (by simpa using e)
    obtain ⟨j, hj, k⟩ := this
    refine Or.inr (List.any_eq_true.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩)
    rw [Bool.or_eq_true, Nat.blt_eq, Nat.blt_eq]; exact k

theorem everyK_ok (hW : ∀ w ∈ Ws, w.length = n ∧ ∀ a ∈ w, a < 16) (hd : ∀ a ∈ ds, a < 16) (n0 : 0 < n) : ∀ (m x : ℕ) (A : Ag) (w : List ℕ), (∀ a ∈ w, a < 16) → w.length + m = n →
    everyK D ds (bitsK Ws) n (16 ^ (n - 1)) m x A (val w) (val w.reverse) (16 ^ w.length) = true → every D ds Ws m x A w = true
  | 0, x, A, w, h, l, e => by
    have e : orB (isNil A) (leafK (bitsK Ws) n (16 ^ (n - 1)) (val w) (val w.reverse)) = true := e
    rw [orB_eq, Bool.or_eq_true] at e
    unfold every
    rw [Bool.or_eq_true]
    exact e.imp id (leafK_ok hW h (by omega) (by rintro rfl; simp at l; omega))
  | m + 1, x, A, w, h, l, e => by
    have e : orB (isNil A) (allK ds fun d => Tammes.FaceK.force (16 * val w + d) fun v => Tammes.FaceK.force (d * 16 ^ w.length + val w.reverse) fun r =>
      everyK D ds (bitsK Ws) n (16 ^ (n - 1)) m (x + 2) (setA D x d A) v r (16 * 16 ^ w.length)) = true := e
    rw [orB_eq, Bool.or_eq_true, allK_eq, List.all_eq_true] at e
    unfold every
    rw [Bool.or_eq_true, List.all_eq_true]
    refine e.imp id fun e d hd' => ?_
    have e := e d hd'
    rw [forceB, forceB] at e
    refine everyK_ok hW hd n0 m (x + 2) _ (w ++ [d]) (fun a ha => ?_) (by simp; omega) ?_
    · rcases List.mem_append.mp ha with ha | ha
      · exact h a ha
      · rw [List.mem_singleton.mp ha]; exact hd d hd'
    · rw [show val (w ++ [d]) = 16 * val w + d by rw [val_append, val_single]; simp, show val (w ++ [d]).reverse = d * 16 ^ w.length + val w.reverse by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append, val_cons, List.length_reverse, mul_comm], show 16 ^ (w ++ [d]).length = 16 * 16 ^ w.length by rw [List.length_append, List.length_singleton, pow_succ, mul_comm]]
      exact e

theorem startWords_ok {d Z0 G0 : ℕ} (d0 : 0 < d) (e : startWords D ds Ws d Z0 G0 = true) : every D ds Ws d 4 (setA D 2 d (start d Z0 G0)) [] = true := by
  have bsel (a b : Bool) : (Bool.rec false a b : Bool) = true ↔ b = true ∧ a = true := by cases b <;> simp
  unfold startWords at e
  rw [bsel, bsel, allK_eq, List.all_eq_true, forceB] at e
  obtain ⟨h1, h2, h3⟩ := e
  have hW : ∀ l : List (List ℕ), (List.rec true (fun w _ ih => Bool.rec false (Bool.rec false ih (allK w fun a => Nat.blt a 16)) (Nat.beq (lenK w) d)) l : Bool) = true → ∀ w ∈ l, w.length = d ∧ ∀ a ∈ w, a < 16 := by
    intro l
    induction l with
    | nil => simp
    | cons w l ih =>
      intro e
      have e := (bsel _ _).mp e
      have e2 := (bsel _ _).mp e.2
      rw [allK_eq, List.all_eq_true] at e2
      intro w' hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨(lenK_eq _).symm.trans (Nat.eq_of_beq_eq_true e.1), fun a ha => Nat.blt_eq.mp (e2.1 a ha)⟩
      · exact ih e2.2 w' hw
  exact everyK_ok (hW Ws h2) (fun a ha => Nat.blt_eq.mp (h1 a ha)) d0 d 4 _ [] (by simp) (by simp) (by simpa [val] using h3)

/-- the tests of a class without the start words -/
def clsR (n : ℕ) (C : Cls) (c dg q Z0 G0 : ℕ) (l : List ℕ) (d j : ℕ) : Bool :=
  clsNum c dg q C.D C.ds l && (startOK C.D Z0 G0 l && (decide (j < c) && (dgr dg j == d && (decide (0 < cnt q j) && (C.p0 == 0 && (C.p3 == 0 && (C.full == (2 ^ (2 * n) - 1) <<< 2 && C.few == 2 ^ (2 * n))))))))
theorem clsOk_of {n : ℕ} {C : Cls} {c dg q Z0 G0 : ℕ} {l : List ℕ} {d j : ℕ} {Wl : List (List ℕ)} (d0 : 0 < d) (r : clsR n C c dg q Z0 G0 l d j = true) (e : startWords C.D C.ds Wl d Z0 G0 = true) : clsOk n C c dg q Z0 G0 l d j Wl = true := by
  have e := startWords_ok d0 e
  unfold clsR at r
  unfold clsOk
  simp only [Bool.and_eq_true] at r ⊢
  exact ⟨r.1, r.2.1, e, r.2.2⟩
end Lines.Gen
#print axioms Lines.Gen.clsOk_of
