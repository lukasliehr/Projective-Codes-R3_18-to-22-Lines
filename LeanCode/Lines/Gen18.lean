import Lines.Gen18K
import Lines.GenExit
import Lines.SrchFam

/-! # The search for up to 25 lines: soundness

`search18_ok`, `unit18_ok`: the theorems `search_ok`, `unitT_ok` of Lines/GenStep.lean and Lines/GenExit.lean for the engine `unitW` of Lines/Gen18K.lean. `unF18`: the same for `unF` of Lines/SrchFam.lean. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)}
variable {D n K H Z G s : ℕ} {cost : Fin N → ℕ} {φ : ℕ → Fin N} {a b c x y z d t1 t2 t3 p q m : ℕ} {w v : Fin N} {C : Cls} {A r : Ag} {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}

theorem kidsW_eq {kid : ℕ → Ag → Ag} {e f : Ag} (n : ℕ) : ∀ q S, kidsW kid e f n q S = kids kid e f n q S := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro q S
    have h : kidsW kid e f (n + 1) q S = Bool.rec (motive := fun _ => Ag) (kid (q &&& 63) (kidsW kid e f n (q >>> 6) (S ^^^ 1 <<< (q &&& 63)))) (Bool.rec (motive := fun _ => Ag) f e (Nat.beq S 0)) (Nat.beq q 0) :=
      congrArg (fun x => Bool.rec (motive := fun _ => Ag) x (Bool.rec (motive := fun _ => Ag) f e (Nat.beq S 0)) (Nat.beq q 0)) (fc _ fun c => kid c (kidsW kid e f n (q >>> 6) (S ^^^ 1 <<< c)))
    rw [h, ih]; rfl

theorem faceW_ok (E : Env T τ C cost n) {S q0 : ℕ} (h : RA (Rl T τ C.D cost n) (.cons K H Z G s r)) : RA (Rl T τ C.D cost n) (faceW C.p3 C.full S q0 K H Z G s r) := by
  unfold faceW face1W
  simp only [fc]
  simp only [shr_eq, land_eq, nmul, nadd, sel_eq]
  have ha : (S >>> 3) &&& 63 < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
  have hb : (S >>> 9) &&& 63 < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
  generalize (S >>> 3) &&& 63 = a at *
  generalize (S >>> 9) &&& 63 = b at *
  generalize (S >>> 15) &&& 63 = c0
  split_ifs with h1 h2 h2
  · exact h
  swap
  · exact h
  · rw [beq_iff, bit_eq_zero] at h1
    have h2 : K.testBit (64 * b + a) = true := by rw [beq_iff, bit_eq_zero] at h2; simpa using h2
    unfold face2W
    rw [kidsW_eq]
    have mono : ∀ c r, RA (Rl T τ C.D cost n) r → RA (Rl T τ C.D cost n)
        (Bool.rec (motive := fun _ => Ag) r (add K H Z G s a b c 0 (Nat.xor 1 (bit (nearB K (lab G) b) c)) (Nat.xor 1 (bit (nearA K (lab G) a) c)) r)
          (Nat.beq (Nat.land (around K c) (opp C.p3 K (lab G) a b)) 0)) := fun c r hr => by
      rw [sel_eq]; split_ifs
      · exact add_mono hr
      · exact hr
    refine kids_ok mono h _ _ _ ?_
    rcases h with ⟨φ, R⟩ | hr
    swap
    · exact Or.inl (fresh_mono hr (Or.inr hr))
    have r1 := E.q.reg
    have k1 : tf H b a ≠ 0 := (R.cv_iff hb ha).mp h2
    have k0 : tf H a b = 0 := by
      by_contra k; rw [(R.cv_iff ha hb).mpr k] at h1; simp at h1
    have lb := (R.part.dom _ _ k1).1
    have la := (R.part.dom _ _ k1).2.1
    have e := r1.rev (R.part.edge _ _ k1).1
    have q := r1.corner e
    have kab : kn H a b := Or.inr k1
    by_cases kw : ∃ c, Lb G c ∧ T.turn (φ a) (φ b) = φ c
    · obtain ⟨c, lc, hw⟩ := kw
      refine Or.inr ⟨c, R.cand_bit E.q E.hD k1 k0 lc hw, fun r => ?_⟩
      rw [hw] at q
      obtain ⟨z1, z2⟩ := R.part.free r1 la lb lc k0 e hw
      rw [land_eq, R.opp_zero E.q E.p3 la lb lc (r1.rev q.c.edge) q.b.edge]
      refine Or.inl ⟨φ, R.add E.q E.D9 E.hD la lb lc k0 e hw (by rw [if_pos kab]) ?_ ?_⟩
      · rw [flag_val]
        have := R.nearB_bit (y := c) lb.1 lc.1
        by_cases k : kn H b c
        · rw [if_pos k, if_pos (this.mpr ⟨k.resolve_left (not_not.mpr z1), z1⟩)]
        · rw [if_neg k, if_neg fun h => k (Or.inr (this.mp h).1)]
      · rw [flag_val]
        have := R.nearA_bit (y := c) la.1 lc.1
        by_cases k : kn H c a
        · rw [if_pos k, if_pos (this.mpr ⟨k.resolve_left (not_not.mpr z2), z2⟩)]
        · rw [if_neg k, if_neg fun h => k (Or.inr (this.mp h).1)]
    · left
      have nl : ∀ z, Lb G z → φ z ≠ T.turn (φ a) (φ b) := fun z hz e => kw ⟨z, hz, e.symm⟩
      have na := R.room r1 E.hD la (r1.rev q.c.edge) fun z hz => nl z (R.kn_lab hz).2
      have nb := R.room r1 E.hD lb q.b.edge fun z hz => nl z (R.kn_lab hz).2
      unfold fresh
      simp only [sel_eq, land_eq, shl_eq, lor_eq, nadd]
      rw [if_pos (beq_iff.mpr (bit_eq_zero.mpr na)), if_pos (beq_iff.mpr (bit_eq_zero.mpr nb))]
      have fb := fun x => full_bit (x := x) E.n31 E.full
      have h62 : (c0 &&& 62) &&& 62 = c0 &&& 62 := by rw [Nat.and_assoc, Nat.and_self]
      have l62 : c0 &&& 62 < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
      have ev := land62 l62
      rw [h62] at ev
      split_ifs with q1 q2 q3
      · exfalso
        obtain ⟨z, hz, e⟩ := R.onto E.N2 (fun x h1 h2 => lab_bit.mp (by rw [beq_iff.mp q1, fb]; simp [h1, h2])) (T.turn (φ a) (φ b))
        exact nl z hz e
      · exact Or.inl ⟨φ, R⟩
      · set c := c0 &&& 62 with hc
        have tb : ∀ y, (3 <<< c).testBit y = true ↔ y = c ∨ y = c + 1 := fun y => by rw [bit_three, decide_eq_true_eq]
        have nc : ¬ Lb G c := fun h => by
          have := congrArg (fun w => w.testBit c) (beq_iff.mp q2)
          simp [Nat.testBit_and, lab_bit.mpr h, (tb c).mpr (Or.inl rfl)] at this
        have cn : 2 ≤ c ∧ c < 2 * n + 2 := by
          by_contra no
          refine q3 (beq_iff.mpr (Nat.eq_of_testBit_eq fun y => ?_))
          rw [Nat.zero_testBit, ← Bool.not_eq_true, Nat.testBit_and, Bool.and_eq_true, tb, fb, decide_eq_true_eq]
          rintro ⟨h | h, h1, h2⟩ <;> omega
        obtain ⟨φ', R', old, wc, lc, up⟩ := R.new (w := T.turn (φ a) (φ b)) E.q E.n31 l62 cn.1 cn.2 nc nl
        rw [h62] at R' wc lc up
        have oa := old a la
        have ob := old b lb
        refine Or.inl ⟨φ', R'.add E.q E.D9 E.hD (up a la) (up b lb) lc k0 (by rw [oa, ob]; exact e) (by rw [oa, ob, wc]) (by rw [if_pos kab]) ?_ ?_⟩
        · rw [if_neg fun h => nc (R.kn_lab h).2]
        · rw [if_neg fun h => nc (R.kn_lab h).1]
      · exact Or.inl ⟨φ, R⟩

/-! ## The loop -/

variable {ok : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {Goal : Prop}

theorem stepW_ok (E : Env T τ C cost n) (hok : ∀ i K H Z G s φ, ok i K H Z G s = true → Real T τ C.D cost n K H Z G s φ → Goal) {S : ℕ} (h : RA (Rl T τ C.D cost n) (.cons K H Z G s r)) :
    Goal ∨ RA (Rl T τ C.D cost n) (stepW C ok S K H Z G s r) := by
  have l3 : ∀ m, (S >>> m) &&& 63 < 64 := fun m => Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
  unfold stepW step1W step2W step3W
  simp only [sel_eq, shr_eq, land_eq, fc]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · exact Or.inr (faceW_ok E h)
  · rcases h with ⟨φ, R⟩ | h
    · exact Or.inl (hok _ _ _ _ _ _ φ h3 R)
    · exact Or.inr h
  · exact Or.inr h
  · exact Or.inr (clo_ok E (l3 _) (l3 _) h)
  · exact Or.inr (split_ok E (l3 _) h)
  · exact Or.inr (pay_ok E h)
  · exact Or.inr (void_ok E h)
  · exact Or.inr (faceW_ok E h)
  · exact Or.inr h

theorem goW_ok (E : Env T τ C cost n) (hok : ∀ i K H Z G s φ, ok i K H Z G s = true → Real T τ C.D cost n K H Z G s φ → Goal) : ∀ f S A, RA (Rl T τ C.D cost n) A → Goal ∨ RA (Rl T τ C.D cost n) (goW C ok f S A)
  | 0, _, _, h => Or.inr h
  | f + 1, S, .nil, h => absurd h id
  | f + 1, S, .cons K H Z G s r, h => by
    rcases stepW_ok E hok (S := S &&& 115792089237316195423570985008687907853269984665640564039457584007913129639935) h with g | h
    · exact Or.inl g
    · exact goW_ok E hok f _ _ h

theorem runsW_ok (E : Env T τ C cost n) (hok : ∀ i K H Z G s φ, ok i K H Z G s = true → Real T τ C.D cost n K H Z G s φ → Goal) : ∀ L A, RA (Rl T τ C.D cost n) A → Goal ∨ RA (Rl T τ C.D cost n) (runsW C ok L A)
  | [], _, h => Or.inr h
  | S :: L, .nil, h => absurd h id
  | S :: L, .cons K H Z G s r, h => by
    rcases goW_ok E hok 50 S _ h with g | h
    · exact Or.inl g
    · exact runsW_ok E hok L _ h

/-- **Soundness of the search** -/
theorem searchW_ok (E : Env T τ C cost n) (hok : ∀ i K H Z G s φ, ok i K H Z G s = true → Real T τ C.D cost n K H Z G s φ → Goal) {L : List ℕ} {A : Ag} (h : unitW C ok L A = true)
    (hA : RA (Rl T τ C.D cost n) A) : Goal := by
  rcases runsW_ok E hok L A hA with g | k
  · exact g
  · unfold unitW at h
    cases e : runsW C ok L A with
    | nil => rw [e] at k; exact absurd k id
    | cons K H Z G s r => rw [e] at h; exact absurd h (by simp [isNil])


end Lines.Gen

namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair
variable {N n : ℕ} {T : Atlas N} {M E len Z0 G0 : ℕ} {C C' : Cls} {Goal : Prop} [NeZero N] {h : N = n + n} {D : ℕ} {cost cost' : Fin N → ℕ} {K H Z G s : ℕ} {φ : ℕ → Fin N}

/-- **Soundness of a unit with typed exits** -/
theorem unitW_ok (V : Env T (tau h) C cost n) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * N) (good : ∀ m < len, distinct 0 (dcode (full h (triQ N n (mapF n M m)))) = true)
    (goal : ∀ m < len, ∀ σ, Comm h σ → Shows T σ (full h (triQ N n (mapF n M m))) → Goal) {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hX : ∀ t o K H Z G s φ, X t o K H Z G s = true → Real T (tau h) C.D cost n K H Z G s φ → Goal) {cs : List Cut} {L : List ℕ} {A : Ag}
    (u : unitW C (okT n C.full M len E cs X) L A = true) (dead : ∀ c ∈ cs, Dead T (tau h) C.D cost n Goal (cutA c)) : Dead T (tau h) C.D cost n Goal A := by
  refine searchW_ok V (fun i K H Z G s φ ok R => ?_) u
  unfold okT at ok
  rw [sel_eq, sel_eq] at ok
  split_ifs at ok
  · obtain ⟨m, hm, σ, h1, h2⟩ := isMapT_ok V.q V.n31 V.full deg R good ok
    exact goal m hm σ h1 h2
  · exact hX _ _ _ _ _ _ _ _ ok R
  · obtain ⟨c, hc, e⟩ := anyCut_ok ok
    exact dead c hc (by rw [e]; exact Or.inl ⟨φ, R⟩)

end Lines.Gen
