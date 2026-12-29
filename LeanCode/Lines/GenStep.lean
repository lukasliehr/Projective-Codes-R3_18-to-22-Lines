import Lines.GenFace

/-! # Soundness of the search

`runs_ok`: if a part of the triangulation is among the open states and no state is open at the end, then `Goal` holds: the statement that the test `ok` proves for the states that it accepts. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)}
variable {D n K H Z G s : ℕ} {cost : Fin N → ℕ} {φ : ℕ → Fin N} {a b c x y z d t1 t2 t3 p q m : ℕ} {w v : Fin N} {C : Cls} {A r : Ag} {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}

/-- the states that are a part of `T` -/
abbrev Rl (T : Atlas N) (τ : Equiv.Perm (Fin N)) (D : ℕ) (cost : Fin N → ℕ) (n : ℕ) (K H Z G s : ℕ) : Prop := ∃ φ, Real T τ D cost n K H Z G s φ

theorem Env.hD (E : Env T τ C cost n) (v : Fin N) : (T.nbr v).card ≤ C.D := E.dD _ (E.deg v)

/-! ## Faces -/

theorem kids_ok {kid : ℕ → Ag → Ag} {e f : Ag} (mono : ∀ c r, RA P r → RA P (kid c r)) (hf : RA P f) : ∀ n q S, (RA P e ∨ ∃ c, S.testBit c = true ∧ ∀ r, RA P (kid c r)) → RA P (kids kid e f n q S)
  | 0, _, _, _ => hf
  | n + 1, q, S, h => by
    show RA P (Bool.rec _ _ (Nat.beq q 0))
    rw [sel_eq]
    split_ifs with h0
    · rw [sel_eq]; split_ifs with h1
      · rcases h with h | ⟨c, h, -⟩
        · exact h
        · rw [beq_iff.mp h1] at h; simp at h
      · exact hf
    · show RA P (kid (q &&& 63) (kids kid e f n (q >>> 6) (S ^^^ 1 <<< (q &&& 63))))
      rcases h with h | ⟨c, h, k⟩
      · exact mono _ _ (kids_ok mono hf n _ _ (Or.inl h))
      · by_cases e : c = q &&& 63
        · rw [← e]; exact k _
        · refine mono _ _ (kids_ok mono hf n _ _ (Or.inr ⟨c, ?_, k⟩))
          rw [Nat.testBit_xor, h, bit_one, decide_eq_false e]; rfl

theorem add_mono (h : RA P r) : RA P (add K H Z G s a b c t1 t2 t3 r) := Or.inr h

theorem full_bit (n31 : n ≤ 31) (e : C.full = (2 ^ (2 * n) - 1) <<< 2) : C.full.testBit x = decide (2 ≤ x ∧ x < 2 * n + 2) := by
  rw [e, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, ← Bool.decide_and]
  apply decide_eq_decide.mpr; omega

theorem fresh_mono {full al fa fb : ℕ} {f : Ag} (hr : RA P r) (hf : RA P f) : RA P (fresh full K H Z G s al a b c fa fb r f) := by
  unfold fresh; simp only [sel_eq]
  split_ifs <;> first | exact hr | exact hf | exact add_mono hr

/-- all vertices are labels -/
theorem Real.onto (R : Real T τ D cost n K H Z G s φ) (N2 : N = 2 * n) (h : ∀ x, 2 ≤ x → x < 2 * n + 2 → Lb G x) (w : Fin N) : ∃ z, Lb G z ∧ φ z = w := by
  have c : ((Ico 2 (2 * n + 2)).image φ).card = N := by
    rw [card_image_of_injOn, Nat.card_Ico]
    · omega
    · intro x hx y hy e
      have hx := mem_Ico.mp (mem_coe.mp hx); have hy := mem_Ico.mp (mem_coe.mp hy)
      exact R.part.inj _ _ (h x hx.1 hx.2) (h y hy.1 hy.2) e
  have := eq_univ_of_card _ (c.trans (Fintype.card_fin N).symm)
  obtain ⟨z, hz, e⟩ := mem_image.mp (this ▸ mem_univ w)
  have hz := mem_Ico.mp hz
  exact ⟨z, h z hz.1 hz.2, e⟩

theorem face_ok (E : Env T τ C cost n) {S q0 : ℕ} (h : RA (Rl T τ C.D cost n) (.cons K H Z G s r)) : RA (Rl T τ C.D cost n) (face C.p3 C.full S q0 K H Z G s r) := by
  unfold face face1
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
    unfold face2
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

/-! ## Degrees -/

theorem split1_mono (h : RA P r) : RA P (split1 D K H Z G s x d r) := by
  unfold split1; simp only [sel_eq]
  split_ifs
  · exact Or.inr h
  · exact h
  · exact h

theorem split1_ok' (E : Env T τ C cost n) (R : Real T τ C.D cost n K H Z G s φ) (hx : Lb G x) (h0 : dig G x = 0) (hd : (T.nbr (φ x)).card = d) :
    split1 C.D K H Z G s x d r = Ag.cons K H (dec Z x (C.D - d)) (setG G x d) s r := by
  have d3 : 3 ≤ d := hd ▸ E.q.reg.degree _
  have R' := R.set E.q E.D9 E.hD hx h0 hd
  have l := R.left E.q hx h0 hd
  unfold split1; simp only [sel_eq, nadd, nmul, nsub]
  rw [if_pos (beq_iff.mpr (bit_eq_zero.mpr ?_)), if_pos (beq_iff.mpr (bit_eq_zero.mpr ?_))]
  · by_contra k
    rw [Bool.not_eq_false] at k
    have := (R'.rooms 0 (by omega) x hx.1).mp (by simpa using k)
    have h1 := R'.gn_le (x := x) E.q.reg
    have h2 := R'.deg_le (x := x) E.hD ⟨hx.1, by rw [setG_bit (by have := E.hD (φ x); have := E.D9; omega) (by omega), hx.2]; rfl⟩
    omega
  · by_contra k
    rw [Bool.not_eq_false] at k
    have := R.num d (by omega) 1 (by omega) (by rw [← k]; congr 1; omega)
    omega

theorem split1_ok (E : Env T τ C cost n) (R : Real T τ C.D cost n K H Z G s φ) (hx : Lb G x) (h0 : dig G x = 0) (hd : (T.nbr (φ x)).card = d) :
    RA (Rl T τ C.D cost n) (split1 C.D K H Z G s x d r) := by
  rw [split1_ok' E R hx h0 hd]; exact Or.inl ⟨φ, R.set E.q E.D9 E.hD hx h0 hd⟩

theorem split_ok (E : Env T τ C cost n) (hx : x < 64) (h : RA (Rl T τ C.D cost n) (.cons K H Z G s r)) : RA (Rl T τ C.D cost n) (split C.D C.ds x K H Z G s r) := by
  unfold split; simp only [sel_eq]
  split_ifs with h1 h2
  · exact h
  · have key : ∀ ds : List ℕ, ((∃ φ, Real T τ C.D cost n K H Z G s φ ∧ (T.nbr (φ x)).card ∈ ds) ∨ RA (Rl T τ C.D cost n) r) → RA (Rl T τ C.D cost n) (splits C.D K H Z G s x ds r) := by
      intro ds
      induction ds with
      | nil => rintro (⟨φ, -, h⟩ | h); exacts [absurd h (by simp), h]
      | cons d ds ih =>
        rintro (⟨φ, R, h⟩ | h)
        · rcases List.mem_cons.mp h with h | h
          · have lx : Lb G x := ⟨hx, by rw [beq_iff, bit_eq_zero] at h2; simpa [nadd] using h2⟩
            exact split1_ok E R lx (beq_iff.mp h1) h
          · exact split1_mono (ih (Or.inl ⟨φ, R, h⟩))
        · exact split1_mono (ih (Or.inr h))
    rcases h with ⟨φ, R⟩ | h
    · exact key _ (Or.inl ⟨φ, R, E.deg _⟩)
    · exact key _ (Or.inr h)
  · exact h

/-! ## Around a vertex -/

/-- the neighbour that follows `x` at `v` -/
def nx (H v x : ℕ) : ℕ := (H >>> (512 * v)) >>> (8 * x) &&& 255
theorem nx_th : nx H v' x = th H x v' := by unfold nx th fld; rw [← Nat.shiftRight_add]; congr 2; ring

namespace Real
variable (R : Real T τ D cost n K H Z G s φ)
include R

theorem nx_ne (hx : x < 64) (hv : y < 64) (h : nx H y x ≠ 0) : tf H x y ≠ 0 ∧ nx H y x = tf H x y ∧ nx H y x < 64 := by
  have e : nx H y x = tf H x y := by rw [nx_th, tf_eq hx hv]
  rw [e] at h
  exact ⟨h, e, by rw [e]; exact (R.part.dom _ _ h).2.2.1⟩
theorem nx_zero (hv : y < 64) : nx H y 0 = 0 := by
  by_contra h
  have := R.part.ne0 (R.part.dom _ _ (R.nx_ne (by omega) hv h).1).1
  exact this rfl

/-- the walk around `y` from `x` on -/
theorem walk (hy : y < 64) (hx : x < 64) : ∀ i, (nx H y)^[i + 1] x ≠ 0 → (∀ j ≤ i, (nx H y)^[j] x < 64 ∧ tf H ((nx H y)^[j] x) y ≠ 0) ∧ (∀ j ≤ i + 1, φ ((nx H y)^[j] x) = T.ringAt (φ y) (φ x) j) := by
  intro i
  induction i with
  | zero =>
    intro h
    obtain ⟨h1, h2, h3⟩ := R.nx_ne hx hy h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · obtain rfl : j = 0 := by omega
      exact ⟨hx, h1⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · rfl
      · show φ (nx H y x) = T.turn (φ x) (φ y)
        rw [h2, (R.part.edge _ _ h1).2]
  | succ i ih =>
    intro h
    rw [Function.iterate_succ_apply'] at h
    have h' : (nx H y)^[i + 1] x ≠ 0 := fun k => h (by rw [k]; exact R.nx_zero hy)
    obtain ⟨A, B⟩ := ih h'
    have l6 : (nx H y)^[i + 1] x < 64 := by
      rw [Function.iterate_succ_apply'] at h' ⊢
      exact (R.nx_ne (A i le_rfl).1 hy h').2.2
    obtain ⟨h1, h2, h3⟩ := R.nx_ne l6 hy h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rcases Nat.lt_or_ge j (i + 1) with l | l
      · exact A j (by omega)
      · obtain rfl : j = i + 1 := by omega
        exact ⟨l6, h1⟩
    · rcases Nat.lt_or_ge j (i + 2) with l | l
      · exact B j (by omega)
      · obtain rfl : j = i + 2 := by omega
        rw [Function.iterate_succ_apply', ringAt_succ, ← B (i + 1) le_rfl, h2, (R.part.edge _ _ h1).2]

/-- the first return closes the star -/
theorem period (r : T.Regular) (hy : y < 64) (hx : x < 64) (hd : 0 < d) (e : (nx H y)^[d] x = x) (x0 : x ≠ 0) (first : ∀ j, 0 < j → j < d → (nx H y)^[j] x ≠ x) : (T.nbr (φ y)).card = d ∧ Lb G y := by
  obtain ⟨i, rfl⟩ : ∃ i, d = i + 1 := ⟨d - 1, by omega⟩
  obtain ⟨A, B⟩ := R.walk hy hx i (by rw [e]; exact x0)
  have h0 := (A 0 (by omega)).2
  have lx := (R.part.dom _ _ h0).1
  have ed : T.edge (φ y) (φ x) := r.rev (R.part.edge _ _ h0).1
  refine ⟨?_, (R.part.dom _ _ h0).2.1⟩
  rcases Nat.lt_trichotomy (T.nbr (φ y)).card (i + 1) with l | l | l
  · exfalso
    have c0 : 0 < (T.nbr (φ y)).card := by have := r.degree (φ y); omega
    have h := B (T.nbr (φ y)).card l.le
    have p := ringAt_add_card r ed 0
    rw [Nat.zero_add] at p
    rw [p] at h
    exact first _ c0 l (R.part.inj _ _ (R.part.dom _ _ (A _ (by omega)).2).1 lx h)
  · exact l
  · exfalso
    have h := B (i + 1) le_rfl
    rw [e] at h
    have := ringAt_injOn r ed (mem_coe.mpr (mem_range.mpr l)) (mem_coe.mpr (mem_range.mpr (by omega : 0 < _))) (h.symm.trans rfl)
    omega
end Real

theorem turns_spec {R u : ℕ} : ∀ n x k, turns R u n x k ≠ 0 → ∃ i, turns R u n x k = k + i ∧ (fun x => R >>> (8 * x) &&& 255)^[i] x = u ∧ (∀ j < i, (fun x => R >>> (8 * x) &&& 255)^[j] x ≠ u) ∧ u ≠ 0
  | 0, _, _, h => absurd rfl h
  | n + 1, x, k, h => by
    have e : turns R u (n + 1) x k = Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) (turns R u n (R >>> (8 * x) &&& 255) (k + 1)) k (Nat.beq x u)) 0 (Nat.beq x 0) := rfl
    rw [e, sel_eq, sel_eq] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact absurd rfl h
    · have h2 := beq_iff.mp h2
      exact ⟨0, rfl, h2, by omega, fun h => h1 (beq_iff.mpr (h2.trans h))⟩
    · obtain ⟨i, h3, h4, h5, h6⟩ := turns_spec n _ _ h
      refine ⟨i + 1, by rw [h3]; omega, by rw [Function.iterate_succ_apply]; exact h4, fun j hj => ?_, h6⟩
      match j with
      | 0 => exact fun h => h2 (beq_iff.mpr h)
      | j + 1 => rw [Function.iterate_succ_apply]; exact h5 j (by omega)

theorem clo_ok (E : Env T τ C cost n) (hv : y < 64) (hu : x < 64) (h : RA (Rl T τ C.D cost n) (.cons K H Z G s r)) : RA (Rl T τ C.D cost n) (clo C.D y x K H Z G s r) := by
  unfold clo
  show RA _ (clo1 C.D y (turns (H >>> (512 * y)) x 12 (nx H y x) 1) K H Z G s r)
  set k := turns (H >>> (512 * y)) x 12 (nx H y x) 1 with hk
  unfold clo1; simp only [sel_eq, beq_iff]
  split_ifs with h1 h2 h3
  · exact h
  · rcases h with ⟨φ, R⟩ | h
    · obtain ⟨i, e, f, g, x0⟩ := turns_spec _ _ _ h1
      obtain ⟨p, l⟩ := R.period (d := i + 1) E.q.reg hv hu (by omega) (by rw [Function.iterate_succ_apply]; exact f) x0 fun j j0 hj => by
        obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [Function.iterate_succ_apply]; exact g j (by omega)
      exact split1_ok E R l h2 (by rw [p, hk, e]; omega)
    · exact split1_mono h
  · exact h
  · rcases h with ⟨φ, R⟩ | h
    · exfalso
      obtain ⟨i, e, f, g, x0⟩ := turns_spec _ _ _ h1
      obtain ⟨p, l⟩ := R.period (d := i + 1) E.q.reg hv hu (by omega) (by rw [Function.iterate_succ_apply]; exact f) x0 fun j j0 hj => by
        obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [Function.iterate_succ_apply]; exact g j (by omega)
      have := R.dig_deg l h2
      omega
    · exact h

/-! ## Prices -/

theorem RA_ite {p : Prop} [Decidable p] {a b : Ag} (h1 : p → RA P a) (h2 : ¬ p → RA P b) : RA P (if p then a else b) := by
  split_ifs with h
  exacts [h1 h, h2 h]

theorem word_wn {R : ℕ} : ∀ n x k, word R G n x k = wn (fun i => dig G ((fun x => R >>> (8 * x) &&& 255)^[i] x)) n k
  | 0, _, _ => rfl
  | n + 1, x, k => word_wn n _ _

theorem pay_ok (E : Env T τ C cost n) {S : ℕ} (h : RA (Rl T τ C.D cost n) (.cons K H Z G s r)) : RA (Rl T τ C.D cost n) (pay C.rd C.p0 C.dict C.B S K H Z G s r) := by
  unfold pay pay1
  simp only [shr_eq, land_eq, nmul, nadd, nsub, sel_eq]
  have hv : (S >>> 3) &&& 63 < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
  have hu : (S >>> 9) &&& 63 < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
  generalize (S >>> 3) &&& 63 = y at *
  generalize (S >>> 9) &&& 63 = x at *
  generalize (S >>> 15) &&& 65535 = i
  refine RA_ite (fun h1 => RA_ite (fun h2 => ?_) fun _ => h) fun _ => h
  · unfold pay2
    have hp : C.dict >>> (64 * i) &&& 18446744073709551615 = ent C i := rfl
    rw [hp] at h2 ⊢
    have pr_ : (ent C i >>> 40 - if Nat.beq (dig G y) C.rd = true then C.p0 else 0) = price C i (dig G y) := by unfold price; simp only [beq_iff]
    rw [pr_]
    show RA _ (Bool.rec (motive := fun _ => Ag) r (Ag.cons K H Z (G ||| 3 <<< (320 + (y &&& 62))) (s + price C i (dig G y)) r) (Nat.ble (s + price C i (dig G y)) C.B))
    rw [sel_eq]
    rcases h with ⟨φ, R⟩ | h
    · have R' := R.pays (x := y) (p := price C i (dig G y)) E.q E.cost_anti hv (bit_eq_zero.mp (beq_iff.mp h1)) (by
        have h2 := beq_iff.mp h2
        rw [word_wn] at h2
        rcases E.dict i (dig G y) _ (fun j => dig_lt) h2 with h | ⟨h3, h4, h5⟩
        · exact Or.inl h
        · right
          obtain ⟨ly, dy⟩ := R.dg y hv h3
          refine ⟨ly, h5 (φ y) (φ x) dy ?_ fun j hj => ?_⟩
          · have : nx H y x ≠ 0 := fun h => h4 (by
              show dig G (nx H y x) = 0
              rw [h]; by_contra k; exact R.part.ne0 (R.dg 0 (by omega) k).1 rfl)
            exact E.q.reg.rev (R.part.edge _ _ (R.nx_ne hu hv this).1).1
          · by_contra no
            rw [not_or] at no
            have n0 : (nx H y)^[j] x ≠ 0 := fun h => no.1 (by
              show dig G ((nx H y)^[j] x) = 0
              rw [h]; by_contra k; exact R.part.ne0 (R.dg 0 (by omega) k).1 rfl)
            refine no.2 ?_
            show dig G ((nx H y)^[j] x) = _
            match j with
            | 0 => exact (R.dg x hu no.1).2.symm
            | j + 1 =>
              obtain ⟨A, B⟩ := R.walk hv hu j n0
              have l6 : (nx H y)^[j + 1] x < 64 := by
                rw [Function.iterate_succ_apply'] at n0 ⊢
                exact (R.nx_ne (A j le_rfl).1 hv n0).2.2
              rw [← B (j + 1) le_rfl]; exact (R.dg _ l6 no.1).2.symm)
      rw [if_pos (Nat.ble_eq.mpr (R'.budget E.sum))]
      exact Or.inl ⟨φ, R'⟩
    · exact RA_ite (fun _ => Or.inr h) fun _ => h

/-! ## Closed surfaces -/

theorem void_ok (E : Env T τ C cost n) (h : RA (Rl T τ C.D cost n) (.cons K H Z G s r)) : RA (Rl T τ C.D cost n) (void C.few K H Z G s r) := by
  unfold void; simp only [sel_eq, beq_iff]
  split_ifs with h1 h2 h3
  · exact h
  · rcases h with ⟨φ, R⟩ | h
    swap
    · exact h
    exfalso
    have h1 : K >>> 4096 = K % 1 <<< 4096 := h1
    have r1 := E.q.reg
    -- every known dart has a known reverse
    have back : ∀ x y, tf H x y ≠ 0 → tf H y x ≠ 0 := fun x y h => by
      obtain ⟨lx, ly, -⟩ := R.part.dom _ _ h
      have k := (R.cv2_iff lx.1 ly.1).mpr h
      refine (R.cv_iff ly.1 lx.1).mp ?_
      have := congrArg (fun w => w.testBit (64 * y + x)) h1
      rw [Nat.one_shiftLeft] at this
      simp only [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, ← Nat.add_assoc] at this
      rw [k] at this
      have := this.symm
      simp only [Bool.and_eq_true] at this; exact this.2
    obtain ⟨x0, y0, k0⟩ : ∃ x y, tf H x y ≠ 0 := by
      by_contra no
      push Not at no
      refine h3 (Nat.eq_of_testBit_eq fun p => ?_)
      have z : ∀ p < 4096, K.testBit p = false := fun p hp => by
        by_contra k
        rw [Bool.not_eq_false] at k
        exact (R.cv_iff (x := p / 64) (y := p % 64) (by omega) (by omega)).mp (by rw [Nat.div_add_mod]; exact k) (no _ _)
      rw [Nat.zero_testBit]
      by_cases hp : p < 4096
      · exact z p hp
      · have := congrArg (fun w => w.testBit (p - 4096)) h1
        rw [Nat.one_shiftLeft] at this
        simp only [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, show 4096 + (p - 4096) = p by omega] at this
        rw [this]
        by_cases hp : p - 4096 < 4096
        · rw [z _ hp]; simp
        · simp [hp]
    -- all vertices are labels
    have all : ∀ v, ∃ x, ∃ y, kn H x y ∧ φ x = v := fun v => by
      refine E.q.conn (fun v => ∃ x, ∃ y, kn H x y ∧ φ x = v) ?_ (φ x0) (by rw [relation_support r1]; exact mem_univ _) ⟨x0, y0, Or.inl k0, rfl⟩ v (by rw [relation_support r1]; exact mem_univ _)
      rintro _ w - - e ⟨x, y, k, rfl⟩
      obtain ⟨z, hz, e⟩ := R.closed_full r1 k (fun z hz => by
        have k2 : tf H z x ≠ 0 := hz.elim (back _ _) id
        exact ⟨tf H z x, Or.inl (by rw [R.part.rot _ _ k2]; exact R.part.ne0 (R.part.dom _ _ k2).1), (R.part.edge _ _ k2).2.symm⟩) w (relation_edge.mp e)
      exact ⟨z, x, kn_comm.mp hz, e⟩
    have small : ∀ x, Lb G x → 2 ≤ x ∧ x < 2 * n := fun x hx => by
      refine ⟨(R.part.lt x hx).1, ?_⟩
      have h2 : lab G < 2 ^ (2 * n) := by rw [← E.few]; exact Nat.blt_eq.mp h2
      by_contra k
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (not_lt.mp k)))
      rw [lab_bit.mpr hx] at this; simp at this
    have sub : (univ : Finset (Fin N)) ⊆ (Ico 2 (2 * n)).image φ := fun v _ => by
      obtain ⟨x, y, k, rfl⟩ := all v
      exact mem_image.mpr ⟨x, mem_Ico.mpr (small x (R.kn_lab k).1), rfl⟩
    have := (card_le_card sub).trans card_image_le
    rw [card_univ, Fintype.card_fin, Nat.card_Ico] at this
    have := E.N2
    have := (small _ (R.part.dom _ _ k0).1)
    omega
  · exact h
  · exact h

/-! ## The loop -/

variable {ok : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {Goal : Prop}

theorem step_ok (E : Env T τ C cost n) (hok : ∀ i K H Z G s φ, ok i K H Z G s = true → Real T τ C.D cost n K H Z G s φ → Goal) {S : ℕ} (h : RA (Rl T τ C.D cost n) (.cons K H Z G s r)) :
    Goal ∨ RA (Rl T τ C.D cost n) (step C ok S K H Z G s r) := by
  have l3 : ∀ m, (S >>> m) &&& 63 < 64 := fun m => Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
  unfold step step1 step2 step3
  simp only [sel_eq, shr_eq, land_eq]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · exact Or.inr (face_ok E h)
  · exact Or.inr (split_ok E (l3 _) h)
  · exact Or.inr (clo_ok E (l3 _) (l3 _) h)
  · exact Or.inr (pay_ok E h)
  · rcases h with ⟨φ, R⟩ | h
    · exact Or.inl (hok _ _ _ _ _ _ φ h6 R)
    · exact Or.inr h
  · exact Or.inr h
  · exact Or.inr (void_ok E h)
  · exact Or.inr (face_ok E h)
  · exact Or.inr h

theorem go_ok (E : Env T τ C cost n) (hok : ∀ i K H Z G s φ, ok i K H Z G s = true → Real T τ C.D cost n K H Z G s φ → Goal) : ∀ f S A, RA (Rl T τ C.D cost n) A → Goal ∨ RA (Rl T τ C.D cost n) (go C ok f S A)
  | 0, _, _, h => Or.inr h
  | f + 1, S, .nil, h => absurd h id
  | f + 1, S, .cons K H Z G s r, h => by
    rcases step_ok E hok (S := S &&& 340282366920938463463374607431768211455) h with g | h
    · exact Or.inl g
    · exact go_ok E hok f _ _ h

theorem runs_ok (E : Env T τ C cost n) (hok : ∀ i K H Z G s φ, ok i K H Z G s = true → Real T τ C.D cost n K H Z G s φ → Goal) : ∀ L A, RA (Rl T τ C.D cost n) A → Goal ∨ RA (Rl T τ C.D cost n) (runs C ok L A)
  | [], _, h => Or.inr h
  | S :: L, .nil, h => absurd h id
  | S :: L, .cons K H Z G s r, h => by
    rcases go_ok E hok 50 S _ h with g | h
    · exact Or.inl g
    · exact runs_ok E hok L _ h

/-- **Soundness of the search** -/
theorem search_ok (E : Env T τ C cost n) (hok : ∀ i K H Z G s φ, ok i K H Z G s = true → Real T τ C.D cost n K H Z G s φ → Goal) {L : List ℕ} {A : Ag} (h : unit C ok L A = true)
    (hA : RA (Rl T τ C.D cost n) A) : Goal := by
  rcases runs_ok E hok L A hA with g | k
  · exact g
  · unfold unit at h
    cases e : runs C ok L A with
    | nil => rw [e] at k; exact absurd k id
    | cons K H Z G s r => rw [e] at h; exact absurd h (by simp [isNil])

end Lines.Gen
#print axioms Lines.Gen.search_ok
