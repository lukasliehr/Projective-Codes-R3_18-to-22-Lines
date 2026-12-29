import Lines.Gen18HK
import Lines.Gen18
import Lines.Hole18S

/-! # The search with the walk around the hole: soundness

The state that is a part of the triangulation is also connected (`Conn`, Lines/Hole18.lean): `RlC`. `faceH_ok`: the token for the third vertex keeps such a state. The other tokens change neither `H` nor the
labels (`Ext`), so the theorems of Lines/GenStep.lean are used for them. `unitH_ok`: a unit whose start states pass `connB`; its statement is that of `unitW_ok`, so cuts and finished states keep their meaning. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)}
variable {D n K H Z G s : ℕ} {cost : Fin N → ℕ} {φ : ℕ → Fin N} {a b c x y z d t1 t2 t3 p q m : ℕ} {w v : Fin N} {C : Cls} {A r : Ag} {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}

/-- a part of `T` that is connected -/
abbrev RlC (T : Atlas N) (τ : Equiv.Perm (Fin N)) (D : ℕ) (cost : Fin N → ℕ) (n : ℕ) (K H Z G s : ℕ) : Prop := (∃ φ, Real T τ D cost n K H Z G s φ) ∧ Conn H G
/-- every 3-cycle is a face -/
abbrev Clq (T : Atlas N) : Prop := ∀ a b c, T.edge a b → T.edge b c → T.edge c a → T.turn a b = c ∨ T.turn b a = c

/-! ## Tokens that change neither faces nor labels -/

structure Sta where
  K : ℕ
  H : ℕ
  Z : ℕ
  G : ℕ
  s : ℕ
def put (L : List Sta) (r : Ag) : Ag := L.foldr (fun e r => Ag.cons e.K e.H e.Z e.G e.s r) r
/-- `F` puts states with the faces `H` and labels of `G` before the rest -/
def Ext (H G : ℕ) (F : Ag → Ag) : Prop := ∃ L : List Sta, (∀ e ∈ L, e.H = H ∧ ∀ x, Lb e.G x → Lb G x) ∧ ∀ r, F r = put L r

theorem Ext.id : Ext H G fun r => r := ⟨[], fun _ h => absurd h (by simp), fun _ => rfl⟩
theorem Ext.one {G' : ℕ} (h : ∀ x, Lb G' x → Lb G x) : Ext H G fun r => Ag.cons K H Z G' s r :=
  ⟨[⟨K, H, Z, G', s⟩], fun e he => by rw [List.mem_singleton.mp he]; exact ⟨rfl, h⟩, fun _ => rfl⟩
theorem Ext.comp {F F' : Ag → Ag} (h : Ext H G F) (h' : Ext H G F') : Ext H G fun r => F (F' r) := by
  obtain ⟨L, a, e⟩ := h
  obtain ⟨L', a', e'⟩ := h'
  exact ⟨L ++ L', fun x hx => (List.mem_append.mp hx).elim (a x) (a' x), fun r => by show F (F' r) = _; rw [e, e', put, put, put, List.foldr_append]⟩
theorem Ext.ite {F F' : Ag → Ag} {p : Prop} [Decidable p] (h : Ext H G F) (h' : Ext H G F') : Ext H G fun r => if p then F r else F' r := by
  by_cases k : p
  · simpa only [if_pos k] using h
  · simpa only [if_neg k] using h'

theorem put_mono : ∀ L : List Sta, RA P r → RA P (put L r)
  | [], h => h
  | _ :: L, h => Or.inr (put_mono L h)
theorem Ext.ok {Q : ℕ → ℕ → ℕ → ℕ → ℕ → Prop} {F : Ag → Ag} (h : Ext H G F) (C : Conn H G) (k : RA Q (F .nil)) : RA (fun K H Z G s => Q K H Z G s ∧ Conn H G) (F r) := by
  obtain ⟨L, a, e⟩ := h
  rw [e] at k ⊢
  revert a k
  clear e
  induction L with
  | nil => exact fun k _ => False.elim k
  | cons e L ih =>
    intro k a
    rcases k with k | k
    · obtain ⟨h1, h2⟩ := a e (by simp)
      exact Or.inl ⟨k, by rw [h1]; exact C.mono (fun _ _ h => h) h2⟩
    · exact Or.inr (ih k fun x hx => a x (List.mem_cons_of_mem _ hx))
/-- a token of this kind keeps the connected part -/
theorem Ext.keep {F : Ag → Ag} (h : Ext H G F) (ok : ∀ r, RA (Rl T τ D cost n) (.cons K H Z G s r) → RA (Rl T τ D cost n) (F r)) (k : RA (RlC T τ D cost n) (.cons K H Z G s r)) : RA (RlC T τ D cost n) (F r) := by
  rcases k with ⟨R, C⟩ | k
  · exact h.ok C (ok .nil (Or.inl R))
  · obtain ⟨L, -, e⟩ := h
    rw [e]; exact put_mono L k

theorem setG_lb (hd : d ≤ 15) (h : Lb (setG G x d) y) : Lb G y := by
  refine ⟨h.1, ?_⟩
  have low : (17 * d) <<< (4 * (x &&& 62)) < 2 ^ (256 + y) := by
    have h62 : x &&& 62 ≤ 62 := Nat.and_le_right
    rw [Nat.shiftLeft_eq]
    calc 17 * d * 2 ^ (4 * (x &&& 62)) < 2 ^ 8 * 2 ^ (4 * 62) := by
            refine Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
        _ = 2 ^ 256 := by norm_num
        _ ≤ 2 ^ (256 + y) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := h.2
  have h6 := h.1
  unfold setG at h2
  simp only [lor_eq, land_eq, shl_eq, shr_eq, nmul, nadd, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_lt_two_pow low, Bool.false_or] at h2
  rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and, Bool.and_false, Bool.or_false] at h2
  exact h2
theorem mark_lb (h : Lb (G ||| 3 <<< (320 + p)) y) : Lb G y := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  have h6 := h.1
  rw [Nat.testBit_or, bit_three, decide_eq_false (by omega), Bool.or_false] at h2
  exact h2

theorem split1_ext (hd : d ≤ 15) : Ext H G (split1 D K H Z G s x d) := by
  unfold split1; simp only [sel_eq]
  exact Ext.ite (Ext.ite (Ext.one fun _ => setG_lb hd) Ext.id) Ext.id
theorem split_ext {ds : List ℕ} (hd : ∀ d ∈ ds, d ≤ 15) : Ext H G (split D ds x K H Z G s) := by
  unfold split; simp only [sel_eq]
  refine Ext.ite (Ext.ite (Ext.one fun _ h => h) ?_) (Ext.one fun _ h => h)
  induction ds with
  | nil => exact Ext.id
  | cons d ds ih =>
    show Ext H G fun r => split1 D K H Z G s x d (splits D K H Z G s x ds r)
    exact Ext.comp (split1_ext (hd d (by simp))) (ih fun d h => hd d (List.mem_cons_of_mem _ h))
theorem turns_le {R u : ℕ} : ∀ n x k, turns R u n x k ≤ k + n
  | 0, _, _ => Nat.zero_le _
  | n + 1, x, k => by
    show Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) (turns R u n ((R >>> (8 * x)) &&& 255) (k + 1)) k (Nat.beq x u)) 0 (Nat.beq x 0) ≤ _
    have := turns_le (R := R) (u := u) n ((R >>> (8 * x)) &&& 255) (k + 1)
    rw [sel_eq, sel_eq]; split_ifs <;> omega
theorem clo_ext : Ext H G (clo D y x K H Z G s) := by
  unfold clo clo1; simp only [sel_eq]
  exact Ext.ite (Ext.one fun _ h => h) (Ext.ite (split1_ext (le_trans (turns_le _ _ _) (by norm_num))) (Ext.ite (Ext.one fun _ h => h) Ext.id))
theorem pay_ext {rd p0 dict B S : ℕ} : Ext H G (pay rd p0 dict B S K H Z G s) := by
  unfold pay pay1 pay2; simp only [sel_eq]
  exact Ext.ite (Ext.ite (Ext.ite (Ext.one fun _ => mark_lb) Ext.id) (Ext.one fun _ h => h)) (Ext.one fun _ h => h)
theorem void_ext {few : ℕ} : Ext H G (void few K H Z G s) := by
  unfold void; simp only [sel_eq]
  exact Ext.ite (Ext.ite (Ext.ite (Ext.one fun _ h => h) Ext.id) (Ext.one fun _ h => h)) (Ext.one fun _ h => h)

/-! ## The third vertex -/

/-- what follows after the walk is one of the two continuations -/
theorem Ho.wlk_any {Q : Ag → Prop} {O a b : ℕ} {f : Ag} {k : ℕ → ℕ → Ag} (hf : Q f) (hk : ∀ q S, Q (k q S)) : ∀ m u y U q, Q (Ho.wlk O H a b f k m u y U q)
  | 0, _, _, _, _ => hf
  | m + 1, u, y, U, q => by
    rw [Ho.wlk_succ]
    split_ifs
    · exact hk _ _
    · exact hf
    · exact Ho.wlk_any hf hk m _ _ _ _
    · exact hf
theorem Ho.hole_any {Q : Ag → Prop} {a b q S : ℕ} {f : Ag} {k : ℕ → ℕ → Ag} (hf : Q f) (hk : ∀ q S, Q (k q S)) : Q (Ho.hole K H a b q S f k) := by
  unfold Ho.hole; rw [sel_eq]
  split_ifs
  · exact hk _ _
  · exact Ho.wlk_any hf (fun U q => hk q _) _ _ _ _ _

theorem freshH_mono {full al fa fb : ℕ} {f : Ag} (hr : RA P r) (hf : RA P f) : RA P (freshH full K H Z G s al a b c fa fb r f) := by
  unfold freshH; simp only [sel_eq, fc]
  split_ifs <;> first | exact hr | exact hf | exact add_mono hr

theorem tf_hat {a b c : ℕ} (ha : a < 64) (hb : b < 64) (hc : c < 64) (h : c ≠ 0) : tf (hp a b c) a b ≠ 0 := by
  rw [tf_eq ha hb, th_hp ha ha hc, if_pos ⟨rfl, rfl⟩]; exact h
theorem tf_or' {H M x y : ℕ} (h : tf M x y ≠ 0) : tf (H ||| M) x y ≠ 0 := by rw [Nat.or_comm]; exact tf_or h
/-- the darts of the new face -/
theorem tf_new {a b c : ℕ} (ha : a < 64) (hb : b < 64) (hc : c < 64) (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) : tf (hat3 a b c) a b ≠ 0 ∧ tf (hat3 a b c) b c ≠ 0 ∧ tf (hat3 a b c) c a ≠ 0 := by
  unfold hat3; rw [lor_eq, lor_eq]
  exact ⟨tf_or (tf_hat ha hb hc c0), tf_or' (tf_or (tf_hat hb hc ha a0)), tf_or' (tf_or' (tf_hat hc ha hb b0))⟩

/-- **A new label with the parity of `a`** -/
theorem Real.newH (R : Real T τ D cost n K H Z G s φ) (E : Quo T τ) (n31 : n ≤ 31) (hc : c < 64) (c2 : 2 ≤ c) (cn : c < 2 * n + 2) (nl : ¬ Lb G c) (hw : ∀ z, Lb G z → φ z ≠ w) (e : ℕ) (he : pr (c &&& 62) e) :
    ∃ φ', Real T τ D cost n K H Z (G ||| 3 <<< (256 + (c &&& 62))) s φ' ∧ (∀ z, Lb G z → φ' z = φ z) ∧ φ' e = w ∧ Lb (G ||| 3 <<< (256 + (c &&& 62))) e ∧
      ∀ z, Lb G z → Lb (G ||| 3 <<< (256 + (c &&& 62))) z := by
  rcases he with rfl | rfl
  · exact R.new E n31 hc c2 cn nl hw
  · obtain ⟨φ', R', old, wc, lc, up⟩ := R.new (w := τ w) E n31 hc c2 cn nl fun z h k => hw _ (R.part.anti z h).1 (by rw [(R.part.anti z h).2, k, E.inv])
    obtain ⟨h1, h2⟩ := R'.part.anti _ lc
    exact ⟨φ', R', old, by rw [h2, wc, E.inv], h1, up⟩

variable {clq : ℕ}
theorem tri3_bit (R : Real T τ D cost n K H Z G s φ) (hb : b < 64) (ha : a < 64) : (tri3 clq K H (lab G) a b).testBit y = true ↔ clq ≠ 0 ∧ Lb G y ∧ kn H a y ∧ kn H b y ∧ y ≠ tf H b a := by
  unfold tri3
  rw [sel_eq]
  by_cases h0 : clq = 0
  · rw [if_pos (beq_iff.mpr h0), Nat.zero_testBit]; simp [h0]
  rw [if_neg fun k => h0 (beq_iff.mp k)]
  have e : (H >>> (512 * a + 8 * b)) &&& 255 = tf H b a := by rw [tf_eq hb ha, th, fld, show 8 * (64 * a + b) = 512 * a + 8 * b by ring]; norm_num
  simp only [shr_eq, land_eq, shl_eq, nadd, nmul]
  rw [e, sub_bit, bit_one, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, lab_bit, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨l, h1, h2⟩, h3⟩
    exact ⟨h0, l, (R.around_bit ha l.1).mp h1, (R.around_bit hb l.1).mp h2, h3⟩
  · rintro ⟨-, l, h1, h2, h3⟩
    exact ⟨⟨l, (R.around_bit ha l.1).mpr h1, (R.around_bit hb l.1).mpr h2⟩, h3⟩

theorem faceH_ok (E : Env T τ C cost n) (Sp : T.Sphere) (Q : clq ≠ 0 → Clq T) {S q0 : ℕ} (h : RA (RlC T τ C.D cost n) (.cons K H Z G s r)) :
    RA (RlC T τ C.D cost n) (faceH clq C.p3 C.full S q0 K H Z G s r) := by
  unfold faceH face1H face2H
  simp only [fc]
  simp only [shr_eq, land_eq, nmul, nadd, sel_eq]
  have ha : (S >>> 3) &&& 63 < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
  have hb : (S >>> 9) &&& 63 < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
  generalize (S >>> 3) &&& 63 = a at *
  generalize (S >>> 9) &&& 63 = b at *
  generalize (S >>> 15) &&& 63 = c0
  split_ifs with h1 h2
  · exact h
  swap
  · exact h
  rw [beq_iff, bit_eq_zero] at h1
  have h2 : K.testBit (64 * b + a) = true := by rw [beq_iff, bit_eq_zero] at h2; simpa using h2
  unfold face3H
  rcases h with ⟨⟨φ, R⟩, Co⟩ | hr
  swap
  · -- the real state is below
    have rest : ∀ q S, RA (RlC T τ C.D cost n) (kidsW (fun c r => Bool.rec (motive := fun _ => Ag) r (add K H Z G s a b c 0 (Nat.xor 1 (bit (nearB K (lab G) b) c)) (Nat.xor 1 (bit (nearA K (lab G) a) c)) r)
        (Nat.beq (Nat.land (around K c) (opp C.p3 K (lab G) a b)) 0))
        (Bool.rec (motive := fun _ => Ag) r (freshH C.full K H Z G s (lab G) a b c0 (far K Z (lab G) a) (far K Z (lab G) b) r (Ag.cons K H Z G s r)) (Nat.beq (tri3 clq K H (lab G) a b) 0)) (Ag.cons K H Z G s r) 38 q S) := fun q S => by
      rw [kidsW_eq]
      have hf : RA (RlC T τ C.D cost n) (.cons K H Z G s r) := Or.inr hr
      refine kids_ok (fun c r hr => ?_) hf _ _ _ (Or.inl ?_)
      · rw [sel_eq]; split_ifs
        · exact add_mono hr
        · exact hr
      · rw [sel_eq]; split_ifs
        · exact freshH_mono hr (Or.inr hr)
        · exact hr
    exact Ho.hole_any (Q := RA (RlC T τ C.D cost n)) (Or.inr hr) rest
  have r1 := E.q.reg
  have k1 : tf H b a ≠ 0 := (R.cv_iff hb ha).mp h2
  have k0 : tf H a b = 0 := by
    by_contra k; rw [(R.cv_iff ha hb).mpr k] at h1; simp at h1
  have lb := (R.part.dom _ _ k1).1
  have la := (R.part.dom _ _ k1).2.1
  have e := r1.rev (R.part.edge _ _ k1).1
  have q := r1.corner e
  have kab : kn H a b := Or.inr k1
  -- a label that is adjacent to both ends
  have T3 : ∀ y, (tri3 clq K H (lab G) a b).testBit y = true → Lb G y ∧ T.turn (φ a) (φ b) = φ y := fun y hy => by
    obtain ⟨h0, ly, h3, h4, h5⟩ := (tri3_bit R hb ha).mp hy
    refine ⟨ly, (Q h0 (φ a) (φ b) (φ y) e (R.kn_edge r1 h4) (r1.rev (R.kn_edge r1 h3))).resolve_right fun k => h5 ?_⟩
    rw [(R.part.edge _ _ k1).2] at k
    exact R.part.inj _ _ ly (R.part.dom _ _ k1).2.2 k.symm
  have more : ∀ (M : ℕ) (x y : ℕ), tf H x y ≠ 0 → tf (H ||| M) x y ≠ 0 := fun M x y h => tf_or h
  rcases Ho.hole_ok R Sp Co (f := Ag.cons K H Z G s r) k1 k0 q0 (Bool.rec (motive := fun _ => ℕ) (Nat.land (cand Z (last Z G a (nearA K (lab G) a)) (last Z G b (nearB K (lab G) b)) (far K Z (lab G) a) (far K Z (lab G) b)) (tri3 clq K H (lab G) a b))
      (cand Z (last Z G a (nearA K (lab G) a)) (last Z G b (nearB K (lab G) b)) (far K Z (lab G) a) (far K Z (lab G) b)) (Nat.beq (tri3 clq K H (lab G) a b) 0))
      (fun q S => kidsW (fun c r => Bool.rec (motive := fun _ => Ag) r (add K H Z G s a b c 0 (Nat.xor 1 (bit (nearB K (lab G) b) c)) (Nat.xor 1 (bit (nearA K (lab G) a) c)) r)
        (Nat.beq (Nat.land (around K c) (opp C.p3 K (lab G) a b)) 0))
        (Bool.rec (motive := fun _ => Ag) r (freshH C.full K H Z G s (lab G) a b c0 (far K Z (lab G) a) (far K Z (lab G) b) r (Ag.cons K H Z G s r)) (Nat.beq (tri3 clq K H (lab G) a b) 0)) (Ag.cons K H Z G s r) 38 q S) with h | ⟨q', X', h, sub⟩
  · rw [h]; exact Or.inl ⟨⟨φ, R⟩, Co⟩
  rw [h, kidsW_eq]
  have mono : ∀ c r, RA (RlC T τ C.D cost n) r → RA (RlC T τ C.D cost n)
      (Bool.rec (motive := fun _ => Ag) r (add K H Z G s a b c 0 (Nat.xor 1 (bit (nearB K (lab G) b) c)) (Nat.xor 1 (bit (nearA K (lab G) a) c)) r)
        (Nat.beq (Nat.land (around K c) (opp C.p3 K (lab G) a b)) 0)) := fun c r hr => by
    rw [sel_eq]; split_ifs
    · exact add_mono hr
    · exact hr
  have hf : RA (RlC T τ C.D cost n) (.cons K H Z G s r) := Or.inl ⟨⟨φ, R⟩, Co⟩
  refine kids_ok mono hf _ _ _ ?_
  by_cases kw : ∃ c, Lb G c ∧ T.turn (φ a) (φ b) = φ c
  · obtain ⟨c, lc, hw⟩ := kw
    refine Or.inr ⟨c, sub c lc hw ?_, fun r => ?_⟩
    · have k := R.cand_bit E.q E.hD k1 k0 lc hw
      rw [sel_eq]; split_ifs with h0
      · exact k
      · rw [land_eq, Nat.testBit_and, k, Bool.true_and]
        obtain ⟨y, hy⟩ := Ho.ex_bit fun h => h0 (beq_iff.mpr h)
        obtain ⟨ly, hy'⟩ := T3 y hy
        rwa [R.part.inj _ _ lc ly (hw.symm.trans hy')]
    rw [hw] at q
    obtain ⟨z1, z2⟩ := R.part.free r1 la lb lc k0 e hw
    rw [land_eq, R.opp_zero E.q E.p3 la lb lc (r1.rev q.c.edge) q.b.edge]
    refine Or.inl ⟨⟨φ, R.add E.q E.D9 E.hD la lb lc k0 e hw (by rw [if_pos kab]) ?_ ?_⟩, Co.mono (more _) fun _ h => h⟩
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
    have no3 : tri3 clq K H (lab G) a b = 0 := by
      by_contra h0
      obtain ⟨y, hy⟩ := Ho.ex_bit h0
      exact kw ⟨y, T3 y hy⟩
    rw [sel_eq, if_pos (beq_iff.mpr no3)]
    have na := R.room r1 E.hD la (r1.rev q.c.edge) fun z hz => nl z (R.kn_lab hz).2
    have nb := R.room r1 E.hD lb q.b.edge fun z hz => nl z (R.kn_lab hz).2
    unfold freshH
    simp only [sel_eq, land_eq, shl_eq, lor_eq, nadd, fc]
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
    · exact Or.inl ⟨⟨φ, R⟩, Co⟩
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
      -- the label with the parity of `a`
      have ce : c ||| (a &&& 1) = c + a % 2 := by
        rw [Nat.and_one_is_mod, ev]
        rcases Nat.mod_two_eq_zero_or_one a with k | k <;> rw [k]
        · rw [Nat.or_zero, Nat.add_zero]
        · exact (by decide : ∀ k < 32, 2 * k ||| 1 = 2 * k + 1) (c / 2) (by omega)
      set c' := c ||| (a &&& 1) with hc'
      have ac : anti c = c + 1 := by rw [anti_eq, if_pos (by omega)]
      have he : pr (c &&& 62) c' := by
        rw [h62, pr, ac, ce]
        rcases Nat.mod_two_eq_zero_or_one a with k | k <;> rw [k]
        · exact Or.inl rfl
        · exact Or.inr rfl
      obtain ⟨φ', R', old, wc, lc, up⟩ := R.newH (w := T.turn (φ a) (φ b)) E.q E.n31 l62 cn.1 cn.2 nc nl c' he
      rw [h62] at R' lc up
      have oa := old a la
      have ob := old b lb
      have ncc : ¬ Lb G c' := fun h => by
        rw [h62] at he
        rcases he with k | k
        · rw [k] at h; exact nc h
        · rw [k] at h; exact nc ((R.lab_anti l62).mp h)
      refine Or.inl ⟨⟨φ', R'.add E.q E.D9 E.hD (up a la) (up b lb) lc k0 (by rw [oa, ob]; exact e) (by rw [oa, ob, wc]) (by rw [if_pos kab]) ?_ ?_⟩, ?_⟩
      · rw [if_neg fun h => ncc (R.kn_lab h).2]
      · rw [if_neg fun h => ncc (R.kn_lab h).1]
      · have a2 := (R.part.lt a la).1
        have b2 := (R.part.lt b lb).1
        have c6 := lc.1
        have la' := (R.part.anti a la).1
        have lb' := (R.part.anti b lb).1
        have a2' := (R.part.lt _ la').1
        have b2' := (R.part.lt _ lb').1
        have c1 : c' ≠ 0 := by omega
        have c1' : anti c' ≠ 0 := by have := anti_eq (x := c'); split_ifs at this <;> omega
        have f1 := tf_new la.1 lb.1 c6 (by omega) (by omega) c1
        have f2 := tf_new lb'.1 la'.1 (anti_lt c6) (by omega) (by omega) c1'
        refine Co.new (a := a) (b := b) (c := c') (more _) (fun x hx => ?_) la la' (by rw [ce]; omega) (tf_or' (tf_or f1.2.2)) (tf_or' (tf_or f1.2.1)) (tf_or' (tf_or' f2.2.1))
        obtain ⟨x6, hx⟩ := hx
        rw [Nat.testBit_or, Bool.or_eq_true, bit_three, decide_eq_true_eq] at hx
        rcases hx with hx | hx
        · exact Or.inl ⟨x6, hx⟩
        · right
          have := anti_eq (x := c')
          split_ifs at this <;> omega
    · exact Or.inl ⟨⟨φ, R⟩, Co⟩

/-! ## The loop -/

variable {ok : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {Goal : Prop}

theorem stepH_ok (E : Env T τ C cost n) (Sp : T.Sphere) (Q : clq ≠ 0 → Clq T) (hok : ∀ i K H Z G s φ, ok i K H Z G s = true → Real T τ C.D cost n K H Z G s φ → Goal) {S : ℕ}
    (h : RA (RlC T τ C.D cost n) (.cons K H Z G s r)) : Goal ∨ RA (RlC T τ C.D cost n) (stepH clq C ok S K H Z G s r) := by
  have l3 : ∀ m, (S >>> m) &&& 63 < 64 := fun m => Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
  unfold stepH step1H step2H step3H
  simp only [sel_eq, shr_eq, land_eq, fc]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · exact Or.inr (faceH_ok E Sp Q h)
  · rcases h with ⟨⟨φ, R⟩, -⟩ | h
    · exact Or.inl (hok _ _ _ _ _ _ φ h3 R)
    · exact Or.inr h
  · exact Or.inr h
  · exact Or.inr (clo_ext.keep (fun r h => clo_ok E (l3 _) (l3 _) h) h)
  · exact Or.inr ((split_ext fun d hd => by have := E.dD d hd; have := E.D9; omega).keep (fun r h => split_ok E (l3 _) h) h)
  · exact Or.inr (pay_ext.keep (fun r h => pay_ok E h) h)
  · exact Or.inr (void_ext.keep (fun r h => void_ok E h) h)
  · exact Or.inr (faceH_ok E Sp Q h)
  · exact Or.inr h

theorem goH_ok (E : Env T τ C cost n) (Sp : T.Sphere) (Q : clq ≠ 0 → Clq T) (hok : ∀ i K H Z G s φ, ok i K H Z G s = true → Real T τ C.D cost n K H Z G s φ → Goal) :
    ∀ f S A, RA (RlC T τ C.D cost n) A → Goal ∨ RA (RlC T τ C.D cost n) (goH clq C ok f S A)
  | 0, _, _, h => Or.inr h
  | f + 1, S, .nil, h => absurd h id
  | f + 1, S, .cons K H Z G s r, h => by
    rcases stepH_ok E Sp Q hok (S := S &&& 115792089237316195423570985008687907853269984665640564039457584007913129639935) h with g | h
    · exact Or.inl g
    · exact goH_ok E Sp Q hok f _ _ h
theorem runsH_ok (E : Env T τ C cost n) (Sp : T.Sphere) (Q : clq ≠ 0 → Clq T) (hok : ∀ i K H Z G s φ, ok i K H Z G s = true → Real T τ C.D cost n K H Z G s φ → Goal) :
    ∀ L A, RA (RlC T τ C.D cost n) A → Goal ∨ RA (RlC T τ C.D cost n) (runsH clq C ok L A)
  | [], _, h => Or.inr h
  | S :: L, .nil, h => absurd h id
  | S :: L, .cons K H Z G s r, h => by
    rcases goH_ok E Sp Q hok 50 S _ h with g | h
    · exact Or.inl g
    · exact runsH_ok E Sp Q hok L _ h

theorem connA_ok : ∀ A : Ag, connA A = true → RA (Rl T τ D cost n) A → RA (RlC T τ D cost n) A
  | .nil, _, h => h
  | .cons K H Z G s r, c, h => by
    have c : Ho.connB K G = true ∧ connA r = true := and2_iff'.mp c
    rcases h with ⟨φ, R⟩ | h
    · exact Or.inl ⟨⟨φ, R⟩, Ho.connB_ok R c.1⟩
    · exact Or.inr (connA_ok r c.2 h)

/-- **Soundness of the search** -/
theorem searchH_ok (E : Env T τ C cost n) (Sp : T.Sphere) (Q : clq ≠ 0 → Clq T) (hok : ∀ i K H Z G s φ, ok i K H Z G s = true → Real T τ C.D cost n K H Z G s φ → Goal) {L : List ℕ} {A : Ag}
    (h : unitH clq C ok L A = true) (hA : RA (Rl T τ C.D cost n) A) : Goal := by
  obtain ⟨h0, h⟩ := and2_iff'.mp h
  rcases runsH_ok E Sp Q hok L A (connA_ok A h0 hA) with g | k
  · exact g
  · cases e : runsH clq C ok L A with
    | nil => rw [e] at k; exact absurd k id
    | cons K H Z G s r => rw [e] at h; exact absurd h (by simp [isNil])
end Lines.Gen

namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair
variable {N n : ℕ} {T : Atlas N} {M E len Z0 G0 : ℕ} {C C' : Cls} {Goal : Prop} [NeZero N] {h : N = n + n} {D : ℕ} {cost cost' : Fin N → ℕ} {K H Z G s clq : ℕ} {φ : ℕ → Fin N}

/-- **Soundness of a unit with typed exits** -/
theorem unitH_ok (V : Env T (tau h) C cost n) (Sp : T.Sphere) (Q : clq ≠ 0 → Clq T) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * N) (good : ∀ m < len, distinct 0 (dcode (full h (triQ N n (mapF n M m)))) = true)
    (goal : ∀ m < len, ∀ σ, Comm h σ → Shows T σ (full h (triQ N n (mapF n M m))) → Goal) {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hX : ∀ t o K H Z G s φ, X t o K H Z G s = true → Real T (tau h) C.D cost n K H Z G s φ → Goal) {cs : List Cut} {L : List ℕ} {A : Ag}
    (u : unitH clq C (okT n C.full M len E cs X) L A = true) (dead : ∀ c ∈ cs, Dead T (tau h) C.D cost n Goal (cutA c)) : Dead T (tau h) C.D cost n Goal A := by
  refine searchH_ok V Sp Q (fun i K H Z G s φ ok R => ?_) u
  unfold okT at ok
  rw [sel_eq, sel_eq] at ok
  split_ifs at ok
  · obtain ⟨m, hm, σ, h1, h2⟩ := isMapT_ok V.q V.n31 V.full deg R good ok
    exact goal m hm σ h1 h2
  · exact hX _ _ _ _ _ _ _ _ ok R
  · obtain ⟨c, hc, e⟩ := anyCut_ok ok
    exact dead c hc (by rw [e]; exact Or.inl ⟨φ, R⟩)
end Lines.Gen
