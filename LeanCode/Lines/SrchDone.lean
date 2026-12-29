import Lines.SrchJoin
import Lines.GenForbid
import Lines.GenForbidF
import Lines.SrchDoneK
import Lines.SrchFam

/-! # A finished state is a small map for all later states

A state of the search is a part of the triangulation: faces and degrees. If it is finished with the goal `J` (every triangulation that contains it satisfies `J`), then a later state that contains the same part is finished, too. So a finished
state is used like a small map that does not occur: `TabG`: every small map of the table does not occur or leads to `J`, `ex_done`: the exits N with such a table. `made`: the state `c` is what the functions of the engine
make from the faces and degrees of the small map `p`, whose label `x` is the label `x + 2` of the state; `made_ok`: then a triangulation that contains `p` contains the state `c`. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Forbid
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)}
variable {D n K H Z G s Z0 G0 : ℕ} {cost : Fin N → ℕ} {φ : ℕ → Fin N} {a b c x y z d p q m : ℕ} {w v u : Fin N} {C : Cls} {A r : Ag}

/-- the labels `2 … 2 d + 3` for different vertices -/
theorem start_gen (E : Env T τ C cost n) (S : Start T C.D Z0 G0) (inj : ∀ x y, 2 ≤ x → x < 2 * d + 4 → 2 ≤ y → y < 2 * d + 4 → φ x = φ y → x = y)
    (an' : ∀ x, 2 ≤ x → x < 2 * d + 4 → φ (anti x) = τ (φ x)) : At T τ C.D cost n d φ (start d Z0 G0) := by
  -- the labels are different vertices, so `d` is smaller than `n`
  have dn : 2 * d + 4 ≤ 2 * n + 2 := by
    have := card_le_card_of_injOn (s := Ico 2 (2 * d + 4)) (t := (univ : Finset (Fin N))) φ (fun _ _ => by simp) fun x hx y hy h => by
      have hx := mem_Ico.mp (mem_coe.mp hx); have hy := mem_Ico.mp (mem_coe.mp hy)
      exact inj x y hx.1 hx.2 hy.1 hy.2 h
    rw [Nat.card_Ico, card_univ, Fintype.card_fin] at this
    have := E.N2; omega
  have n31 := E.n31
  set G := G0 ||| ((1 <<< (2 * d + 4)) - 4) <<< 256 with hG
  have lb : ∀ q, (((1 <<< (2 * d + 4)) - 4) <<< 256).testBit q = decide (258 ≤ q ∧ q < 2 * d + 260) := fun q => by
    have e4 : (1 <<< (2 * d + 4)) - 4 = (2 ^ (2 * d + 2) - 1) <<< 2 := by
      rw [Nat.one_shiftLeft, Nat.shiftLeft_eq, Nat.sub_mul, ← pow_add]
    rw [e4, ← Nat.shiftLeft_add, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, ← Bool.decide_and]
    apply decide_eq_decide.mpr; omega
  have gb : ∀ q, G.testBit q = (G0.testBit q || decide (258 ≤ q ∧ q < 2 * d + 260)) := fun q => by rw [hG, Nat.testBit_or, lb]
  have L : ∀ x, Lb G x ↔ 2 ≤ x ∧ x < 2 * d + 4 := fun x => by
    unfold Lb
    by_cases h : x < 64
    · rw [gb, S.low _ (by omega), Bool.false_or, decide_eq_true_eq]; omega
    · constructor
      · exact fun k => absurd k.1 h
      · intro k; omega
  have dz : ∀ y < 64, dig G y = 0 := fun y hy => by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.zero_testBit]
    by_cases h : i < 4
    · rw [dig_fld, fld_bit h, gb, S.low _ (by omega), decide_eq_false (by omega)]; rfl
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le dig_lt (show 2 ^ 4 ≤ 2 ^ i from Nat.pow_le_pow_right (by norm_num) (by omega)))
  have an : ∀ x, 2 ≤ x ∧ x < 2 * d + 4 → 2 ≤ anti x ∧ anti x < 2 * d + 4 := fun x h => by rw [anti_eq]; split_ifs <;> omega
  refine ⟨0, 0, Z0, G, 0, ?_, ⟨⟨fun x h => ⟨((L x).mp h).1, h.1⟩, fun x y hx hy h => ?_, fun x h => ?_, fun x y h => absurd tf_zero h, fun x y h => absurd tf_zero h, fun x y h => absurd tf_zero h,
    fun x y h => absurd tf_zero h⟩, fun x h => by have := (L x).mp h; omega, fun x hx y hy => ?_, fun j hj y hy => ?_, fun x hx h => absurd (dz x hx) h, fun x hx => by rw [dz x hx, dz _ (anti_lt hx)],
    fun e he j hj h => ?_, fun x hx => ?_, by simp⟩, fun x h1 h2 => (L x).mpr ⟨h1, h2⟩⟩
  · unfold start; simp only [lor_eq, shl_eq, nmul, nadd, nsub]; rfl
  · have hx := (L x).mp hx; have hy := (L y).mp hy
    exact inj x y hx.1 hx.2 hy.1 hy.2 h
  · exact ⟨(L _).mpr (an x ((L x).mp h)), an' x ((L x).mp h).1 ((L x).mp h).2⟩
  · rw [tf_zero]; unfold cv cv2; simp
  · rw [S.rooms j hj y hy, decide_eq_true_eq]
    have g0 : gn 0 y = 0 := by unfold gn ks; rw [card_eq_zero]; exact filter_eq_empty_iff.mpr fun z _ h => by unfold kn at h; rw [tf_zero, tf_zero] at h; simp at h
    unfold fd; rw [if_pos (dz y hy), g0, Nat.add_zero]
  · rw [gb, decide_eq_false (by omega), Bool.or_false] at h
    exact lt_of_lt_of_le (S.num e he j hj h) (Nat.le_add_right _ _)
  · have := anti_lt hx
    rw [gb, gb, S.low _ (by omega), S.low _ (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]

theorem vs_bit : ∀ {l : List (ℕ × ℕ × ℕ)} {v : ℕ}, (vs l).testBit v = true ↔ ∃ f ∈ l, f.1 / 2 = v ∨ f.2.1 / 2 = v ∨ f.2.2 / 2 = v
  | [], v => by show (0 : ℕ).testBit v = true ↔ _; simp
  | f :: l, v => by
    have ih := vs_bit (l := l) (v := v)
    show ((1 <<< (f.1 / 2) ||| (1 <<< (f.2.1 / 2) ||| 1 <<< (f.2.2 / 2))) ||| vs l).testBit v = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, List.exists_mem_cons_iff]
    refine or_congr_left ?_
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
theorem small_ok {k : ℕ} : ∀ {l : List (ℕ × ℕ)}, small k l = true → ∀ q ∈ l, q.1 < k
  | [], _ => by simp
  | q :: l, h => by
    have h := and2_iff'.mp (show Tammes.FaceK.and2 (Nat.blt q.1 k) (small k l) = true from h)
    exact List.forall_mem_cons.mpr ⟨by simpa [Nat.blt_eq] using h.1, small_ok h.2⟩

theorem anti2 (x : ℕ) : anti (x + 2) = anti x + 2 := by rw [anti_eq, anti_eq]; split_ifs <;> omega
theorem lab_all {p : Pat} {m : ℕ} (h : ∀ v ≤ m, ∃ f ∈ p.faces, f.1 / 2 = v ∨ f.2.1 / 2 = v ∨ f.2.2 / 2 = v) {x : ℕ} (hx : x < 2 * m + 2) : Lab p x := by
  obtain ⟨f, hf, e⟩ := h (x / 2) (by omega)
  have two : ∀ y, y / 2 = x / 2 → x = y ∨ x = anti y := fun y e => by rw [anti_eq]; split_ifs <;> omega
  refine ⟨f, hf, ?_⟩
  rcases e with e | e | e <;> rcases two _ e with h | h <;> simp [h]

theorem putD_ok (E : Env T τ C cost n) : ∀ (l : List (ℕ × ℕ)) {A : Ag}, At T τ C.D cost n d φ A → (∀ q ∈ l, q.1 < 2 * d + 2 ∧ (T.nbr (φ (q.1 + 2))).card = q.2) → At T τ C.D cost n d φ (putD C.D l A)
  | [], _, h, _ => h
  | q :: l, _, h, k => putD_ok E l (setA_ok E (x := q.1 + 2) h (by omega) (by have := (k q (by simp)).1; omega) (Or.inr (k q (by simp)).2.symm)) fun q' m => k q' (List.mem_cons_of_mem _ m)
theorem putF_ok (E : Env T τ C cost n) : ∀ (l : List (ℕ × ℕ × ℕ)) {A : Ag}, At T τ C.D cost n d φ A →
    (∀ f ∈ l, (f.1 < 2 * d + 2 ∧ f.2.1 < 2 * d + 2 ∧ f.2.2 < 2 * d + 2) ∧ T.Tri (φ (f.1 + 2)) (φ (f.2.1 + 2)) (φ (f.2.2 + 2))) → At T τ C.D cost n d φ (putF l A)
  | [], _, h, _ => h
  | f :: l, _, h, k => by
    obtain ⟨⟨h1, h2, h3⟩, t⟩ := k f (by simp)
    exact putF_ok E l (addC_ok E (a := f.1 + 2) (b := f.2.1 + 2) (c := f.2.2 + 2) h ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ t.a.edge t.a.next) fun f' m => k f' (List.mem_cons_of_mem _ m)

/-- **A triangulation that contains the small map contains the state.** -/
theorem made_ok (E : Env T τ C cost n) (S : Start T C.D Z0 G0) {m : ℕ} {p : Pat} {c : Cut} (ok : made C.D Z0 G0 m p c = true) {ψ : ℕ → Fin N} (e : Embeds T τ p ψ) : ∃ φ, Real T τ C.D cost n c.K c.H c.Z c.G c.s φ := by
  have ok := and2_iff'.mp ok
  have hd := small_ok (and2_iff'.mp ok.2).1
  have eq := (and2_iff'.mp ok.2).2
  have ev : vs p.faces = 2 ^ (m + 1) - 1 := by have := beq_iff.mp ok.1; rw [this, ← Nat.one_shiftLeft]; rfl
  have hv : ∀ v, (∃ f ∈ p.faces, f.1 / 2 = v ∨ f.2.1 / 2 = v ∨ f.2.2 / 2 = v) ↔ v < m + 1 := fun v => by rw [← vs_bit, ev, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  have hf : ∀ f ∈ p.faces, f.1 < 2 * m + 2 ∧ f.2.1 < 2 * m + 2 ∧ f.2.2 < 2 * m + 2 := fun f h =>
    ⟨by have := (hv (f.1 / 2)).mp ⟨f, h, Or.inl rfl⟩; omega, by have := (hv (f.2.1 / 2)).mp ⟨f, h, Or.inr (Or.inl rfl)⟩; omega, by have := (hv (f.2.2 / 2)).mp ⟨f, h, Or.inr (Or.inr rfl)⟩; omega⟩
  have lab : ∀ x < 2 * m + 2, Lab p x := fun x hx => lab_all (fun v hv' => (hv v).mpr (by omega)) hx
  have h1 : At T τ C.D cost n m (fun x => ψ (x - 2)) (start m Z0 G0) := start_gen E S
    (fun x y x2 hx y2 hy h => by have := e.inj _ _ (lab (x - 2) (by omega)) (lab (y - 2) (by omega)) h; omega)
    fun x x2 hx => by
      obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' x2
      show ψ (anti (x + 2) - 2) = τ (ψ (x + 2 - 2))
      rw [anti2, Nat.add_sub_cancel, Nat.add_sub_cancel]
      exact e.anti _ (lab x (by omega))
  have h2 := putD_ok E p.degs h1 fun q hq => ⟨hd q hq, e.deg q hq⟩
  have h3 := putF_ok E p.faces h2 fun f h => ⟨hf f h, e.face f h⟩
  obtain ⟨K, H, Z, G, s, q, R, -⟩ := h3
  rw [q] at eq
  have eq := (and2_iff'.mp (show Tammes.FaceK.and2 (isCut c K H Z G s) (isNil Ag.nil) = true from eq)).1
  unfold isCut at eq
  simp only [and2_iff', beq_iff] at eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
  exact ⟨_, R⟩

/-- the small maps of the table do not occur, or `J` holds -/
def TabG (T : Atlas N) (τ : Equiv.Perm (Fin N)) (P len : ℕ) (J : Prop) : Prop := ∀ j < len, ∀ ψ, Embeds T τ (patAt P j) ψ → J
end Lines.Gen

namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas Lines.Gen
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {D n K H Z G s : ℕ} {cost : Fin N → ℕ} {φ : ℕ → Fin N}
theorem exitNF_goal {PT len : ℕ} (hn : n ≤ 30) (reg : T.Regular) {Goal : Prop} (tab : TabG T τ PT len Goal) {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hX : ∀ E t o K H Z G s φ, X E t o K H Z G s = true → Real T τ D cost n K H Z G s φ → Goal) {E t o : ℕ} (ok : exitNF PT len X E t o K H Z G s = true) (R : Real T τ D cost n K H Z G s φ) : Goal := by
  unfold exitNF at ok
  rw [sel_eq] at ok
  split_ifs at ok
  · simp only [Fa.force_eq, and2_iff'] at ok
    obtain ⟨ψ, h⟩ := Fa.okF_embeds (Nat.mod_lt _ (by norm_num)) hn reg R ok.2
    exact tab _ (by simpa [Nat.blt_eq] using ok.1) ψ h
  · exact hX _ _ _ _ _ _ _ _ _ ok R
end Lines.Forbid

namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Forbid
variable {N n : ℕ} [NeZero N] {h : N = n + n} {Goal : Atlas N → Prop} {T : Atlas N} {D : ℕ} {cost : Fin N → ℕ}
omit [NeZero N] in
/-- **The exits N with small maps that do not occur or are finished** -/
theorem ex_done {P len : ℕ} {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hn : n ≤ 30) (reg : T.Regular) (tab : TabG T (tau h) P len (Goal T)) (ex : ExOk h Goal X T D cost) : ExOk h Goal (exitNF P len X) T D cost :=
  fun _ _ _ _ _ _ _ _ _ ok R => exitNF_goal hn reg tab ex ok R
/-- a finished state as a small map -/
theorem done_tab {C : Cls} {M len Z0 G0 m : ℕ} {G : Prop} {p : Pat} {c : Cut} (x : Ctx h T C (fun _ => 0) M len Z0 G0 G) (ok : made C.D Z0 G0 m p c = true) (f : Fd h T C.D G (cutA c)) {ψ : ℕ → Fin N} (e : Embeds T (tau h) p ψ) : G := by
  obtain ⟨φ, R⟩ := made_ok x.env x.start ok e
  exact f (Or.inl ⟨φ, R⟩)
end Lines.Gen
end
#print axioms Lines.Gen.ex_done
#print axioms Lines.Gen.done_tab
