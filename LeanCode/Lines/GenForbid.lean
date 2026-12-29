import Lines.GenForbidK
import Lines.Forbid
import Lines.GenSet
import Lines.GenExit

/-! # Exit N of the search: soundness

`okN_embeds`: the test shows that the small map (or its mirror image) is a part of the triangulation. `exitN_sound`: a state with an exit N is impossible if no small map of the table occurs. -/

noncomputable section
namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas Lines.Gen Finset
variable {N n : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {D : ℕ} {cost : Fin N → ℕ} {K H Z G s L v m r W U w x y : ℕ} {φ : ℕ → Fin N}

theorem img_eq : img L x = ((L >>> (6 * (x / 2))) % 64) ^^^ (x % 2) := rfl
theorem img_lt : img L x < 64 := by
  rw [img_eq]
  exact Nat.xor_lt_two_pow (n := 6) (Nat.mod_lt _ (by norm_num)) (by omega)
theorem anti_xor (a : ℕ) : anti a = a ^^^ 1 := rfl
theorem img_anti : img L (anti x) = anti (img L x) := by
  rw [img_eq, img_eq, anti_xor ((_ : ℕ) ^^^ (x % 2)), Nat.xor_assoc]
  have h1 : anti x / 2 = x / 2 := by rw [anti_eq]; split_ifs <;> omega
  have h2 : anti x % 2 = x % 2 ^^^ 1 := by
    rw [anti_eq]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [if_pos h, h, Nat.zero_xor]; omega
    · rw [if_neg (by omega), h, Nat.xor_self]; omega
  rw [h1, h2]
theorem img_half : img L x / 2 = (L >>> (6 * (x / 2))) % 64 / 2 := by
  rw [img_eq]
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [h, Nat.xor_zero]
  · rw [h, ← anti_xor, anti_eq]; split_ifs <;> omega
theorem img_mod (h : img L x = img L y) (h' : x / 2 = y / 2) : x = y := by
  rw [img_eq, img_eq, h'] at h
  have := Nat.xor_right_injective h
  omega

theorem disK_ok : ∀ (r : ℕ) {L U : ℕ}, disK r L U = true → (∀ i < r, U.testBit ((L >>> (6 * i)) % 64 / 2) = false) ∧ ∀ i < r, ∀ j < r, (L >>> (6 * i)) % 64 / 2 = (L >>> (6 * j)) % 64 / 2 → i = j := by
  intro r
  induction r with
  | zero => intro L U _; exact ⟨fun i h => absurd h (by omega), fun i h => absurd h (by omega)⟩
  | succ r ih =>
    intro L U h
    have h' : Tammes.FaceK.and2 (Nat.beq ((U >>> (L % 64 / 2)) % 2) 0) (disK r (L >>> 6) (U ||| (1 <<< (L % 64 / 2)))) = true := h
    rw [and2_iff', beq_iff] at h'
    obtain ⟨a, b⟩ := h'
    obtain ⟨c, d⟩ := ih b
    have sh : ∀ i, L >>> 6 >>> (6 * i) = L >>> (6 * (i + 1)) := fun i => by rw [← Nat.shiftRight_add]; congr 1; ring
    have z : U.testBit (L % 64 / 2) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, a]; rfl
    have e0 : L >>> (6 * 0) = L := by simp
    have c' : ∀ i < r, U.testBit ((L >>> (6 * (i + 1))) % 64 / 2) = false ∧ (L >>> (6 * (i + 1))) % 64 / 2 ≠ L % 64 / 2 := fun i hi => by
      have := c i hi
      rw [sh, Nat.testBit_or, Bool.or_eq_false_iff] at this
      refine ⟨this.1, fun e => ?_⟩
      have q := this.2
      rw [e, Nat.one_shiftLeft, Nat.testBit_two_pow_self] at q
      exact absurd q (by simp)
    refine ⟨fun i hi => ?_, fun i hi j hj e => ?_⟩
    · rcases i with _ | i
      · rw [e0]; exact z
      · exact (c' i (by omega)).1
    · rcases i with _ | i <;> rcases j with _ | j
      · rfl
      · rw [e0] at e; exact absurd e.symm (c' j (by omega)).2
      · rw [e0] at e; exact absurd e (c' i (by omega)).2
      · have := d i (by omega) j (by omega) (by rw [sh, sh]; exact e)
        omega

/-- the face `(a, b, t)` of the small map is known in the state -/
def Kn (L H v a b t : ℕ) : Prop := (a < v ∧ b < v ∧ t < v) ∧ tf H (img L a) (img L b) = img L t ∧ img L t ≠ 0
theorem faceK_ok {a b t : ℕ} (h : faceK L H v a b t = true) : Kn L H v a b t := by
  have h' : Tammes.FaceK.and2 (Tammes.FaceK.and2 (Nat.blt a v) (Tammes.FaceK.and2 (Nat.blt b v) (Nat.blt t v)))
      (Tammes.FaceK.and2 (Nat.blt 0 ((H >>> (8 * (64 * img L b + img L a))) % 256)) (Nat.beq ((H >>> (8 * (64 * img L b + img L a))) % 256) (img L t))) = true := h
  simp only [and2_iff', beq_iff, Nat.blt_eq] at h'
  refine ⟨h'.1, ?_, by rw [← h'.2.2]; omega⟩
  rw [tf_eq img_lt img_lt, ← h'.2.2]
  unfold th fld
  exact Nat.and_two_pow_sub_one_eq_mod _ 8
theorem facesOK_ok : ∀ (r : ℕ) {W : ℕ}, facesOK L H v m r W = true → ∀ f ∈ facesK r W, if m = 0 then Kn L H v f.1 f.2.1 f.2.2 else Kn L H v f.2.1 f.1 f.2.2 := by
  intro r
  induction r with
  | zero => intro W _ f hf; exact absurd hf (by simp [facesK])
  | succ r ih =>
    intro W h f hf
    have h' : Tammes.FaceK.and2 (Bool.rec (motive := fun _ => Bool) (faceK L H v ((W >>> 6) % 64) (W % 64) ((W >>> 12) % 64)) (faceK L H v (W % 64) ((W >>> 6) % 64) ((W >>> 12) % 64)) (Nat.beq m 0))
        (facesOK L H v m r (W >>> 18)) = true := h
    rw [and2_iff'] at h'
    have hf' : f ∈ (W % 64, (W >>> 6) % 64, (W >>> 12) % 64) :: facesK r (W >>> 18) := hf
    rcases List.mem_cons.mp hf' with rfl | hf'
    · have q := h'.1
      rw [sel_eq] at q
      by_cases z : m = 0
      · rw [if_pos ((beq_iff).mpr z)] at q; rw [if_pos z]; exact faceK_ok q
      · rw [if_neg (fun e => z (beq_iff.mp e))] at q; rw [if_neg z]; exact faceK_ok q
    · exact ih h'.2 f hf'
theorem degsOK_ok : ∀ (r : ℕ) {W : ℕ}, degsOK L G v r W = true → ∀ q ∈ degsK r W, q.1 < v ∧ q.2 ≠ 0 ∧ dig G (img L q.1) = q.2 := by
  intro r
  induction r with
  | zero => intro W _ f hf; exact absurd hf (by simp [degsK])
  | succ r ih =>
    intro W h f hf
    have h' : Tammes.FaceK.and2 (Tammes.FaceK.and2 (Nat.blt (W % 64) v) (Tammes.FaceK.and2 (Nat.blt 0 ((W >>> 6) % 16)) (Nat.beq (dig G (img L (W % 64))) ((W >>> 6) % 16)))) (degsOK L G v r (W >>> 10)) = true := h
    simp only [and2_iff', beq_iff, Nat.blt_eq] at h'
    have hf' : f ∈ (W % 64, (W >>> 6) % 16) :: degsK r (W >>> 10) := hf
    rcases List.mem_cons.mp hf' with rfl | hf'
    · exact ⟨h'.1.1, by have := h'.1.2.1; show (W >>> 6) % 16 ≠ 0; omega, h'.1.2.2⟩
    · exact ih h'.2 f hf'

theorem Lab.lt {p : Pat} {v : ℕ} (h : ∀ f ∈ p.faces, f.1 < 2 * v ∧ f.2.1 < 2 * v ∧ f.2.2 < 2 * v) {a : ℕ} (ha : Lab p a) : a < 2 * v := by
  have an : ∀ x < 2 * v, anti x < 2 * v := fun x hx => by rw [anti_eq]; split_ifs <;> omega
  obtain ⟨f, hf, q⟩ := ha
  obtain ⟨h1, h2, h3⟩ := h f hf
  rcases q with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1, h2, h3, an _ h1, an _ h2, an _ h3]

/-- the small map `p` with known faces, injective labels and right degrees is a part of `T`; a label `a` of the small map is the label `I a` of the state -/
theorem embeds_of (reg : T.Regular) (R : Real T τ D cost n K H Z G s φ) {p : Pat} {I : ℕ → ℕ} (I64 : ∀ a, I a < 64) (Ia : ∀ a, I (anti a) = anti (I a)) (Ii : ∀ a < 2 * v, ∀ b < 2 * v, I a = I b → a = b)
    (hf : ∀ f ∈ p.faces, (f.1 < 2 * v ∧ f.2.1 < 2 * v ∧ f.2.2 < 2 * v) ∧ tf H (I f.1) (I f.2.1) = I f.2.2 ∧ I f.2.2 ≠ 0)
    (hd : ∀ q ∈ p.degs, q.2 ≠ 0 ∧ dig G (I q.1) = q.2) : Embeds T τ p (fun a => φ (I a)) := by
  have lab : ∀ a, Lab p a → a < 2 * v ∧ Lb G (I a) := fun a ha => by
    refine ⟨Lab.lt (fun f h => (hf f h).1) ha, ?_⟩
    obtain ⟨f, h, q⟩ := ha
    obtain ⟨-, t, nz⟩ := hf f h
    have d := R.part.dom _ _ (t.trans_ne nz)
    rw [t] at d
    have an : ∀ x, Lb G (I x) → Lb G (I (anti x)) := fun x hx => by rw [Ia]; exact (R.part.anti _ hx).1
    rcases q with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [d.1, d.2.1, d.2.2, an _ d.1, an _ d.2.1, an _ d.2.2]
  refine ⟨fun a b ha hb e => Ii _ (lab a ha).1 _ (lab b hb).1 (R.part.inj _ _ (lab a ha).2 (lab b hb).2 e), fun a ha => ?_, fun f h => ?_, fun q hq => ?_⟩
  · show φ (I (anti a)) = _
    rw [Ia]; exact (R.part.anti _ (lab a ha).2).2
  · obtain ⟨-, t, nz⟩ := hf f h
    obtain ⟨ed, tu⟩ := R.part.edge _ _ (t.trans_ne nz)
    rw [t] at tu
    show T.Tri (φ (I f.1)) (φ (I f.2.1)) (φ (I f.2.2))
    exact tu ▸ reg.corner ed
  · obtain ⟨nz, e⟩ := hd q hq
    exact ((R.dg _ (I64 _) (e.trans_ne nz)).2).trans e

theorem okN_embeds (reg : T.Regular) (R : Real T τ D cost n K H Z G s φ) (ok : okN w m L H G = true) : ∃ ψ, Embeds T τ (patK w) ψ := by
  have ok' : Tammes.FaceK.and2 (disK ((w >>> 16) % 256) L 0) (Tammes.FaceK.and2 (facesOK L H (2 * ((w >>> 16) % 256)) m (w % 256) (w >>> 24))
      (degsOK L G (2 * ((w >>> 16) % 256)) ((w >>> 8) % 256) (w >>> (24 + 18 * (w % 256))))) = true := ok
  rw [and2_iff', and2_iff'] at ok'
  obtain ⟨a, b, c⟩ := ok'
  have b' := facesOK_ok _ b
  have c' := degsOK_ok _ c
  have inj : ∀ a < 2 * ((w >>> 16) % 256), ∀ b < 2 * ((w >>> 16) % 256), img L a = img L b → a = b := fun x hx y hy e =>
    img_mod e ((disK_ok _ a).2 _ (by omega) _ (by omega) (by rw [← img_half, ← img_half, e]))
  by_cases z : m = 0
  · simp only [if_pos z] at b'
    exact ⟨_, embeds_of (I := img L) reg R (fun _ => img_lt) (fun _ => img_anti) inj b' fun q hq => (c' q hq).2⟩
  · -- the mirror image is the small map read with the opposite labels: the antipodal map turns the orientation
    simp only [if_neg z] at b'
    refine ⟨_, embeds_of (I := fun x => anti (img L x)) reg R (fun _ => anti_lt img_lt) (fun x => by rw [img_anti]) (fun x hx y hy e => inj x hx y hy (anti_inj.mp e)) (fun f hf => ?_) fun q hq => ?_⟩
    · obtain ⟨⟨h1, h2, h3⟩, t, nz⟩ := b' f hf
      have sy := R.part.sym _ _ (t.trans_ne nz)
      rw [t] at sy
      refine ⟨⟨h2, h1, h3⟩, sy, fun e => ?_⟩
      have d := (R.part.dom _ _ (t.trans_ne nz)).2.2
      rw [t] at d
      have := (R.part.lt _ (R.part.anti _ d).1).1
      omega
    · exact ⟨(c' q hq).2.1, (R.dga _ img_lt).trans (c' q hq).2.2⟩

/-- **Soundness of the exits N.** `tab`: no small map of the table occurs. -/
theorem exitN_sound1 {PT len : ℕ} (reg : T.Regular) (tab : ∀ j < len, None T τ (patAt PT j)) {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {Goal : Prop}
    (hX : ∀ E t o K H Z G s φ, X E t o K H Z G s = true → Real T τ D cost n K H Z G s φ → Goal) {E t o : ℕ} (ok : exitN PT len X E t o K H Z G s = true) (R : Real T τ D cost n K H Z G s φ) : Goal := by
  unfold exitN at ok
  rw [sel_eq] at ok
  split_ifs at ok
  · have ok' : Tammes.FaceK.and2 (Nat.blt ((E >>> (8 * o)) % 32768) len) (okN (codeK PT ((E >>> (8 * o)) % 32768)) (((E >>> (8 * o)) >>> 15) % 2) ((E >>> (8 * o)) >>> 16) H G) = true := ok
    rw [and2_iff', Nat.blt_eq] at ok'
    obtain ⟨ψ, h⟩ := okN_embeds reg R ok'.2
    exact (tab _ ok'.1 ψ h).elim
  · exact hX _ _ _ _ _ _ _ _ _ ok R
theorem exitN_sound {PT len : ℕ} (reg : T.Regular) (tab : ∀ j < len, None T τ (patAt PT j) ∧ None T τ (patAt PT j).flip) {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {Goal : Prop}
    (hX : ∀ E t o K H Z G s φ, X E t o K H Z G s = true → Real T τ D cost n K H Z G s φ → Goal) {E t o : ℕ} (ok : exitN PT len X E t o K H Z G s = true) (R : Real T τ D cost n K H Z G s φ) : Goal :=
  exitN_sound1 reg (fun j hj => (tab j hj).1) hX ok R
end Lines.Forbid
#print axioms Lines.Forbid.exitN_sound1
