import Lines.TriWalkK
import Lines.TriSys

/-! # Trees of states: soundness of the walk

`walk_sound`: if the walk is true and the products `x` lie in the box, one of the known regions contains them (or there is a contradiction). The soundness of one step is a hypothesis `StepOk`. -/

noncomputable section
namespace Lines.TriS
open Tammes.Loc.K.Ps

theorem fc_eq {α : Type} (e : ℕ) (f : ℕ → α) : fc e f = f e := rfl
theorem nd_iff {a b : Bool} : nd a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [nd]

/-- the products lie in the box -/
def InB (st : List Iv) (x : ℕ → ℝ) : Prop := ∀ i < st.length, ((st.getD i ⟨0, 0⟩).lo : ℝ) ≤ x i * 1073741824 ∧ x i * 1073741824 ≤ ((st.getD i ⟨0, 0⟩).hi : ℝ)

theorem stC_eq : ∀ (st : List Iv) (k : List Iv → Bool), stC st k = k st
  | [], _ => rfl
  | d :: l, k => by
    show stC l (fun l => k (⟨d.lo, d.hi⟩ :: l)) = _
    rw [stC_eq l]

theorem setHi_len : ∀ (st : List Iv) (i v : ℕ), (setHi st i v).length = st.length
  | [], _, _ => by simp [setHi]
  | _ :: _, 0, _ => by simp [setHi]
  | _ :: l, i + 1, v => by simp [setHi, setHi_len l i v]
theorem setLo_len : ∀ (st : List Iv) (i v : ℕ), (setLo st i v).length = st.length
  | [], _, _ => by simp [setLo]
  | _ :: _, 0, _ => by simp [setLo]
  | _ :: l, i + 1, v => by simp [setLo, setLo_len l i v]

theorem setHi_get : ∀ (st : List Iv) (i v j : ℕ), j < st.length → (setHi st i v).getD j ⟨0, 0⟩ = if j = i then ⟨(st.getD j ⟨0, 0⟩).lo, v⟩ else st.getD j ⟨0, 0⟩
  | [], _, _, _, h => by simp at h
  | d :: l, 0, v, 0, _ => by simp [setHi]
  | d :: l, 0, v, j + 1, _ => by simp [setHi]
  | d :: l, i + 1, v, 0, _ => by simp [setHi]
  | d :: l, i + 1, v, j + 1, h => by simpa [setHi] using setHi_get l i v j (by simpa using h)
theorem setLo_get : ∀ (st : List Iv) (i v j : ℕ), j < st.length → (setLo st i v).getD j ⟨0, 0⟩ = if j = i then ⟨v, (st.getD j ⟨0, 0⟩).hi⟩ else st.getD j ⟨0, 0⟩
  | [], _, _, _, h => by simp at h
  | d :: l, 0, v, 0, _ => by simp [setLo]
  | d :: l, 0, v, j + 1, _ => by simp [setLo]
  | d :: l, i + 1, v, 0, _ => by simp [setLo]
  | d :: l, i + 1, v, j + 1, h => by simpa [setLo] using setLo_get l i v j (by simpa using h)

theorem InB.setHi {st : List Iv} {x : ℕ → ℝ} (b : InB st x) {i v : ℕ} (h : i < st.length → x i * 1073741824 ≤ v) : InB (setHi st i v) x := fun j hj => by
  rw [setHi_len] at hj
  rw [setHi_get st i v j hj]
  split_ifs with e
  · subst e; exact ⟨(b j hj).1, h hj⟩
  · exact b j hj
theorem InB.setLo {st : List Iv} {x : ℕ → ℝ} (b : InB st x) {i v : ℕ} (h : i < st.length → (v : ℝ) ≤ x i * 1073741824) : InB (setLo st i v) x := fun j hj => by
  rw [setLo_len] at hj
  rw [setLo_get st i v j hj]
  split_ifs with e
  · subst e; exact ⟨h hj, (b j hj).2⟩
  · exact b j hj

theorem sub_sound : ∀ {a b : List Iv} {x : ℕ → ℝ}, sub a b = true → InB b x → InB a x
  | [], [], _, _, h => h
  | [], _ :: _, _, k, _ => by simp [sub] at k
  | _ :: _, [], _, k, _ => by simp [sub] at k
  | p :: a, q :: b, x, k, h => by
    simp only [sub, nd_iff, Nat.ble_eq] at k
    obtain ⟨k1, k2, k3⟩ := k
    have ih := sub_sound (x := fun i => x (i + 1)) k3 fun i hi => by simpa using h (i + 1) (by simpa using hi)
    intro i hi
    cases i with
    | zero =>
      have h0 := h 0 (by simp)
      simp only [List.getD_cons_zero] at h0 ⊢
      exact ⟨le_trans (by exact_mod_cast k1) h0.1, h0.2.trans (by exact_mod_cast k2)⟩
    | succ i => simpa using ih i (by simpa using hi)

theorem sub_len : ∀ {a b : List Iv}, sub a b = true → a.length = b.length
  | [], [], _ => rfl
  | [], _ :: _, k => by simp [sub] at k
  | _ :: _, [], k => by simp [sub] at k
  | p :: a, q :: b, k => by
    simp only [sub, nd_iff] at k
    simp [sub_len k.2.2]

/-- what is needed of a step at the point `x`: it leads to a box that still contains `x`; all boxes have `m` entries -/
def StepOk (m : ℕ) (run : Stp → List Iv → (List Iv → Bool) → Bool) (x : ℕ → ℝ) : Prop :=
  ∀ p st k, st.length = m → InB st x → run p st k = true → ∃ st', st'.length = m ∧ InB st' x ∧ k st' = true

/-- the convexity cut at the edge `q.1` -/
def CutQ (x : ℕ → ℝ) (q : Quad) : Prop := min (x q.2.1 + x q.2.2.1) (x q.2.2.2.1 + x q.2.2.2.2) ≤ 1 + x q.1

theorem ite_rec (a b : ℕ) (c : Bool) : (Bool.rec (motive := fun _ => ℕ) a b c : ℕ) = if c = true then b else a := by cases c <;> rfl

theorem sub_cast_le {W K : ℕ} {v : ℝ} (h0 : 0 ≤ v) (h : (W : ℝ) ≤ v + K) : ((W - K : ℕ) : ℝ) ≤ v := by
  rcases le_total K W with g | g
  · rw [Nat.cast_sub g]; linarith
  · rw [Nat.sub_eq_zero_of_le g, Nat.cast_zero]; exact h0

theorem lowE_sound {one : ℕ} (o : (one : ℝ) = 1073741824) {st : List Iv} {x : ℕ → ℝ} (b : InB st x) {i p q r s : ℕ} (hi : i < st.length) (hp : p < st.length) (hq : q < st.length) (hr : r < st.length) (hs : s < st.length)
    (cut : CutQ x (i, p, q, r, s)) {k : ℕ → Bool} (h : lowE one st i p q r s k = true) : ∃ u : ℕ, (u : ℝ) ≤ x i * 1073741824 ∧ k u = true := by
  unfold lowE at h
  simp only [fc_eq, ite_rec, Nat.ble_eq, Nat.add_eq, Nat.sub_eq] at h
  refine ⟨_, ?_, h⟩
  have e0 := (b i hi).1
  have e1 := (b p hp).1
  have e2 := (b q hq).1
  have e3 := (b r hr).1
  have e4 := (b s hs).1
  generalize (st.getD i ⟨0, 0⟩).lo = I at *
  generalize (st.getD p ⟨0, 0⟩).lo = P at *
  generalize (st.getD q ⟨0, 0⟩).lo = Q at *
  generalize (st.getD r ⟨0, 0⟩).lo = R at *
  generalize (st.getD s ⟨0, 0⟩).lo = S at *
  have key : (((if P + Q ≤ R + S then P + Q else R + S) - one : ℕ) : ℝ) ≤ x i * 1073741824 := by
    have i0 : (0:ℝ) ≤ x i * 1073741824 := le_trans (Nat.cast_nonneg I) e0
    have c : min (x p + x q) (x r + x s) ≤ 1 + x i := cut
    have m : (((if P + Q ≤ R + S then P + Q else R + S) : ℕ) : ℝ) ≤ min (x p + x q) (x r + x s) * 1073741824 := by
      rw [min_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1073741824)]
      refine le_min ?_ ?_
      · split_ifs with g
        · push_cast; linarith
        · have : ((R + S : ℕ) : ℝ) ≤ ((P + Q : ℕ) : ℝ) := by exact_mod_cast (not_le.mp g).le
          push_cast at this ⊢; linarith
      · split_ifs with g
        · have : ((P + Q : ℕ) : ℝ) ≤ ((R + S : ℕ) : ℝ) := by exact_mod_cast g
          push_cast at this ⊢; linarith
        · push_cast; linarith
    generalize (if P + Q ≤ R + S then P + Q else R + S) = W at *
    refine sub_cast_le i0 ?_
    rw [o]
    linarith
  by_cases g : (if P + Q ≤ R + S then P + Q else R + S) - one ≤ I
  · rw [if_pos g]; exact e0
  · rw [if_neg g]; exact key

theorem lowEnd_sound {st : List Iv} {x : ℕ → ℝ} (b : InB st x) {i p q r s : ℕ} (hi : i < st.length) (hp : p < st.length) (hq : q < st.length) (hr : r < st.length) (hs : s < st.length)
    (cut : CutQ x (i, p, q, r, s)) {k : ℕ → Bool} (h : lowEnd st i p q r s k = true) : ∃ u : ℕ, (u : ℝ) ≤ x i * 1073741824 ∧ k u = true :=
  lowE_sound (one := 1073741824) (Nat.cast_ofNat) b hi hp hq hr hs cut h

/-- **The walk is sound**: `C` is the statement to be proved, it holds in all known regions. -/
theorem walkW_sound {m : ℕ} {run : Stp → List Iv → (List Iv → Bool) → Bool} {qs : List Quad} {regs : List (List Iv)} {x : ℕ → ℝ} {C : Prop} (step : StepOk m run x) (qm : quadOk m qs = true)
    (cuts : ∀ q ∈ qs, CutQ x q) (known : ∀ B ∈ regs, B.length = m → InB B x → C) : ∀ (t : Nd) {st : List Iv}, walkW run qs regs t st = true → st.length = m → InB st x → C := by
  intro t
  induction t with
  | dead p => intro st h l b; obtain ⟨_, _, _, k⟩ := step p st _ l b h; simp at k
  | stp p t ih => intro st h l b; obtain ⟨st', l', b', k⟩ := step p st _ l b h; exact ih k l' b'
  | cut i v l r il ir =>
    intro st h len b
    have h : nd (stC (setHi st i v) (walkW run qs regs l)) (stC (setLo st i v) (walkW run qs regs r)) = true := h
    rw [nd_iff, stC_eq, stC_eq] at h
    rcases le_total (x i * 1073741824) v with g | g
    · exact il h.1 ((setHi_len ..).trans len) (b.setHi fun _ => g)
    · exact ir h.2 ((setLo_len ..).trans len) (b.setLo fun _ => g)
  | low j t ih =>
    intro st h len b
    have h : nd (Nat.blt j qs.length) (lowQd st (qs.getD j (0, 0, 0, 0, 0)) (walkW run qs regs t)) = true := h
    rw [nd_iff, Nat.blt_eq] at h
    obtain ⟨h1, h2⟩ := h
    have mem : qs.getD j (0, 0, 0, 0, 0) ∈ qs := by rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1
    generalize qs.getD j (0, 0, 0, 0, 0) = q at *
    have rng := List.all_eq_true.mp qm q mem
    simp only [nd_iff, Nat.blt_eq] at rng
    obtain ⟨r1, r2, r3, r4, r5⟩ := rng
    rw [← len] at r1 r2 r3 r4 r5
    obtain ⟨u, hu, k⟩ := lowEnd_sound b r1 r2 r3 r4 r5 (cuts q mem) h2
    rw [stC_eq] at k
    exact ih k ((setLo_len ..).trans len) (b.setLo fun _ => hu)
  | emp j =>
    intro st h len b
    have h : nd (Nat.blt j qs.length) (empQ st (qs.getD j (0, 0, 0, 0, 0))) = true := h
    rw [nd_iff, Nat.blt_eq] at h
    obtain ⟨h1, h2⟩ := h
    have mem : qs.getD j (0, 0, 0, 0, 0) ∈ qs := by rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1
    generalize qs.getD j (0, 0, 0, 0, 0) = q at *
    have rng := List.all_eq_true.mp qm q mem
    simp only [nd_iff, Nat.blt_eq] at rng
    obtain ⟨r1, r2, r3, r4, r5⟩ := rng
    rw [← len] at r1 r2 r3 r4 r5
    obtain ⟨u, hu, k⟩ := lowEnd_sound b r1 r2 r3 r4 r5 (cuts q mem) h2
    rw [Nat.blt_eq] at k
    have k' : ((st.getD q.1 ⟨0, 0⟩).hi : ℝ) < u := by exact_mod_cast k
    exact absurd ((b _ r1).2) (not_le.mpr (k'.trans_le hu))
  | leaf j =>
    intro st h len b
    have h : nd (Nat.blt j regs.length) (sub (regs.getD j []) st) = true := h
    rw [nd_iff, Nat.blt_eq] at h
    refine known (regs.getD j []) ?_ ((sub_len h.2).trans len) (sub_sound h.2 b)
    rw [List.getD_eq_getElem _ _ h.1]; exact List.getElem_mem h.1

end Lines.TriS
#print axioms Lines.TriS.walkW_sound
