import Lines.Hole18RK
import Lines.Hole18S

/-! # The kernel function `holeR` loses no candidate

`Rou.on2`: as long as no known face has labels of both parities, a third vertex of the other part is the antipode of a label of the walk. Proof: the potential of the walk has the value `v - 1` at all known faces of
the part of the walk, and `v` at the missing face, so also at all known faces of the other part. The antipode of the missing face has the value `v` at the antipode of the start of the walk; if `anti c` is not on the
walk, all faces there have the value `v - 1`. `holeR_ok`: as `hole_ok`. -/

set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {D n K H Z G s : ℕ} {cost : Fin N → ℕ} {φ : ℕ → Fin N} {x y u : ℕ}
namespace Ho

theorem anti_par {x : ℕ} : anti x % 2 ≠ x % 2 := by rw [anti_eq]; split_ifs <;> omega

section
variable {A : ℕ → ℕ} {m : ℕ} (S : T.Sphere) (R : Real T τ D cost n K H Z G s φ) (W : Rou H A m)
include S R W

theorem Rou.on2 (E : Quo T τ) (C : Conn H G) {c : ℕ} (hc : Lb G c) (tn : T.turn (φ (A 0)) (φ (A 1)) = φ c)
    (par : c % 2 ≠ A 0 % 2) (nomix : ∀ x y, tf H x y ≠ 0 → x % 2 = y % 2) : ∃ q ≤ m, A q = anti c := by
  by_contra no
  have reg := S.toRegular
  have inj := R.part.inj
  have LB := fun q hq => Rou.lb S R W (q := q) hq
  obtain ⟨p, v, tr, val, fl⟩ := Rou.pot S R W
  -- all known faces at a vertex of the walk are on the right
  have FA : ∀ q ≤ m, ∀ z, tf H z (A q) ≠ 0 → p (φ z) (φ (A q)) = v - 1 := fun q hq => by
    obtain ⟨i, hi, e⟩ := ex_pred hq
    have st := W.step i hi
    have v1 := val i hi
    rw [← mod_succ (q := i + 1), e] at st
    rw [e] at v1
    have v2 := val q hq
    refine known_left reg R tr st v1 v2 fun z ez h1 h2 => fl _ _ ez (fun q' hq' h => ?_) fun q' hq' h => ?_
    · obtain ⟨h3, h4⟩ := h
      have := W.inj _ hq _ mod_le (inj _ _ (LB q hq) (LB _ mod_le) h4)
      refine h1 (h3.trans ?_)
      have : q' = i := by
        have a : (q' + 1) % (m + 1) = (i + 1) % (m + 1) := this.symm.trans e.symm
        rcases Nat.lt_or_ge (q' + 1) (m + 1) with k | k <;> rcases Nat.lt_or_ge (i + 1) (m + 1) with k' | k'
        · rw [Nat.mod_eq_of_lt k, Nat.mod_eq_of_lt k'] at a; omega
        · rw [Nat.mod_eq_of_lt k, show i + 1 = m + 1 by omega, Nat.mod_self] at a; omega
        · rw [Nat.mod_eq_of_lt k', show q' + 1 = m + 1 by omega, Nat.mod_self] at a; omega
        · omega
      rw [this]
    · obtain ⟨h3, h4⟩ := h
      have := W.inj _ hq _ hq' (inj _ _ (LB q hq) (LB _ hq') h3)
      exact h2 (h4.trans (by rw [this]))
  -- all faces at another label have the same value
  have same : ∀ x, Lb G x → (¬ ∃ q ≤ m, A q = x) → ∀ z w, T.edge z (φ x) → T.edge w (φ x) → p z (φ x) = p w (φ x) := fun x lx nx z w ez ew => by
    have f : ∀ z, T.edge z (φ x) → p z (φ x) = p (φ x) z := fun z ez => fl _ _ ez (fun q hq h => nx ⟨_, mod_le, (inj _ _ lx (LB _ mod_le) h.2).symm⟩) fun q hq h => nx ⟨q, hq, (inj _ _ lx (LB _ hq) h.1).symm⟩
    refine (reg.cycle (φ x) (fun w => p w (φ x) = p z (φ x)) (fun w ew h => ?_) z ez rfl w ew).symm
    rw [f _ (reg.rev (reg.post ew)), ← tr _ _ ew, h]
  let F : ℕ → Prop := fun x => ∀ z, tf H z x ≠ 0 → p (φ z) (φ x) = v - 1
  have put : ∀ x y, tf H x y ≠ 0 → p (φ x) (φ y) = v - 1 → F y := fun x y h k z hz => by
    by_cases i : ∃ q ≤ m, A q = y
    · obtain ⟨q, hq, rfl⟩ := i; exact FA q hq z hz
    · rw [← k]; exact same y (R.part.dom _ _ h).2.1 i _ _ (R.part.edge _ _ hz).1 (R.part.edge _ _ h).1
  have hF : ∀ x y, tf H x y ≠ 0 → (F x ↔ F y) := fun x y h => by
    obtain ⟨-, r2, lx, ly, lt⟩ := face3 R h
    have h2 : tf H (tf H x y) x ≠ 0 := by rw [r2]; exact R.part.ne0 ly
    have e : p (φ (tf H x y)) (φ x) = p (φ x) (φ y) := by rw [tr _ _ (R.part.edge _ _ h2).1, (R.part.edge _ _ h2).2, r2]
    exact ⟨fun f => put x y h (by rw [← e]; exact f _ h2), fun f => put _ x h2 (by rw [e]; exact f _ h)⟩
  have m2 := W.m2
  -- the walk stays in one part
  have parW : ∀ q ≤ m, A q % 2 = A 0 % 2 := fun q => by
    induction q with
    | zero => exact fun _ => rfl
    | succ q ih =>
      intro hq
      have := nomix _ _ (W.step q (by omega)).i1
      rw [Nat.mod_eq_of_lt (show q + 1 < m + 1 by omega)] at this
      rw [this]; exact ih (by omega)
  have nw : ∀ x, x % 2 = c % 2 → ¬ ∃ q ≤ m, A q = x := fun x hx ⟨q, hq, e⟩ => par (by rw [← hx, ← e]; exact parW q hq)
  -- `anti c` belongs to the part of the walk
  obtain ⟨lc', ec'⟩ := R.part.anti c hc
  have Fc : F (anti c) := by
    have a := (C.const F hF (A 0) (LB 0 (Nat.zero_le _))).mp (FA 0 (Nat.zero_le _))
    refine (C.const F hF (anti c) lc').mpr ?_
    have := anti_par (x := c)
    rw [show anti c % 2 = A 0 % 2 by omega]; exact a
  -- the missing face
  have e01 := Rou.ed S R W (q := 0) (Nat.zero_le _)
  have v0 := (val 0 (Nat.zero_le _)).1
  rw [Nat.mod_eq_of_lt (show 0 + 1 < m + 1 by omega), Nat.zero_add] at e01 v0
  have q := reg.corner e01
  rw [tn] at q
  have vc : p (φ (A 1)) (φ c) = v := by rw [← tn, ← tr _ _ e01, v0]
  -- all known faces of the other part have the value `v`
  let F' : ℕ → Prop := fun x => x % 2 = c % 2 → ∀ z, tf H z x ≠ 0 → p (φ z) (φ x) = v
  have put' : ∀ x y, tf H x y ≠ 0 → p (φ x) (φ y) = v → F' y := fun x y h k py z hz => by
    rw [← k]; exact same y (R.part.dom _ _ h).2.1 (nw y py) _ _ (R.part.edge _ _ hz).1 (R.part.edge _ _ h).1
  have hF' : ∀ x y, tf H x y ≠ 0 → (F' x ↔ F' y) := fun x y h => by
    obtain ⟨-, r2, lx, ly, lt⟩ := face3 R h
    have h2 : tf H (tf H x y) x ≠ 0 := by rw [r2]; exact R.part.ne0 ly
    have e : p (φ (tf H x y)) (φ x) = p (φ x) (φ y) := by rw [tr _ _ (R.part.edge _ _ h2).1, (R.part.edge _ _ h2).2, r2]
    have pxy := nomix x y h
    exact ⟨fun f py => put' x y h (by rw [← e]; exact f (by omega) _ h2) py, fun f px => put' _ x h2 (by rw [e]; exact f (by omega) _ h) px⟩
  have Fc' : F' c := fun _ z hz => (same c hc (nw c rfl) _ _ (R.part.edge _ _ hz).1 q.b.edge).trans vc
  obtain ⟨l0, e0⟩ := R.part.anti _ (LB 0 (Nat.zero_le _))
  have p0 : anti (A 0) % 2 = c % 2 := by have := anti_par (x := A 0); omega
  have F0 : F' (anti (A 0)) := by
    refine (C.const F' hF' _ l0).mpr ?_
    rw [p0]; exact (C.const F' hF' c hc).mp Fc'
  -- the antipode of the missing face
  have ea := E.map.edge e01
  have eb := reg.rev ea
  have tb : T.turn (τ (φ (A 1))) (τ (φ (A 0))) = φ (anti c) := by rw [E.map.turn e01, tn, ec']
  have qb := reg.corner eb
  rw [tb] at qb
  obtain ⟨z, hz⟩ := C.face _ l0
  have k1 : p (τ (φ (A 1))) (φ (anti (A 0))) = v := (same _ l0 (nw _ p0) _ _ (by rw [e0]; exact eb) (R.part.edge _ _ hz).1).trans (F0 p0 z hz)
  obtain ⟨z', hz'⟩ := C.face _ lc'
  have k2 : p (τ (φ (A 0))) (φ (anti c)) = v - 1 := (same _ lc' no _ _ qb.b.edge (R.part.edge _ _ hz').1).trans (Fc z' hz')
  rw [e0, tr _ _ eb, tb, k2] at k1
  linarith
end

theorem flp_bit {U c : ℕ} (hc : c < 64) (h : U.testBit (anti c) = true) : (flp U).testBit c = true := by
  unfold flp; simp only [lor_eq, land_eq, shl_eq, shr_eq]
  rw [Nat.testBit_or, Bool.or_eq_true]
  rw [anti_eq] at h
  split_ifs at h with e
  · right
    rw [Nat.testBit_and, Nat.testBit_shiftRight, EVEN_bit c hc, Nat.add_comm 1 c, h, Bool.true_and, decide_eq_true_eq]; exact e
  · left
    rw [Nat.testBit_shiftLeft, Nat.testBit_and, EVEN_bit (c - 1) (by omega), h, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega

variable (R : Real T τ D cost n K H Z G s φ)
include R
theorem hmkR_bit {U c : ℕ} (hc : c < 64) (h : U.testBit c = true ∨ ((∀ x y, tf H x y ≠ 0 → x % 2 = y % 2) ∧ U.testBit (anti c) = true)) : (hmkR K U).testBit c = true := by
  unfold hmkR
  rw [fc]
  simp only [sel_eq, lor_eq, land_eq, beq_iff]
  rw [Nat.testBit_or, Bool.or_eq_true]
  refine h.imp id fun ⟨h1, h2⟩ => ?_
  rw [if_pos (by by_contra k; obtain ⟨x, y, k1, k2⟩ := mix R k; exact k2 (h1 x y k1))]
  exact flp_bit hc h2

/-- **The function `holeR` ends in `f`, or it goes on with a set that contains the third vertex if `S` does.** -/
theorem holeR_ok (E : Quo T τ) (S : T.Sphere) (C : Conn H G) {a b : ℕ} (h1 : tf H b a ≠ 0) (h0 : tf H a b = 0) (q X : ℕ) (f : Ag) (k : ℕ → ℕ → Ag) :
    holeR K H a b q X f k = f ∨ ∃ q' X', holeR K H a b q X f k = k q' X' ∧ ∀ c, Lb G c → T.turn (φ a) (φ b) = φ c → X.testBit c = true → X'.testBit c = true := by
  have lb := (R.part.dom _ _ h1).1
  have la := (R.part.dom _ _ h1).2.1
  have ab : a ≠ b := fun e => h1 (by rw [e] at h0 ⊢; exact h0)
  unfold holeR
  simp only [sel_eq, land_eq, shr_eq, shl_eq, lor_eq, beq_iff]
  split_ifs with e
  · exact Or.inr ⟨_, X, rfl, fun c _ _ h => h⟩
  let A : ℕ → ℕ := fun i => if i = 0 then a else b
  have c0 : Ch H A 0 (1 <<< a ||| 1 <<< b) := by
    refine ⟨fun q hq q' hq' h => ?_, fun q hq => absurd hq (by omega), h1, h0, fun z => ?_⟩
    · have c1 : q = 0 ∨ q = 1 := by omega
      have c2 : q' = 0 ∨ q' = 1 := by omega
      rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl
      · rfl
      · exact absurd h ab
      · exact absurd h.symm ab
      · rfl
    · rw [Nat.testBit_or, Bool.or_eq_true, bit_one, bit_one, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · rintro (h | h)
        · exact ⟨0, by omega, h.symm⟩
        · exact ⟨1, by omega, h.symm⟩
      · rintro ⟨q, hq, h⟩
        have c1 : q = 0 ∨ q = 1 := by omega
        rcases c1 with rfl | rfl
        · exact Or.inl h.symm
        · exact Or.inr h.symm
  rcases wlk_ok R (a := a) (b := b) (f := f) (k := fun U q => k q (X &&& hmkR K U)) 32 0 (1 <<< a ||| 1 <<< b) q A c0 rfl rfl with r | ⟨A', m', U', q', W, e0, e1, bits, r⟩
  · exact Or.inl r
  · refine Or.inr ⟨q', X &&& hmkR K U', r, fun c lc tn hX => ?_⟩
    rw [Nat.testBit_and, hX, Bool.true_and]
    refine hmkR_bit R lc.1 ?_
    by_cases p : c % 2 = a % 2 ∨ ∃ x y, tf H x y ≠ 0 ∧ x % 2 ≠ y % 2
    · exact Or.inl ((bits c).mpr (Rou.on S R W C lc (by rw [e0, e1]; exact tn) (by rw [e0]; exact p)))
    · have p2 : ∀ x y, tf H x y ≠ 0 → x % 2 = y % 2 := fun x y h => by_contra fun k => p (Or.inr ⟨x, y, h, k⟩)
      exact Or.inr ⟨p2, (bits _).mpr (Rou.on2 S R W E C lc (by rw [e0, e1]; exact tn) (by rw [e0]; exact fun k => p (Or.inl k)) p2)⟩
end Ho
end Lines.Gen
end
