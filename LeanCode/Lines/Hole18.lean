import Lines.Hole18K
import Lines.SrchCyc

/-! # The walk around a hole

`St`: at the vertex `y` the walk comes from `u` and goes on to `x`, and every known sector at `y` is on its right. `Rou`: a closed walk of open darts. `Conn`: the known part of a state is one connected part and
its antipode. `Rou.on`: the third vertex at an open dart of the walk, if it is a label that is joined to the walk, is a label of the walk (the potential of exit J: the known part has the same value everywhere, the
missing face has the other one). `hole_ok`: the kernel function `hole` loses no candidate. -/

set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {D n K H Z G s : ℕ} {cost : Fin N → ℕ} {φ : ℕ → Fin N}

/-- **The known part is connected, up to the antipodal map**: a property that is the same at both ends of every known dart is, for every label, that of the label 2 or 3 with the same parity; and every label has a known face. -/
structure Conn (H G : ℕ) : Prop where
  const : ∀ f : ℕ → Prop, (∀ x y, tf H x y ≠ 0 → (f x ↔ f y)) → ∀ x, Lb G x → (f x ↔ f (2 + x % 2))
  face : ∀ x, Lb G x → ∃ z, tf H z x ≠ 0

namespace Ho

/-! ## One vertex of the walk -/

/-- known faces at `y` lead back from `u` to `z` -/
inductive Bk (H y : ℕ) : ℕ → ℕ → Prop
  | nil (u) : Bk H y u u
  | cons {u z} (h : tf H y u ≠ 0) (r : Bk H y (tf H y u) z) : Bk H y u z

/-- the walk goes `u → y → x` through open darts with known faces on the right -/
structure St (H u y x : ℕ) : Prop where
  i1 : tf H y u ≠ 0
  i0 : tf H u y = 0
  o1 : tf H x y ≠ 0
  o0 : tf H y x = 0
  sec : ∀ z, tf H z y ≠ 0 → tf H y z = 0 → z = x ∨ Bk H y u z

section
variable (reg : T.Regular) (R : Real T τ D cost n K H Z G s φ)
include R

/-- the face left of `x → y`, with the third vertex `t = tf H x y`, seen from its other darts -/
theorem face3 {x y : ℕ} (h : tf H x y ≠ 0) : tf H y (tf H x y) = x ∧ tf H (tf H x y) x = y ∧ Lb G x ∧ Lb G y ∧ Lb G (tf H x y) := by
  have d := R.part.dom _ _ h
  have r1 := R.part.rot _ _ h
  have h2 : tf H y (tf H x y) ≠ 0 := by rw [r1]; exact R.part.ne0 d.1
  have r2 := R.part.rot _ _ h2
  rw [r1] at r2
  exact ⟨r1, r2, d⟩

variable {p : Fin N → Fin N → ℝ} (tr : ∀ a b, T.edge a b → p a b = p b (T.turn a b)) {v : ℝ} {u x y : ℕ}
include reg tr
theorem known_left (S : St H u y x) (hu : p (φ u) (φ y) = v ∧ p (φ y) (φ u) = v - 1) (hx : p (φ y) (φ x) = v ∧ p (φ x) (φ y) = v - 1)
    (fl : ∀ z, T.edge z (φ y) → z ≠ φ u → z ≠ φ x → p z (φ y) = p (φ y) z) : ∀ z, tf H z y ≠ 0 → p (φ z) (φ y) = v - 1 := by
  obtain ⟨-, u2, u3, u4, u5⟩ := face3 R S.i1
  obtain ⟨-, -, x3, -, -⟩ := face3 R S.o1
  have inj := R.part.inj
  -- the face left of `y → w` and its dart into `y`
  have bk : ∀ {w}, tf H y w ≠ 0 → tf H (tf H y w) y = w ∧ p (φ (tf H y w)) (φ y) = p (φ y) (φ w) := fun {w} h => by
    obtain ⟨-, k2, k3, k4, k5⟩ := face3 R h
    have k6 : tf H (tf H y w) y ≠ 0 := by rw [k2]; exact R.part.ne0 k4
    refine ⟨k2, ?_⟩
    rw [tr _ _ (R.part.edge _ _ k6).1, (R.part.edge _ _ k6).2, k2]
  -- the first label of the sector of `u`
  have ch : ∀ {w z}, Bk H y w z → (w = u ∨ (tf H w y ≠ 0 ∧ p (φ w) (φ y) = v - 1)) → z = u ∨ (tf H z y ≠ 0 ∧ p (φ z) (φ y) = v - 1) := by
    intro w z b
    induction b with
    | nil w => exact id
    | @cons w z h _ ih =>
      intro hw
      obtain ⟨k1, k2⟩ := bk h
      obtain ⟨-, -, -, lw, -⟩ := face3 R h
      refine ih (Or.inr ⟨by rw [k1]; exact R.part.ne0 lw, ?_⟩)
      rw [k2]
      by_cases e : w = u
      · rw [e]; exact hu.2
      · obtain ⟨m1, m2⟩ := hw.resolve_left e
        have ex : w ≠ x := fun e => h (e ▸ S.o0)
        rw [← fl _ (R.part.edge _ _ m1).1 (fun q => e (inj _ _ lw u4 q)) fun q => ex (inj _ _ lw x3 q), m2]
  have fst : ∀ z, tf H z y ≠ 0 → tf H y z = 0 → p (φ z) (φ y) = v - 1 := fun z h1 h0 => by
    rcases S.sec z h1 h0 with e | b
    · rw [e]; exact hx.2
    · rcases ch b (Or.inl rfl) with e | e
      · exact absurd S.i0 (e ▸ h1)
      · exact e.2
  -- around the vertex
  have ux : T.edge (φ x) (φ y) := (R.part.edge _ _ S.o1).1
  have key := reg.cycle (φ y) (fun w => p w (φ y) = v - 1 ∨ (p w (φ y) = v ∧ ∀ z, φ z = w → tf H z y = 0)) (fun w E hw => by
    have E' := reg.rev (reg.post E)
    have r := tr _ _ E
    by_cases e1 : T.turn w (φ y) = φ x
    · left; rw [e1]; exact hx.2
    by_cases e2 : T.turn w (φ y) = φ u
    · right
      rw [e2]
      refine ⟨hu.1, fun z hz => ?_⟩
      by_contra h
      have := inj _ _ (R.part.dom _ _ h).1 u4 hz
      exact h (this ▸ S.i0)
    have f := fl _ E' e2 e1
    rcases hw with hw | ⟨hw, no⟩
    · left; rw [f, ← r, hw]
    · right
      refine ⟨by rw [f, ← r, hw], fun z hz => ?_⟩
      by_contra h
      by_cases h0 : tf H y z = 0
      · have := fst z h h0
        rw [hz, f, ← r, hw] at this
        linarith
      · obtain ⟨k1, -⟩ := bk h0
        have k2 : tf H (tf H y z) y ≠ 0 := by rw [k1]; exact R.part.ne0 (R.part.dom _ _ h).1
        have e := R.part.edge _ _ k2
        rw [k1, hz] at e
        exact k2 (no _ (reg.inj e.1 E e.2))) _ ux (Or.inl hx.2)
  intro z hz
  rcases key _ (R.part.edge _ _ hz).1 with h | ⟨-, h⟩
  · exact h
  · exact absurd (h z rfl) hz
end

/-! ## The closed walk -/

/-- the labels `A 0, …, A m` are different, and the walk goes through them and back to `A 0` -/
structure Rou (H : ℕ) (A : ℕ → ℕ) (m : ℕ) : Prop where
  m2 : 2 ≤ m
  inj : ∀ q ≤ m, ∀ q' ≤ m, A q = A q' → q = q'
  step : ∀ q ≤ m, St H (A q) (A ((q + 1) % (m + 1))) (A ((q + 1 + 1) % (m + 1)))

theorem mod_le {m q : ℕ} : q % (m + 1) ≤ m := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m))
theorem mod_succ {m q : ℕ} : (q % (m + 1) + 1) % (m + 1) = (q + 1) % (m + 1) := by rw [Nat.mod_add_mod]
theorem ex_pred {m q : ℕ} (h : q ≤ m) : ∃ i ≤ m, (i + 1) % (m + 1) = q := by
  rcases Nat.eq_zero_or_pos q with rfl | h0
  · exact ⟨m, le_refl _, Nat.mod_self _⟩
  · exact ⟨q - 1, by omega, by rw [Nat.sub_add_cancel h0, Nat.mod_eq_of_lt (by omega)]⟩

section
variable {A : ℕ → ℕ} {m : ℕ} (S : T.Sphere) (R : Real T τ D cost n K H Z G s φ) (W : Rou H A m)
include S R W

theorem Rou.lb {q : ℕ} (hq : q ≤ m) : Lb G (A q) := (face3 R (W.step q hq).i1).2.2.2.1
theorem Rou.ed {q : ℕ} (hq : q ≤ m) : T.edge (φ (A q)) (φ (A ((q + 1) % (m + 1)))) := S.toRegular.rev (R.part.edge _ _ (W.step q hq).i1).1

/-- the potential of the walk -/
theorem Rou.pot : ∃ (p : Fin N → Fin N → ℝ) (v : ℝ), (∀ a b, T.edge a b → p a b = p b (T.turn a b)) ∧
    (∀ q ≤ m, p (φ (A q)) (φ (A ((q + 1) % (m + 1)))) = v ∧ p (φ (A ((q + 1) % (m + 1)))) (φ (A q)) = v - 1) ∧
    ∀ z w, T.edge z w → (∀ q ≤ m, ¬ (z = φ (A q) ∧ w = φ (A ((q + 1) % (m + 1))))) → (∀ q ≤ m, ¬ (w = φ (A q) ∧ z = φ (A ((q + 1) % (m + 1))))) → p z w = p w z := by
  have reg := S.toRegular
  have inj := R.part.inj
  have m2 := W.m2
  have LB := fun q hq => Rou.lb S R W (q := q) hq
  have ED := fun q hq => Rou.ed S R W (q := q) hq
  set As := (List.range (m + 1)).map fun q => φ (A q) with hAs
  have len : As.length = m + 1 := by simp [hAs]
  have nd : As.Nodup := List.Nodup.map_on (fun q hq q' hq' e => by
    have hq := List.mem_range.mp hq; have hq' := List.mem_range.mp hq'
    exact W.inj q (by omega) q' (by omega) (inj _ _ (LB q (by omega)) (LB q' (by omega)) e)) List.nodup_range
  have get : ∀ q (h : q < As.length), As[q] = φ (A q) := fun q h => by simp [hAs]
  set σ := As.formPerm with hσ
  have nx1 : ∀ q ≤ m, σ (φ (A q)) = φ (A ((q + 1) % (m + 1))) := fun q hq => by
    rw [← get q (by omega), hσ, List.formPerm_apply_getElem As nd q (by omega), get]
    rw [len]
  have out : ∀ v, (∀ q ≤ m, φ (A q) ≠ v) → σ v = v := fun v hv => List.formPerm_apply_of_notMem fun h => by
    obtain ⟨q, hq, e⟩ := List.mem_map.mp h
    exact hv q (by have := List.mem_range.mp hq; omega) e
  obtain ⟨p, hp⟩ := Cy.pot S σ fun x hx => by
    by_cases h : ∃ q ≤ m, φ (A q) = x
    · obtain ⟨q, hq, rfl⟩ := h
      rw [nx1 q hq]; exact ED q hq
    · exact absurd (out x fun q hq e => h ⟨q, hq, e⟩) hx
  have two : ∀ q ≤ m, σ (φ (A ((q + 1) % (m + 1)))) ≠ φ (A q) := fun q hq e => by
    rw [nx1 _ mod_le] at e
    have := W.inj _ mod_le _ hq (inj _ _ (LB _ mod_le) (LB q hq) e)
    rcases Nat.lt_or_ge (q + 1) (m + 1) with h | h
    · rw [Nat.mod_eq_of_lt h] at this
      rcases Nat.lt_or_ge (q + 1 + 1) (m + 1) with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at this; omega
      · rw [show q + 1 + 1 = m + 1 by omega, Nat.mod_self] at this; omega
    · rw [show q + 1 = m + 1 by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at this; omega
  have val : ∀ q ≤ m, p (φ (A q)) (φ (A ((q + 1) % (m + 1)))) = p (φ (A 0)) (φ (A 1)) := by
    intro q
    induction q with
    | zero => intro _; rw [Nat.mod_eq_of_lt (by omega)]
    | succ q ih =>
      intro hq
      have ih := ih (by omega)
      have n1 := nx1 q (by omega)
      have t2 := two q (by omega)
      have K1 := ED q (by omega)
      rw [Nat.mod_eq_of_lt (show q + 1 < m + 1 by omega)] at ih n1 t2 K1
      rw [← ih]
      exact Cy.along reg hp n1 (nx1 (q + 1) hq) (fun e => t2 ((nx1 (q + 1) hq).trans e.symm)) K1 (ED (q + 1) hq)
  refine ⟨p, p (φ (A 0)) (φ (A 1)), fun a b e => (hp a b e).1, fun q hq => ⟨val q hq, ?_⟩, fun z w e h1 h2 => ?_⟩
  · rw [Cy.jump hp (ED q hq) (nx1 q hq) (two q hq), val q hq]
  · have no : ∀ {z w}, T.edge z w → (∀ q ≤ m, ¬ (z = φ (A q) ∧ w = φ (A ((q + 1) % (m + 1))))) → σ z ≠ w := fun {z w} e h k => by
      by_cases i : ∃ q ≤ m, φ (A q) = z
      · obtain ⟨q, hq, rfl⟩ := i
        exact h q hq ⟨rfl, by rw [← nx1 q hq, k]⟩
      · exact reg.ne e ((out z fun q hq e => i ⟨q, hq, e⟩).symm.trans k)
    exact Cy.flat hp e (no e h1) (no (reg.rev e) h2)

/-- **The third vertex at the walk is a vertex of the walk.** -/
theorem Rou.on (C : Conn H G) {c : ℕ} (hc : Lb G c) (tn : T.turn (φ (A 0)) (φ (A 1)) = φ c)
    (par : c % 2 = A 0 % 2 ∨ ∃ x y, tf H x y ≠ 0 ∧ x % 2 ≠ y % 2) : ∃ q ≤ m, A q = c := by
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
  have Fc : F c := by
    have a := (C.const F hF (A 0) (LB 0 (Nat.zero_le _))).mp (FA 0 (Nat.zero_le _))
    refine (C.const F hF c hc).mpr ?_
    rcases par with e | ⟨x, y, h, ne⟩
    · rw [e]; exact a
    · have q := (C.const F hF x (R.part.dom _ _ h).1).symm.trans ((hF x y h).trans (C.const F hF y (R.part.dom _ _ h).2.1))
      have e1 := Nat.mod_two_eq_zero_or_one x; have e2 := Nat.mod_two_eq_zero_or_one y; have e3 := Nat.mod_two_eq_zero_or_one c; have e4 := Nat.mod_two_eq_zero_or_one (A 0)
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;> rcases e4 with e4 | e4 <;> rw [e3] <;> rw [e4] at a <;> rw [e1, e2] at q <;>
        first | exact a | exact q.mp a | exact q.mpr a | exact absurd (e1.trans e2.symm) ne
  obtain ⟨z, hz⟩ := C.face c hc
  have w := Fc z hz
  have e01 := Rou.ed S R W (q := 0) (Nat.zero_le _)
  have v0 := (val 0 (Nat.zero_le _)).1
  have m2 := W.m2
  rw [Nat.mod_eq_of_lt (show 0 + 1 < m + 1 by omega)] at e01 v0
  have q := reg.corner e01
  rw [Nat.zero_add, tn] at q
  rw [Nat.zero_add] at v0 e01
  have x := same c hc no _ _ q.b.edge (R.part.edge _ _ hz).1
  rw [w, ← tn, ← tr _ _ e01, v0] at x
  linarith
end
end Ho
end Lines.Gen
end
