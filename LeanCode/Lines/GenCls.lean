import Lines.GenEnd
import Lines.Price

/-! # A class of the search: from the hull to `Goal`

`Ctx`: everything that the units use. `Ctx.all`: if the units of all start words are proved, `Goal` holds. `ctx_of`: the hypotheses from `IsHullA`, the numbers of the degrees and the prices `DictP`. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair
variable {N n : ℕ} {T : Atlas N} {cost : Fin N → ℕ} {M E len Z0 G0 d : ℕ} {C : Cls} {Goal : Prop} [NeZero N] {h : N = n + n}

structure Ctx (h : N = n + n) (T : Atlas N) (C : Cls) (cost : Fin N → ℕ) (M len Z0 G0 : ℕ) (Goal : Prop) : Prop where
  env : Env T (tau h) C cost n
  deg : (∑ v, (T.nbr v).card) + 12 = 6 * N
  start : Start T C.D Z0 G0
  good : ∀ m < len, distinct 0 (dcode (full h (triQ N n (mapF n M m)))) = true
  goal : ∀ m < len, ∀ σ, Comm h σ → Shows T σ (full h (triQ N n (mapF n M m))) → Goal

namespace Ctx
/-- the unit that starts with `A` is finished -/
def D (_ : Ctx h T C cost M len Z0 G0 Goal) (A : Ag) : Prop := Dead T (tau h) C.D cost n Goal A
def Ds (X : Ctx h T C cost M len Z0 G0 Goal) : List Cut → Prop
  | [] => True
  | c :: cs => X.D (cutA c) ∧ X.Ds cs

variable (X : Ctx h T C cost M len Z0 G0 Goal)
theorem Ds.mem {X : Ctx h T C cost M len Z0 G0 Goal} : ∀ {cs : List Cut}, X.Ds cs → ∀ c ∈ cs, X.D (cutA c)
  | [], _, _, hc => absurd hc (by simp)
  | _ :: _, d, c, hc => (List.mem_cons.mp hc).elim (fun e => e ▸ d.1) (Ds.mem d.2 c)

theorem unit {cs : List Cut} {L : List ℕ} {A : Ag} (u : Gen.unit C (okE n C.full M len E cs) L A = true) (d : X.Ds cs) : X.D A :=
  unit_ok h X.env X.deg X.good X.goal u (Ds.mem d)

def Ws (X : Ctx h T C cost M len Z0 G0 Goal) : List (List ℕ) → Prop
  | [] => True
  | W :: l => X.D (root C.D Z0 G0 W) ∧ X.Ws l
theorem Ws.mem {X : Ctx h T C cost M len Z0 G0 Goal} : ∀ {l : List (List ℕ)}, X.Ws l → ∀ W ∈ l, X.D (root C.D Z0 G0 W)
  | [], _, _, hc => absurd hc (by simp)
  | _ :: _, d, c, hc => (List.mem_cons.mp hc).elim (fun e => e ▸ d.1) (Ws.mem d.2 c)

/-- **All start words are finished.** -/
theorem all {Wl : List (List ℕ)} (hv : ∃ v, (T.nbr v).card = d) (e : every C.D C.ds Wl d 4 (setA C.D 2 d (Gen.start d Z0 G0)) [] = true) (w : X.Ws Wl) : Goal := by
  obtain ⟨W, hW, v, u, ed, f⟩ := every_ok X.env X.start hv e
  exact Ctx.Ws.mem w W hW (root_ok X.env X.start ed f)
end Ctx

/-! ## The hypotheses -/

/-- the start values fit to the numbers `2 q d` of vertices of degree `d`; `q` begins with degree 0 -/
def startOK (D Z0 G0 : ℕ) (q : List ℕ) : Bool :=
  ((List.range 19).all fun j => (List.range 64).all fun y => Z0.testBit (64 * j + y) == decide (D < j)) &&
    (G0 % 2 ^ 384 == 0 && (G0 >>> 704 == 0 && (List.range 10).all fun d => (List.range 32).all fun j => !G0.testBit (384 + 32 * d + j) || decide (q.getD d 0 < j)))

omit [NeZero N] in
theorem start_of {D : ℕ} {q : List ℕ} (e : startOK D Z0 G0 q = true) (c : ∀ d, 1 ≤ d → d < 10 → (univ.filter fun v => (T.nbr v).card = d).card = 2 * q.getD d 0) : Start T D Z0 G0 := by
  unfold startOK at e
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  refine ⟨fun j hj y hy => e1 j (by omega) y hy, fun p hp => ?_, fun d hd j hj h => ?_⟩
  · have : (G0 % 2 ^ 384).testBit p = G0.testBit p := by rw [Nat.testBit_mod_two_pow]; simp [hp]
    rw [← this, e2]; simp
  · by_cases l : d < 10
    · have := (e4 d l j hj).resolve_left (by rw [h]; simp)
      rw [c d hd l]; omega
    · have z : (G0 >>> 704).testBit (384 + 32 * d + j - 704) = true := by rw [Nat.testBit_shiftRight, show 704 + (384 + 32 * d + j - 704) = 384 + 32 * d + j by omega]; exact h
      rw [e3] at z; simp at z

/-- every entry of the dictionary is a star, and the second neighbour is known -/
def dictHead (dict len : ℕ) : Bool :=
  dict >>> (64 * len) == 0 && (List.range len).all fun i => (List.range 10).all fun k =>
    !((dict >>> (64 * i) % 2 ^ 40) >>> (4 * k) == k) || (decide (2 ≤ k) && !((dict >>> (64 * i) % 2 ^ 40) >>> (4 * (k - 2)) % 16 == 0))

theorem wn_eq : ∀ (n k : ℕ) (g : ℕ → ℕ), (∀ j, g j < 16) → wn g n k / 16 ^ n = k ∧ ∀ i < n, wn g n k / 16 ^ i % 16 = g (n - 1 - i)
  | 0, k, g, _ => ⟨by simp [wn], fun i hi => absurd hi (by omega)⟩
  | n + 1, k, g, hg => by
    obtain ⟨h1, h2⟩ := wn_eq n (16 * k + g 0) (fun i => g (i + 1)) fun j => hg _
    have g0 := hg 0
    refine ⟨?_, fun i hi => ?_⟩
    · show wn _ n (16 * k + g 0) / 16 ^ (n + 1) = k
      rw [pow_succ, ← Nat.div_div_eq_div_mul, h1]; omega
    · show wn _ n (16 * k + g 0) / 16 ^ i % 16 = _
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · rw [h2 i h]; congr 1; omega
      · rw [h1, show i + 1 - 1 - i = 0 by omega]; omega

omit [NeZero N] in
theorem dict_of {dict len : ℕ} {T : Atlas N} {cost : Fin N → ℕ} (hd : dictHead dict len = true) (hC : C.dict = dict) (hp : C.p0 = 0)
    (P : ∀ v u, T.edge v u → ∀ i, Price.Fit (Price.ent dict i % 2 ^ 40) (T.nbr v).card (T.word v u) → Price.ent dict i / 2 ^ 40 ≤ cost v) (i k : ℕ) (g : ℕ → ℕ) (hg : ∀ j, g j < 16)
    (e : ent C i &&& 1099511627775 = wn g k k) : price C i k = 0 ∨ (k ≠ 0 ∧ g 1 ≠ 0 ∧ ∀ v u, (T.nbr v).card = k → T.edge v u →
      (∀ j < k, g j = 0 ∨ g j = (T.nbr (T.ringAt v u j)).card) → price C i k ≤ cost v) := by
  have e1 : ent C i = Price.ent dict i := by
    unfold ent; rw [hC]; show _ = dict >>> (64 * i) % 18446744073709551616
    exact Nat.and_two_pow_sub_one_eq_mod _ 64
  have e2 : ent C i &&& 1099511627775 = Price.ent dict i % 2 ^ 40 := by rw [e1]; exact Nat.and_two_pow_sub_one_eq_mod _ 40
  have pr : price C i k = Price.ent dict i / 2 ^ 40 := by unfold price; rw [hp, e1, Nat.shiftRight_eq_div_pow]; simp
  unfold dictHead at hd
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hd
  obtain ⟨d1, d2⟩ := hd
  have em : Price.ent dict i % 2 ^ 40 = dict >>> (64 * i) % 2 ^ 40 := by
    show dict >>> (64 * i) % 18446744073709551616 % 2 ^ 40 = _
    rw [show (18446744073709551616 : ℕ) = 2 ^ 40 * 2 ^ 24 by norm_num, Nat.mod_mul_right_mod]
  rw [e2] at e
  by_cases hi : i < len
  · right
    obtain ⟨w1, w2⟩ := wn_eq k k g hg
    have k9 : k < 10 := by
      by_contra no
      have lt : wn g k k < 2 ^ 40 := by rw [← e]; exact Nat.mod_lt _ (by norm_num)
      have : wn g k k / 16 ^ k = 0 := Nat.div_eq_of_lt (lt.trans_le (by rw [show (2 : ℕ) ^ 40 = 16 ^ 10 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) (by omega)))
      omega
    have q := d2 i hi k k9
    rw [← em, e, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_mul, pow_mul, show 2 ^ 4 = 16 by norm_num, w1] at q
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at q
    obtain ⟨k2, q⟩ := q
    rw [w2 _ (by omega), show k - 1 - (k - 2) = 1 by omega] at q
    refine ⟨by omega, q, fun v u hv ed fit => ?_⟩
    rw [pr]
    refine P v u ed i ?_
    rw [hv, e]
    refine ⟨w1, fun j hj => ?_⟩
    rw [w2 j hj]
    refine (fit (k - 1 - j) (by omega)).imp id fun h => ?_
    rw [h]
    unfold Atlas.word
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
  · left
    rw [pr]
    have : dict >>> (64 * i) = 0 := by
      rw [show 64 * i = 64 * len + 64 * (i - len) by omega, Nat.shiftRight_add, d1]; simp
    show dict >>> (64 * i) % 18446744073709551616 / 2 ^ 40 = 0
    rw [this]; simp

/-- **The hypotheses of a class**: degrees 4 to 7 -/
theorem ctx_of {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {q0 q1 q2 q3 lenD : ℕ} (H : IsHullA (tau h) T c0 Y R g) (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) (n31 : n ≤ 31)
    (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (p3 : ∀ x a b, T.edge x a → T.edge a b → ¬ T.edge b (tau h x)) (cn : Tammes.Wide.Counts T [2 * q0, 2 * q1, 2 * q2, 2 * q3])
    (P : Price.DictP (tau h) T C.dict C.B) (hd : dictHead C.dict lenD = true) (hp : C.p0 = 0) (hD : C.D = 7) (hf : C.full = (2 ^ (2 * n) - 1) <<< 2) (hw : C.few = 2 ^ (2 * n))
    (hs : ∀ k, 4 ≤ k → k ≤ 7 → k ∉ C.ds → [q0, q1, q2, q3].getD (k - 4) 0 = 0) (hs7 : ∀ k ∈ C.ds, k ≤ 7)
    (st : startOK 7 Z0 G0 [0, 0, 0, 0, q0, q1, q2, q3] = true) (good : ∀ m < len, distinct 0 (dcode (full h (triQ N n (mapF n M m)))) = true)
    (goal : ∀ m < len, ∀ σ, Comm h σ → Shows T σ (full h (triQ N n (mapF n M m))) → Goal) : ∃ cost, Ctx h T C cost M len Z0 G0 Goal := by
  obtain ⟨s, s1, s2, s3⟩ := P
  have c0' : ∀ d, 1 ≤ d → d < 10 → (univ.filter fun v => (T.nbr v).card = d).card = 2 * [0, 0, 0, 0, q0, q1, q2, q3].getD d 0 := fun d d1 d9 => by
    by_cases hd : 4 ≤ d ∧ d ≤ 7
    · obtain ⟨a, b⟩ := hd
      have := cn d a b
      rw [show (univ.filter fun v => (T.nbr v).card = d).card = _ from this]
      interval_cases d <;> rfl
    · have : (univ.filter fun v => (T.nbr v).card = d) = ∅ := filter_eq_empty_iff.mpr fun v _ e => hd (e ▸ reg v)
      rw [this, card_empty]
      rcases Nat.lt_or_ge d 4 with l | l
      · interval_cases d <;> rfl
      · interval_cases d <;> first | rfl | exact absurd ⟨by norm_num, by norm_num⟩ hd
  refine ⟨s, ⟨⟨H.reg, H.linked, H.map, H.anti.inv, H.not_tau h0 h1, fun e => H.not_both h0 h1 e⟩, by omega, n31, hf, hw, by omega, fun v => ?_, fun k hk => by rw [hD]; exact hs7 k hk, fun _ => p3, s1, s2,
    dict_of hd rfl hp s3⟩, H.degsum, ?_, good, goal⟩
  · by_contra no
    obtain ⟨a, b⟩ := reg v
    have z := hs _ a b no
    have := cn _ a b
    have pos : 0 < (univ.filter fun x => (T.nbr x).card = (T.nbr v).card).card := card_pos.mpr ⟨v, by simp⟩
    have w : ([2 * q0, 2 * q1, 2 * q2, 2 * q3].getD ((T.nbr v).card - 4) 0) = 0 := by
      generalize (T.nbr v).card = k at a b z
      interval_cases k <;> simp_all
    omega
  · rw [hD]; exact start_of st c0'

end Lines.Gen
#print axioms Lines.Gen.ctx_of
#print axioms Lines.Gen.Ctx.all
