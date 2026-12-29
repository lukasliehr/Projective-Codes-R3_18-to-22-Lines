import Lines.SrchFamK
import Lines.SrchFit
import Lines.SrchWord
import Lines.SrchJoin
import Lines.GenForbid

/-! # One search for a family of classes, in batches of units

A family: the degrees `dg` (`c` of them) and the numbers `qs` of all classes. `ctx_fam`: the hypotheses of the units for every triangulation of the family, the same for all batches (the price of every point is 0).
`Fd`: a state of the search is finished. `unF`: a unit. `famAll`: if all start words are finished, the goal holds. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price
variable {N n : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {D : ℕ} {cost : Fin N → ℕ} {K H Z G s : ℕ} {φ : ℕ → Fin N}

/-! ## The exit -/

theorem aliveW_ok {w i : ℕ} : ∀ (r TB A S : ℕ), S.testBit i = true → (∀ d < r, TB.testBit (w * (32 * d + A / 256 ^ d % 256) + i) = true) → (aliveW w r TB A S).testBit i = true
  | 0, _, _, _, h, _ => h
  | r + 1, TB, A, S, h, t => by
    show (aliveW w r (TB >>> (w * 32)) (A / 256) (S &&& (TB >>> (w * (A % 256))))).testBit i = true
    refine aliveW_ok r _ _ _ ?_ fun d hd => ?_
    · have := t 0 (by omega)
      rw [pow_zero, Nat.div_one, Nat.mul_zero, Nat.zero_add] at this
      rw [Nat.testBit_and, h, Nat.testBit_shiftRight, this]; rfl
    · have := t (d + 1) (by omega)
      rw [pow_succ', ← Nat.div_div_eq_div_mul] at this
      rw [Nat.testBit_shiftRight, ← this]; congr 1; ring

/-- the class number `i` of the table has the numbers of degrees of `T` -/
def FitTW (T : Atlas N) (w lo r TB S i : ℕ) : Prop := S.testBit i = true ∧ ∀ d < r, ∀ a, 2 * a ≤ (univ.filter fun v => (T.nbr v).card = lo + d).card → TB.testBit (w * (32 * d + a) + i) = true

theorem Real.fitW (R : Real T τ D cost n K H Z G s φ) {w nl lo r TB S i : ℕ} (h32 : nl ≤ 32) (h0 : 0 < lo) (h16 : lo + r ≤ 16) (f : FitTW T w lo r TB S i) : aliveW w r TB (degN nl G 0 / 256 ^ lo) S ≠ 0 := by
  have := aliveW_ok (i := i) (w := w) r TB (degN nl G 0 / 256 ^ lo) S f.1 fun d hd => by
    rw [Nat.div_div_eq_div_mul, ← pow_add, degN_eq, Nat.zero_add, digsum 16 _ (fun e => (cn_le _ _ _).trans_lt (by omega)) _ (by omega)]
    exact f.2 d hd _ (R.cn_card h32 (by omega))
  intro z; rw [z] at this; simp at this

variable [NeZero N] {h : N = n + n} {Goal : Atlas N → Prop}
omit [NeZero N] in
theorem ex_fitW {w nl lo r TB S i : ℕ} (h32 : nl ≤ 32) (h0 : 0 < lo) (h16 : lo + r ≤ 16) (f : FitTW T w lo r TB S i) {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (ex : ExOk h Goal X T D cost) :
    ExOk h Goal (exitF w nl lo r TB S X) T D cost := by
  intro E t o K H Z G s φ ok R
  unfold exitF at ok
  rw [sel_eq] at ok
  split_ifs at ok
  · exact (R.fitW h32 h0 h16 f (Nat.eq_of_beq_eq_true ok)).elim
  · exact ex _ _ _ _ _ _ _ _ _ ok R

/-! ## The classes -/

/-- the numbers of the lines of degree 0, 1, …, 9 in the class `q` -/
def lst (c dg q : ℕ) : List ℕ := (List.range 10).map fun d => ((List.range c).map fun i => if dgr dg i == d then cnt q i else 0).sum
/-- the numbers of the class are at most `lm`, there is a line with the letter `j` -/
def clsF (C : Cls) (c dg j : ℕ) (lm : List ℕ) (q : ℕ) : Bool :=
  clsNum c dg q C.D C.ds (lst c dg q) && (((List.range 10).all fun d => decide ((lst c dg q).getD d 0 ≤ lm.getD d 0)) && decide (0 < cnt q j))
/-- the tests of a family: `lm`: the largest numbers, `d`: the degree of the root, letter `j` -/
def famC (n : ℕ) (C : Cls) (c dg Z0 G0 d j : ℕ) (lm : List ℕ) : Bool :=
  startOK C.D Z0 G0 lm && (decide (j < c) && (dgr dg j == d && (C.p0 == 0 && (C.p3 == 0 && (C.B == 0 && (C.full == (2 ^ (2 * n) - 1) <<< 2 && C.few == 2 ^ (2 * n)))))))
/-- the table of the exit -/
def famT (w nl lo r TB S c dg : ℕ) (qs : List ℕ) : Bool := decide (nl ≤ 32) && (decide (0 < lo) && (decide (lo + r ≤ 10) &&
  (List.range qs.length).all fun i => S.testBit i && (List.range r).all fun d => (List.range ((lst c dg (qs.getD i 0)).getD (lo + d) 0 + 1)).all fun a => TB.testBit (w * (32 * d + a) + i)))

omit [NeZero N] in
theorem startOK_le {Z0 G0 : ℕ} {l lm : List ℕ} (st : startOK D Z0 G0 lm = true) (le : ∀ d < 10, l.getD d 0 ≤ lm.getD d 0) : startOK D Z0 G0 l = true := by
  unfold startOK at st ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at st ⊢
  exact ⟨st.1, st.2.1, st.2.2.1, fun d hd j hj => (st.2.2.2 d hd j hj).imp id fun h => (le d hd).trans_lt h⟩

/-- **The hypotheses of the units of a family**; the price of every point is 0 -/
theorem ctx_fam {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {C : Cls} {M len c dg q Z0 G0 lenD d j : ℕ} {lm : List ℕ} {Goal : Prop} (fc : famC n C c dg Z0 G0 d j lm = true) (k : IsClass T c dg q)
    (fq : clsF C c dg j lm q = true) (H : IsHullA (tau h) T c0 Y R g) (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) (n31 : n ≤ 31) (P : DictP (tau h) T C.dict 0) (hd : dictHead C.dict lenD = true)
    (good : ∀ m < len, distinct 0 (dcode (full h (triQ N n (mapF n M m)))) = true) (goal : ∀ m < len, ∀ σ, Comm h σ → Shows T σ (full h (triQ N n (mapF n M m))) → Goal) :
    Ctx h T C (fun _ => 0) M len Z0 G0 Goal ∧ ∃ v, (T.nbr v).card = d := by
  unfold famC at fc
  unfold clsF at fq
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at fc fq
  obtain ⟨st, jc, e, hp, p3, hB, hf, hw⟩ := fc
  obtain ⟨kn, le, qj⟩ := fq
  obtain ⟨cost, X⟩ := ctx_any (C := C) (M := M) (len := len) (Goal := Goal) H h0 h1 n31 k kn (fun a => absurd p3 a) (by rw [hB]; exact P) hd hp hf hw (startOK_le st le) good goal
  have z : cost = fun _ => 0 := by
    have := X.env.sum
    rw [hB, Nat.mul_zero, Nat.le_zero, sum_eq_zero_iff] at this
    exact funext fun v => this v (mem_univ v)
  rw [z] at X
  refine ⟨X, ?_⟩
  have pos : 0 < (univ.filter fun v => (T.nbr v).card = d).card := by
    have := k.2 j jc
    rw [e] at this
    rw [this]; omega
  obtain ⟨v, hv⟩ := card_pos.mp pos
  exact ⟨v, (mem_filter.mp hv).2⟩

omit [NeZero N] in
theorem fit_fam {w nl lo r TB S c dg q : ℕ} {qs : List ℕ} {C : Cls} {j : ℕ} {lm : List ℕ} (ft : famT w nl lo r TB S c dg qs = true) (k : IsClass T c dg q) (hq : q ∈ qs) (fq : clsF C c dg j lm q = true)
    {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (ex : ExOk h Goal X T D cost) : ExOk h Goal (exitF w nl lo r TB S X) T D cost := by
  unfold famT at ft
  unfold clsF at fq
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ft fq
  obtain ⟨a1, a2, a3, a4⟩ := ft
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hq
  have a4 := a4 i hi
  rw [List.getD_eq_getElem _ _ hi, e] at a4
  exact ex_fitW a1 a2 (by omega) (i := i) ⟨a4.1, fun d hd a ha => a4.2 d hd a (by rw [card_of k fq.1 _ (by omega)] at ha; omega)⟩ ex

/-! ## The states -/

/-- the state `A` of the search is finished for `T` -/
def Fd (h : N = n + n) (T : Atlas N) (D : ℕ) (G : Prop) (A : Ag) : Prop := Dead T (tau h) D (fun _ => 0) n G A
theorem unF {C : Cls} {M len Z0 G0 E : ℕ} {cs : List Cut} {L : List ℕ} {A : Ag} {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (x : Ctx h T C (fun _ => 0) M len Z0 G0 (Goal T)) (ex : ExOk h Goal X T C.D fun _ => 0)
    (u : Gen.unit C (okT n C.full M len E cs (X E)) L A = true) (d : ∀ c ∈ cs, Fd h T C.D (Goal T) (cutA c)) : Fd h T C.D (Goal T) A :=
  unitT_ok x.env x.deg x.good x.goal (ex E) u d
theorem famAll {C : Cls} {M len Z0 G0 d : ℕ} {Wl : List (List ℕ)} (x : Ctx h T C (fun _ => 0) M len Z0 G0 (Goal T)) (hv : ∃ v, (T.nbr v).card = d) (d0 : 0 < d) (e : startWords C.D C.ds Wl d Z0 G0 = true)
    (w : ∀ W ∈ Wl, Fd h T C.D (Goal T) (root C.D Z0 G0 W)) : Goal T := by
  obtain ⟨W, hW, v, u, ed, f⟩ := every_ok x.env x.start hv (startWords_ok d0 e)
  exact w W hW (root_ok x.env x.start ed f)
end Lines.Gen
#print axioms Lines.Gen.famAll
#print axioms Lines.Gen.unF
#print axioms Lines.Gen.ctx_fam
#print axioms Lines.Gen.fit_fam
