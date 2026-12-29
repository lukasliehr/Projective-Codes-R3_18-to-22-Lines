import Lines.SrchFitK
import Lines.SrchJoin

/-! # The search over a family of classes: the exit "no class of the family" is sound

`FitT T lo r TB S i`: the class number `i` of the table `TB` (Lines/SrchFitK.lean) has the numbers of degrees of `T`. `ex_fit`: then a state with the exit does not occur. `class_fam`: a class of the family is
finished if the units of the family are. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price
variable {N n : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {D : ℕ} {cost : Fin N → ℕ} {K H Z G s : ℕ} {φ : ℕ → Fin N}

theorem digsum : ∀ (m : ℕ) (f : ℕ → ℕ), (∀ e, f e < 256) → ∀ d < m, (∑ e ∈ range m, f e * 256 ^ e) / 256 ^ d % 256 = f d
  | 0, _, _, _, h => absurd h (by omega)
  | m + 1, f, hf, d, hd => by
    have e : ∑ e ∈ range (m + 1), f e * 256 ^ e = f 0 + 256 * ∑ e ∈ range m, f (e + 1) * 256 ^ e := by
      rw [sum_range_succ', mul_sum, add_comm]
      congr 1
      · simp
      · exact sum_congr rfl fun i _ => by ring
    rw [e]
    have h0 := hf 0
    cases d with
    | zero => rw [pow_zero, Nat.div_one]; omega
    | succ d =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, show (f 0 + 256 * ∑ e ∈ range m, f (e + 1) * 256 ^ e) / 256 = ∑ e ∈ range m, f (e + 1) * 256 ^ e by omega]
      exact digsum m (fun e => f (e + 1)) (fun e => hf _) d (by omega)

/-- the lines among the labels `0, 2, …` with degree `e` -/
def cn (r G e : ℕ) : ℕ := ((range r).filter fun k => G / 256 ^ k % 16 = e).card

theorem cn_succ (r G e : ℕ) : cn (r + 1) G e = (if G % 16 = e then 1 else 0) + cn r (G / 256) e := by
  unfold cn
  rw [card_filter, sum_range_succ', card_filter, add_comm]
  congr 1
  · simp
  · exact sum_congr rfl fun k _ => by rw [pow_succ', Nat.div_div_eq_div_mul]

theorem degN_eq : ∀ (r G A : ℕ), degN r G A = A + ∑ e ∈ range 16, cn r G e * 256 ^ e
  | 0, G, A => by show A = _; simp [cn]
  | r + 1, G, A => by
    show degN r (G >>> 8) (A + 256 ^ (G % 16)) = _
    rw [degN_eq r, Nat.shiftRight_eq_div_pow, show 2 ^ 8 = 256 by norm_num]
    simp only [cn_succ, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq, if_pos (mem_range.mpr (Nat.mod_lt _ (by norm_num))), add_assoc]

theorem cn_le (r G e : ℕ) : cn r G e ≤ r := (card_filter_le _ _).trans (card_range r).le

theorem alive_ok {i : ℕ} : ∀ (r TB A S : ℕ), S.testBit i = true → (∀ d < r, TB.testBit (64 * (32 * d + A / 256 ^ d % 256) + i) = true) → (alive r TB A S).testBit i = true
  | 0, _, _, _, h, _ => h
  | r + 1, TB, A, S, h, t => by
    show (alive r (TB >>> 2048) (A / 256) (S &&& (TB >>> (64 * (A % 256))))).testBit i = true
    refine alive_ok r _ _ _ ?_ fun d hd => ?_
    · have := t 0 (by omega)
      rw [pow_zero, Nat.div_one, Nat.mul_zero, Nat.zero_add] at this
      rw [Nat.testBit_and, h, Nat.testBit_shiftRight, this]; rfl
    · have := t (d + 1) (by omega)
      rw [pow_succ', ← Nat.div_div_eq_div_mul] at this
      rw [Nat.testBit_shiftRight, ← this]; congr 1; ring

theorem Real.cn_card (R : Real T τ D cost n K H Z G s φ) {nl d : ℕ} (h32 : nl ≤ 32) (hd : d ≠ 0) : 2 * cn nl G d ≤ (univ.filter fun v => (T.nbr v).card = d).card := by
  have dg (k : ℕ) : dig G (2 * k) = G / 256 ^ k % 16 := by
    show (G >>> (4 * (2 * k))) &&& 15 = _
    rw [show (15 : ℕ) = 2 ^ 4 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, show 4 * (2 * k) = 8 * k by ring, pow_mul]; norm_num
  have an (k : ℕ) : anti (2 * k) = 2 * k + 1 := by unfold anti; simp
  set F := (range nl).filter fun k => G / 256 ^ k % 16 = d with hF
  set S := (range 64).filter fun x => dig G x = d with hS
  have c1 : (F.image fun k => 2 * k).card = F.card := card_image_of_injective _ fun a b e => by simpa using e
  have c2 : (F.image fun k => 2 * k + 1).card = F.card := card_image_of_injective _ fun a b e => by simpa using e
  have dj : Disjoint (F.image fun k => 2 * k) (F.image fun k => 2 * k + 1) := by
    rw [disjoint_left]; intro x h1 h2
    obtain ⟨a, -, e⟩ := mem_image.mp h1; obtain ⟨b, -, e'⟩ := mem_image.mp h2
    omega
  have sub : (F.image fun k => 2 * k) ∪ (F.image fun k => 2 * k + 1) ⊆ S := by
    intro x hx
    rcases mem_union.mp hx with h | h <;> obtain ⟨k, hk, rfl⟩ := mem_image.mp h <;> obtain ⟨h20, e⟩ := mem_filter.mp hk <;> have h20 := mem_range.mp h20
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega), (dg k).trans e⟩
    · refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      have := R.dga (2 * k) (by omega)
      rw [an] at this
      exact this.trans ((dg k).trans e)
  have a : 2 * F.card ≤ S.card := by
    have := card_le_card sub
    rw [card_union_of_disjoint dj, c1, c2] at this; omega
  have mem (x : ℕ) (hx : x ∈ S) : Lb G x ∧ (T.nbr (φ x)).card = d := by
    obtain ⟨h1, e⟩ := mem_filter.mp hx
    have := R.dg x (mem_range.mp h1) (by rw [e]; exact hd)
    exact ⟨this.1, this.2.trans e⟩
  have b : S.card ≤ (univ.filter fun v => (T.nbr v).card = d).card :=
    card_le_card_of_injOn φ (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem x hx).2⟩) fun x hx y hy e => R.part.inj _ _ (mem x hx).1 (mem y hy).1 e
  exact a.trans b

/-- the class number `i` of the table has the numbers of degrees of `T` -/
def FitT (T : Atlas N) (lo r TB S i : ℕ) : Prop := S.testBit i = true ∧ ∀ d < r, ∀ a, 2 * a ≤ (univ.filter fun v => (T.nbr v).card = lo + d).card → TB.testBit (64 * (32 * d + a) + i) = true

theorem Real.fit (R : Real T τ D cost n K H Z G s φ) {nl lo r TB S i : ℕ} (h32 : nl ≤ 32) (h0 : 0 < lo) (h16 : lo + r ≤ 16) (f : FitT T lo r TB S i) : alive r TB (degN nl G 0 / 256 ^ lo) S ≠ 0 := by
  have := alive_ok (i := i) r TB (degN nl G 0 / 256 ^ lo) S f.1 fun d hd => by
    rw [Nat.div_div_eq_div_mul, ← pow_add, degN_eq, Nat.zero_add, digsum 16 _ (fun e => (cn_le _ _ _).trans_lt (by omega)) _ (by omega)]
    exact f.2 d hd _ (R.cn_card h32 (by omega))
  intro z; rw [z] at this; simp at this

variable [NeZero N] {h : N = n + n} {Goal : Atlas N → Prop}
omit [NeZero N] in
theorem ex_fit {nl lo r TB S i : ℕ} (h32 : nl ≤ 32) (h0 : 0 < lo) (h16 : lo + r ≤ 16) (f : FitT T lo r TB S i) {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (ex : ExOk h Goal X T D cost) :
    ExOk h Goal (exitC nl lo r TB S X) T D cost := by
  intro E t o K H Z G s φ ok R
  unfold exitC at ok
  rw [sel_eq] at ok
  split_ifs at ok
  · exact (R.fit h32 h0 h16 f (Nat.eq_of_beq_eq_true ok)).elim
  · exact ex _ _ _ _ _ _ _ _ _ ok R

/-- the class number `i` of the table has at least the numbers `l` of the lines of degree 0, 1, 2, … -/
def fitOK (nl lo r TB S i : ℕ) (l : List ℕ) : Bool := decide (nl ≤ 32) && (decide (0 < lo) && (decide (lo + r ≤ 10) && (S.testBit i && (List.range r).all fun d => (List.range (l.getD (lo + d) 0 + 1)).all fun a => TB.testBit (64 * (32 * d + a) + i))))
omit [NeZero N] in
theorem card_of {c dg q D : ℕ} {ds l : List ℕ} (k : IsClass T c dg q) (kn : clsNum c dg q D ds l = true) (d : ℕ) (d9 : d < 10) : (univ.filter fun v => (T.nbr v).card = d).card = 2 * l.getD d 0 := by
  unfold clsNum at kn
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem, beq_eq_false_iff_ne] at kn
  rcases kn.2.2.2 d d9 with ⟨i, hi, e, w⟩ | ⟨a, w⟩
  · rw [← w, ← e]; exact k.2 i hi
  · rw [w, Nat.mul_zero, card_eq_zero, filter_eq_empty_iff]
    intro v _ e
    obtain ⟨i, hi, f⟩ := k.1 v
    exact a i hi (by rw [← f, e])

/-- **A class of a family** -/
theorem class_fam {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {C : Cls} {M len c dg q Z0 G0 lenD d j nl lo r TB S i : ℕ} {l : List ℕ} {Wl : List (List ℕ)} {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (ok : clsOk n C c dg q Z0 G0 l d j Wl = true) (fk : fitOK nl lo r TB S i l = true) (w : DnW h M len Goal (exitC nl lo r TB S X) C Z0 G0 Wl) (k : IsClass T c dg q) (H : IsHullA (tau h) T c0 Y R g)
    (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) (n31 : n ≤ 31) (P : DictP (tau h) T C.dict C.B) (hd : dictHead C.dict lenD = true) (ex : ∀ cost, Quo T (tau h) → ExOk h Goal X T C.D cost)
    (good : ∀ m < len, distinct 0 (dcode (full h (triQ N n (mapF n M m)))) = true)
    (goal : ∀ m < len, ∀ σ, Comm h σ → Shows T σ (full h (triQ N n (mapF n M m))) → Goal T) : Goal T := by
  have kn : clsNum c dg q C.D C.ds l = true := by unfold clsOk at ok; rw [Bool.and_eq_true] at ok; exact ok.1
  unfold fitOK at fk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at fk
  obtain ⟨a1, a2, a3, a4, a5⟩ := fk
  have F : FitT T lo r TB S i := ⟨a4, fun d hd a ha => a5 d hd a (by rw [card_of k kn _ (by omega)] at ha; omega)⟩
  exact class_done ok w k H h0 h1 n31 P hd (fun cost Q => ex_fit a1 a2 (by omega) F (ex cost Q)) good goal
end Lines.Gen
#print axioms Lines.Gen.class_fam
