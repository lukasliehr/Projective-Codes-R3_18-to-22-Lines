import Lines.GenCls

/-! # A class of the search with any degrees from 3 to 9

`ctx_any`: like `ctx_of`, for `Price.IsClass T c dg q` (`c` degrees, digits of `dg`, numbers of the lines in `q`). `clsNum` is the test of the kernel that connects `dg`, `q` with the data of the search. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price
variable {N n : ℕ} {T : Atlas N} {M len Z0 G0 : ℕ} {C : Cls} {Goal : Prop} [NeZero N] {h : N = n + n}

/-- `l`: the numbers of the lines of degree 0, 1, 2, ...; the class has the degrees of `dg` and all of them are in `ds` and at most `D` -/
def clsNum (c dg q D : ℕ) (ds l : List ℕ) : Bool :=
  decide (D ≤ 9) && (((List.range c).all fun i => ds.contains (dgr dg i) && decide (0 < dgr dg i)) && (ds.all (fun k => decide (k ≤ D)) &&
    (List.range 10).all fun d => ((List.range c).any fun i => dgr dg i == d && cnt q i == l.getD d 0) || (((List.range c).all fun i => !(dgr dg i == d)) && l.getD d 0 == 0)))

/-- **The hypotheses of a class**: any degrees -/
theorem ctx_any {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {c dg q lenD : ℕ} {l : List ℕ} (H : IsHullA (tau h) T c0 Y R g) (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) (n31 : n ≤ 31)
    (k : IsClass T c dg q) (kn : clsNum c dg q C.D C.ds l = true) (p3 : C.p3 ≠ 0 → ∀ x a b, T.edge x a → T.edge a b → ¬ T.edge b (tau h x))
    (P : DictP (tau h) T C.dict C.B) (hd : dictHead C.dict lenD = true) (hp : C.p0 = 0) (hf : C.full = (2 ^ (2 * n) - 1) <<< 2) (hw : C.few = 2 ^ (2 * n))
    (st : startOK C.D Z0 G0 l = true) (good : ∀ m < len, distinct 0 (dcode (full h (triQ N n (mapF n M m)))) = true)
    (goal : ∀ m < len, ∀ σ, Comm h σ → Shows T σ (full h (triQ N n (mapF n M m))) → Goal) : ∃ cost, Ctx h T C cost M len Z0 G0 Goal := by
  obtain ⟨s, s1, s2, s3⟩ := P
  unfold clsNum at kn
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem, beq_eq_false_iff_ne] at kn
  obtain ⟨kD, k1, k2, k3⟩ := kn
  refine ⟨s, ⟨⟨H.reg, H.linked, H.map, H.anti.inv, H.not_tau h0 h1, fun e => H.not_both h0 h1 e⟩, by omega, n31, hf, hw, kD, fun v => ?_, k2, p3, s1, s2,
    dict_of hd rfl hp s3⟩, H.degsum, start_of st fun d _ d9 => ?_, good, goal⟩
  · obtain ⟨i, hi, e⟩ := k.1 v
    rw [e]; exact (k1 i hi).1
  · rcases k3 d d9 with ⟨i, hi, e, w⟩ | ⟨a, w⟩
    · rw [← w, ← e]; exact k.2 i hi
    · rw [w, Nat.mul_zero, card_eq_zero, filter_eq_empty_iff]
      intro v _ e
      obtain ⟨i, hi, f⟩ := k.1 v
      exact a i hi (by rw [← f, e])

end Lines.Gen
#print axioms Lines.Gen.ctx_any
