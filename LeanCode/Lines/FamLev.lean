import Lines.FamHub
import Lines.FamLevK

/-! # Start at a line of large degree, after some stars of another degree are finished; a dictionary that grows

The family `F` starts at a line of degree `F.d` with its whole rim given. It is assumed that the stars `Ws` of the degree `e` (e.g. the cheap stars of degree 4, searched before in a family of their own; the list may be empty) do not occur.
The numbers `r = 0, 1, .. B` of the units are LEVELS only: the assumption is the same at every level, the dictionary of a level begins with the dictionary of the level before. So units can be tested while the count runs, and a word that is
used later for the first time stands in a later level. `famOkLev`: what the search needs. `DvR.searchLev`: the result, a map of the register or one of the stars `Ws` occurs.
`DvR.searchRest`: the stars of an order from the place `m` on are finished: the result is a map of the register, or one of the first `m` stars occurs. The two together are the join of the case split at an edge between a line of degree 4
and a line of degree `d`. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price Lines.Forbid

namespace FamD
/-- the dictionaries of the levels `0 .. B`: every entry is a star that never occurs, or all its completions of degree `e` are stars `Ws` -/
def levOK (F : FamD) (low e : ℕ) (Ws : List (List ℕ)) (B : ℕ) : Bool :=
  F.rk >>> (16 * (B + 1)) == 0 && (List.range (B + 1)).all fun r => dictHead (F.dc r) (F.cnt r) && badE [] Fours.cap low (F.dc r) (F.cnt r) e F.ds Ws Ws.length
end FamD

variable {N : ℕ} [NeZero N]
/-- one of the stars `Ws` occurs -/
def Some1 (Ws : List (List ℕ)) (T : Atlas N) : Prop := ∃ W ∈ Ws, Occ T W
theorem early_some {Ws : List (List ℕ)} {r : ℕ} {T : Atlas N} : Early Ws r T → Some1 Ws T := fun ⟨_, _, W, e, o⟩ => ⟨W, List.mem_of_getElem? e, o⟩

section
variable {F : FamD} {n : ℕ} {h : N = F.n + F.n} {c0 : ℝ} {Dm low c dg j e B : ℕ} {lm qs : List ℕ} {Ws : List (List ℕ)} {pr : Rows.Sparse.Prices}
/-- **What the search needs, from the facts of the case**, for a dictionary with levels -/
theorem famOkLev (h0 : 0 ≤ c0) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) (n25 : F.n ≤ 25) (d11 : Dm ≤ 11) (num : F.numOK c dg j lm qs = true) (dic : F.levOK low e Ws B = true)
    (bnd : ∀ {T : Atlas N} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}, IsHullA (tau h) T c0 Y R g → Sep c0 Y → Rows.Sparse.Bounds pr T c0 Y) (db : W.Debt pr F.debt) (hb : F.bud = pr.budget) (hc : F.cap = pr.cap) :
    FamOkE F h (InF h c0 Dm low c dg qs) (fun _ T => Some1 Ws T) := by
  unfold FamD.numOK at num
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at num
  obtain ⟨st, jc, e', hf, hw, fq, ft⟩ := num
  unfold FamD.levOK at dic
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at dic
  obtain ⟨dz, dic⟩ := dic
  have cls : ∀ {T : Atlas N}, InF h c0 Dm low c dg qs T → ∀ v, (T.nbr v).card ∈ F.ds := by
    rintro T ⟨Y, R, g, H, s, K, q, hq, k⟩ v
    have f := fq q hq
    unfold clsF at f
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at f
    obtain ⟨kn, -, -⟩ := f
    obtain ⟨i, hi, e⟩ := k.1 v
    unfold clsNum at kn
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, List.contains_iff_mem] at kn
    rw [e]; exact (kn.2.1 i hi).1
  refine ⟨fun _ q => q, by omega, fun ⟨_, _, _, H, _⟩ => H.sphere, ?_, ?_, ?_, ?_⟩
  · rintro T ⟨Y, R, g, H, s, K, -⟩ - a b x ab bx xa
    rcases K.clique a b x ab bx xa with t | t
    · exact Or.inl t.a.next
    · exact Or.inr t.b.next
  · intro T I r no M len G good goal
    have I' := I
    obtain ⟨Y, R, g, H, s, K, q, hq, k⟩ := I
    have dd : ∃ l, dictHead (F.dc r) l = true ∧ DictP (tau h) T (F.dc r) 0 := by
      by_cases hr : r < B + 1
      · have := dic r hr
        exact ⟨_, this.1, dict_early ⟨H.reg, H.linked, H.map, H.anti.inv, H.not_tau h0 h2, fun e => H.not_both h0 h2 e⟩ K.stars (fun v => (K.hi v).trans d11) (cls I') this.2 fun x => no (early_some x)⟩
      · rw [FamD.dc_zero dz (by omega)]
        exact ⟨0, by decide, dictP_zero H.reg⟩
    obtain ⟨l, hd, P⟩ := dd
    have f := fq q hq
    unfold clsF at f
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at f
    obtain ⟨cost, X⟩ := ctx_any (C := F.cl (F.dc r)) (M := M) (len := len) (Goal := G) H h0 h2 (by omega) k f.1 (fun _ => K.path3) P hd rfl hf hw (startOK_le st f.2.1) good goal
    have z : cost = fun _ => 0 := by
      have := X.env.sum
      rw [show (F.cl (F.dc r)).B = 0 from rfl, Nat.mul_zero, Nat.le_zero, sum_eq_zero_iff] at this
      exact funext fun v => this v (mem_univ v)
    rwa [z] at X
  · rintro T ⟨Y, R, g, H, s, K, q, hq, k⟩ Goal X ex
    exact fit_fam ft k hq (fq q hq) ex
  · rintro T ⟨Y, R, g, H, s, K, -⟩ Goal E t o K' H' Z G s' φ ok r
    rw [hb, hc] at ok
    exact (W.exitL_sound H s h0 h1 h2 (bnd H s) ⟨H.reg, H.linked, H.map, H.anti.inv, H.not_tau h0 h2, fun e => H.not_both h0 h2 e⟩ n25 db ok r).elim
end

variable {F : FamD} {h : N = F.n + F.n} {Is : Atlas N → Prop} {Ws : List (List ℕ)}
/-- **The result of a family that starts at a line of large degree with its whole rim given**: a map of the register, or one of the stars `Ws` occurs, whose absence was assumed -/
theorem DvR.searchLev (X : FamOkE F h Is (fun _ T => Some1 Ws T)) {L : List ℕ} {Rs : List (List ℕ)} (dis : ∀ w ∈ L, distinct 0 (dcode (full h (triQ N F.n w))) = true)
    (all : RimE F (NoF (F := F) Is h) (· ∈ L) Rs) {T : Atlas N} (I : Is T) (cov : (∃ W ∈ Rs, Occ T W) ∨ Some1 Ws T) : OneOf h L T ∨ Some1 Ws T := by
  by_cases no : Some1 Ws T
  · exact Or.inr no
  obtain ⟨W, hW, v, u, ed, o⟩ := cov.resolve_right no
  obtain ⟨r, dv⟩ := all W hW
  have x := X.ctx I (r := r) no (M := 0) (len := 0) (G := True) (fun _ q => absurd q (Nat.not_lt_zero _)) fun _ q => absurd q (Nat.not_lt_zero _)
  have f : FitW T v u W := ⟨by rw [← o, word_length], fun j hj => Or.inr (by subst o; rw [List.getD_eq_getElem _ _ hj]; simp only [Atlas.word, List.getElem_map, List.getElem_range])⟩
  exact dv.soundE X (Goal := OneOf h L) (fun _ no => no) (fun w hw => ⟨dis w hw, fun _ _ σ a b => ⟨w, hw, σ, a, b⟩⟩) T I (root_ok x.env x.start ed f)
/-- without such stars -/
theorem DvR.searchLev0 (X : FamOkE F h Is (fun _ T => Some1 [] T)) {L : List ℕ} {Rs : List (List ℕ)} (dis : ∀ w ∈ L, distinct 0 (dcode (full h (triQ N F.n w))) = true)
    (all : RimE F (NoF (F := F) Is h) (· ∈ L) Rs) {T : Atlas N} (I : Is T) (cov : ∃ W ∈ Rs, Occ T W) : OneOf h L T :=
  (DvR.searchLev X dis all I (Or.inl cov)).resolve_right fun ⟨_, m, _⟩ => List.not_mem_nil m
/-- **The stars of the order from the place `m` on are finished**: a map of the register, or one of the first `m` stars occurs -/
theorem DvR.searchRest {Vs : List (List ℕ)} (X : FamOk F h Is Vs) {m : ℕ} {L : List ℕ} (dis : ∀ w ∈ L, distinct 0 (dcode (full h (triQ N F.n w))) = true)
    (own : ∀ (k : ℕ) (W : List ℕ), m ≤ k → Vs[k]? = some W → DvR F (NoF (F := F) Is h) (· ∈ L) k (.st (root F.D F.Z F.G W))) {T : Atlas N} (I : Is T) (cov : Some1 Vs T) : OneOf h L T ∨ Some1 (Vs.take m) T :=
  mixCov cov fun k W e o => by
    by_cases hk : m ≤ k
    · exact ((own k W hk e).star X dis I o).imp Or.inl id
    · exact Or.inl (Or.inr ⟨W, List.mem_iff_getElem?.mpr ⟨k, by rw [List.getElem?_take_of_lt (not_le.mp hk), e]⟩, o⟩)
end Lines.Gen
end
#print axioms Lines.Gen.famOkLev
#print axioms Lines.Gen.DvR.searchLev
#print axioms Lines.Gen.DvR.searchLev0
#print axioms Lines.Gen.DvR.searchRest
