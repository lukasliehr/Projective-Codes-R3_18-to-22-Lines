import Lines.FamNoEdge

/-! # `famOkLev` in the case that no line of degree `d` touches a line of degree `a`

The dictionary of a level may also have entries "degree `d`, one letter `a` is known" (`edgeK`), at any place, so the dictionary can grow from round to round as before. Everything else is `famOkLev` (Lines/FamLev.lean):
`Ws` = the stars of degree `e` that are assumed not to occur, for `e = a` in particular all stars with a letter `d`, which `Neck.NoEdge` refutes at the end. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price Lines.Forbid Lines.Count

/-- the entry is a star of degree `d` with a known letter `a` -/
def edgeK (a d key : ℕ) : Bool := key / 16 ^ d == d && (List.range d).any fun i => Nat.beq (key / 16 ^ i % 16) a
/-- `badE`, or a star of degree `d` with a known letter `a` -/
def badEN (a d : ℕ) (tips : List (ℕ × ℕ × ℕ)) (cap : ℕ → ℕ) (low F len : ℕ) (r : ℕ) (ds : List ℕ) (Ws : List (List ℕ)) (i : ℕ) : Bool :=
  decide (0 < a) && (F >>> (64 * len) == 0 && (ds.all (· < 16) && ((Ws.take i).all (fun W => W.length == r && W.all (· < 16)) && Tammes.FaceK.force (bitsK (clos Ws i)) fun B => (List.range len).all fun e => Tammes.FaceK.force (F >>> (64 * e) % 2 ^ 40) fun key =>
    edgeK a d key || ((key / 16 ^ r == r && allW ds (fun w => (B >>> val w) % 2 == 1 || Word.bad tips cap low (enc w)) [] (wordOf r key)) || Word.bad tips cap low key))))

section
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)}
/-- an entry with a known letter `a` does not fit -/
theorem edgeK_no (_ : T.Regular) {a d key : ℕ} (a0 : 0 < a) (e : edgeK a d key = true) (w : Neck.NoEdge T d a) {v u : Fin N} (ed : T.edge v u) (fit : Price.Fit key (T.nbr v).card (T.word v u)) : False := by
  unfold edgeK at e
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range, Nat.beq_eq] at e
  obtain ⟨h1, k, hk, b⟩ := e
  have L := deg_unique h1 fit.1
  rw [← L] at fit
  have g := (fit.2 k hk).resolve_left (by rw [b]; omega)
  rw [b] at g
  have l : (T.word v u).length = d := (word_length v u).trans L.symm
  refine w v u ed L.symm ?_
  rw [g, List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _
theorem dict_earlyN (E : Quo T τ) {F lenF low i r a d : ℕ} {ds : List ℕ} {tips : List (ℕ × ℕ × ℕ)} {cap : ℕ → ℕ} {Ws : List (List ℕ)} (S : StarFacts T tips cap low) (deg : ∀ v, (T.nbr v).card ≤ 11) (hds : ∀ v, (T.nbr v).card ∈ ds)
    (hF : badEN a d tips cap low F lenF r ds Ws i = true) (q : Neck.NoEdge T d a) (no : ¬ Early Ws i T) : DictP τ T F 0 := by
  unfold badEN at hF
  rw [Bool.and_eq_true, decide_eq_true_eq] at hF
  obtain ⟨a0, hF⟩ := hF
  rw [Bool.and_eq_true] at hF
  obtain ⟨hF1, hF⟩ := hF
  rw [Bool.and_eq_true] at hF
  obtain ⟨hd, hF⟩ := hF
  rw [Bool.and_eq_true, forceB] at hF
  obtain ⟨hW, hF⟩ := hF
  refine ⟨fun _ => 0, fun _ => rfl, by simp, fun v u e k fit => ?_⟩
  exfalso
  have : Price.ent F k % 2 ^ 40 = F >>> (64 * k) % 2 ^ 40 := by
    show F >>> (64 * k) % 18446744073709551616 % 2 ^ 40 = _
    rw [show (18446744073709551616 : ℕ) = 2 ^ 40 * 2 ^ 24 by norm_num, Nat.mod_mul_right_mod]
  rw [this] at fit
  by_cases hk : k < lenF
  · have h := List.all_eq_true.mp hF k (List.mem_range.mpr hk)
    rw [forceB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact edgeK_no E.reg a0 h q e fit
    · -- the dictionary with this entry alone
      set K := (F >>> (64 * k) % 2 ^ 40) + 1 <<< 40 with hK
      have lt : F >>> (64 * k) % 2 ^ 40 < 2 ^ 40 := Nat.mod_lt _ (by norm_num)
      have k0 : K >>> (64 * 0) % 2 ^ 40 = F >>> (64 * k) % 2 ^ 40 := by rw [hK]; simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.shiftLeft_eq, Nat.one_mul]; omega
      have en : Price.ent K 0 = K := by
        show K >>> (64 * 0) % 18446744073709551616 = K
        rw [Nat.mul_zero, Nat.shiftRight_zero]; refine Nat.mod_eq_of_lt ?_
        rw [hK, Nat.shiftLeft_eq]; omega
      have one : badE tips cap low K 1 r ds Ws i = true := by
        unfold badE
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, forceB]
        refine ⟨?_, hd, hW, List.all_eq_true.mpr fun j hj => ?_⟩
        · rw [beq_iff_eq, Nat.mul_one, Nat.shiftRight_eq_div_pow, hK, Nat.shiftLeft_eq]
          exact Nat.div_eq_of_lt (by omega)
        · obtain rfl : j = 0 := by simpa using hj
          rw [forceB, k0]; exact h
      obtain ⟨s, -, sm, P⟩ := dict_early E S deg hds one no
      have z : s v = 0 := by
        rw [Nat.mul_zero, Nat.le_zero, sum_eq_zero_iff] at sm
        exact sm v (mem_univ v)
      have := P v u e 0 (by rw [en]; have k0' := k0; rw [Nat.mul_zero, Nat.shiftRight_zero] at k0'; rw [k0']; exact fit)
      rw [z, en, hK, Nat.shiftLeft_eq] at this
      omega
  · rw [show 64 * k = 64 * lenF + 64 * (k - lenF) by omega, Nat.shiftRight_add, beq_iff_eq.mp hF1, Nat.zero_shiftRight, Nat.zero_mod] at fit
    exact noStar_zero E.reg v u e fit
end

namespace FamD
/-- `levOK` with the entries `edgeK` -/
def levOKN (F : FamD) (a d low e : ℕ) (Ws : List (List ℕ)) (B : ℕ) : Bool :=
  F.rk >>> (16 * (B + 1)) == 0 && (List.range (B + 1)).all fun r => dictHead (F.dc r) (F.cnt r) && badEN a d [] Fours.cap low (F.dc r) (F.cnt r) e F.ds Ws Ws.length
end FamD
variable {N : ℕ} [NeZero N] {F : FamD} {n : ℕ} {h : N = F.n + F.n} {c0 : ℝ} {Dm low c dg j e B a d : ℕ} {lm qs : List ℕ} {Ws : List (List ℕ)} {pr : Rows.Sparse.Prices}
/-- **What the search needs, from the facts of the case**, for the triangulations in which no line of degree `d` touches a line of degree `a` -/
theorem famOkLevN (h0 : 0 ≤ c0) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) (n25 : F.n ≤ 25) (d11 : Dm ≤ 11) (num : F.numOK c dg j lm qs = true) (dic : F.levOKN a d low e Ws B = true)
    (bnd : ∀ {T : Atlas N} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}, IsHullA (tau h) T c0 Y R g → Sep c0 Y → Rows.Sparse.Bounds pr T c0 Y) (db : W.Debt pr F.debt) (hb : F.bud = pr.budget) (hc : F.cap = pr.cap) :
    FamOkE F h (fun T => InF h c0 Dm low c dg qs T ∧ Neck.NoEdge T d a) (fun _ T => Some1 Ws T) := by
  unfold FamD.numOK at num
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at num
  obtain ⟨st, jc, e', hf, hw, fq, ft⟩ := num
  unfold FamD.levOKN at dic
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
  refine ⟨fun _ q => q, by omega, fun ⟨⟨_, _, _, H, _⟩, _⟩ => H.sphere, ?_, ?_, ?_, ?_⟩
  · rintro T ⟨⟨Y, R, g, H, s, K, -⟩, -⟩ - a b x ab bx xa
    rcases K.clique a b x ab bx xa with t | t
    · exact Or.inl t.a.next
    · exact Or.inr t.b.next
  · rintro T ⟨I, ne⟩ r no M len G good goal
    have I' := I
    obtain ⟨Y, R, g, H, s, K, q, hq, k⟩ := I
    have dd : ∃ l, dictHead (F.dc r) l = true ∧ DictP (tau h) T (F.dc r) 0 := by
      by_cases hr : r < B + 1
      · have := dic r hr
        exact ⟨_, this.1, dict_earlyN ⟨H.reg, H.linked, H.map, H.anti.inv, H.not_tau h0 h2, fun e => H.not_both h0 h2 e⟩ K.stars (fun v => (K.hi v).trans d11) (cls I') this.2 ne fun x => no (early_some x)⟩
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
  · rintro T ⟨⟨Y, R, g, H, s, K, q, hq, k⟩, -⟩ Goal X ex
    exact fit_fam ft k hq (fq q hq) ex
  · rintro T ⟨⟨Y, R, g, H, s, K, -⟩, -⟩ Goal E t o K' H' Z G s' φ ok r
    rw [hb, hc] at ok
    exact (W.exitL_sound H s h0 h1 h2 (bnd H s) ⟨H.reg, H.linked, H.map, H.anti.inv, H.not_tau h0 h2, fun e => H.not_both h0 h2 e⟩ n25 db ok r).elim
end Lines.Gen
end
#print axioms Lines.Gen.famOkLevN
