import Lines.Fam18
import Lines.GenAny
import Lines.Main18

/-! # A family of classes: what the search needs, from the facts of the case

`InF`: the triangulations of a family: hull at the threshold `c0`, the facts `KnownW`, the degrees are one of the classes `qs`. `FamD.numOK`, `FamD.dictOK`: two tests in the kernel, one for the numbers of the
family, one for its dictionary (below each root star every allowed entry is a star that never occurs or one of the root stars with a smaller number). `famOk`: they imply `FamOk`. `Dv.search`: the result of the
family from the finished root stars. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price Lines.Forbid
variable {N : ℕ} [NeZero N]

/-- the triangulations of the family -/
def InF (h : N = n + n) (c0 : ℝ) (D low c dg : ℕ) (qs : List ℕ) (T : Atlas N) : Prop :=
  ∃ (Y : Fin N → V) (R g : Fin N → Fin N → ℝ), IsHullA (tau h) T c0 Y R g ∧ Sep c0 Y ∧ KnownW (tau h) D low T ∧ ∃ q ∈ qs, IsClass T c dg q

namespace FamD
/-- the numbers of the family fit to the classes `qs`; `lm`: the largest numbers, `j`: the letter of the root -/
def numOK (F : FamD) (c dg j : ℕ) (lm qs : List ℕ) : Bool :=
  startOK F.D F.Z F.G lm && (decide (j < c) && (dgr dg j == F.d && (F.full == (2 ^ (2 * F.n) - 1) <<< 2 && (F.few == 2 ^ (2 * F.n) && ((qs.all fun q => clsF (F.cl 0) c dg j lm q) && famT F.w (F.n + 1) F.lo F.rg F.TB F.S c dg qs)))))
/-- the dictionary below the root star number `r` -/
def dcOK (F : FamD) (low : ℕ) (Ws : List (List ℕ)) (r : ℕ) : Bool := dictHead (F.dc r) (F.cnt r) && badE [] Fours.cap low (F.dc r) (F.cnt r) F.d F.ds Ws r
/-- the dictionary of the family -/
def dictOK (F : FamD) (low : ℕ) (Ws : List (List ℕ)) : Bool := F.rk >>> (16 * (Ws.length + 1)) == 0 && (List.range (Ws.length + 1)).all (F.dcOK low Ws)
theorem dc_zero {F : FamD} {k r : ℕ} (z : F.rk >>> (16 * k) = 0) (h : k ≤ r) : F.dc r = 0 := by
  have c : F.cnt r = 0 := by
    show F.rk >>> (16 * r) % 65536 = 0
    rw [show 16 * r = 16 * k + 16 * (r - k) by omega, Nat.shiftRight_add, z, Nat.zero_shiftRight, Nat.zero_mod]
  show F.dict % (1 <<< (64 * F.cnt r)) = 0
  rw [c]; exact Nat.mod_one _
end FamD

omit [NeZero N] in
theorem dictP_zero {τ : Equiv.Perm (Fin N)} {T : Atlas N} (r : T.Regular) : DictP τ T 0 0 := ⟨fun _ => 0, fun _ => rfl, by simp, fun v u e k fit => by
  exfalso
  have : Price.ent 0 k % 2 ^ 40 = 0 := by show 0 >>> (64 * k) % 18446744073709551616 % 2 ^ 40 = 0; simp
  rw [this] at fit
  exact noStar_zero r v u e fit⟩

variable {F : FamD} {n : ℕ} {h : N = F.n + F.n} {c0 : ℝ} {Dm low c dg j : ℕ} {lm qs : List ℕ} {Ws : List (List ℕ)} {pr : Rows.Sparse.Prices}

/-- **What the search needs, from the facts of the case** -/
theorem famOk (h0 : 0 ≤ c0) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) (n25 : F.n ≤ 25) (d11 : Dm ≤ 11) (num : F.numOK c dg j lm qs = true) (dic : F.dictOK low Ws = true)
    (bnd : ∀ {T : Atlas N} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}, IsHullA (tau h) T c0 Y R g → Sep c0 Y → Rows.Sparse.Bounds pr T c0 Y) (db : W.Debt pr F.debt) (hb : F.bud = pr.budget) (hc : F.cap = pr.cap) :
    FamOk F h (InF h c0 Dm low c dg qs) Ws := by
  unfold FamD.numOK at num
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at num
  obtain ⟨st, jc, e, hf, hw, fq, ft⟩ := num
  unfold FamD.dictOK at dic
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at dic
  obtain ⟨dz, dic⟩ := dic
  have cls : ∀ {T : Atlas N}, InF h c0 Dm low c dg qs T → (∀ v, (T.nbr v).card ∈ F.ds) ∧ ∃ v, (T.nbr v).card = F.d := by
    rintro T ⟨Y, R, g, H, s, K, q, hq, k⟩
    have f := fq q hq
    unfold clsF at f
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at f
    obtain ⟨kn, -, qj⟩ := f
    refine ⟨fun v => ?_, ?_⟩
    · obtain ⟨i, hi, e⟩ := k.1 v
      unfold clsNum at kn
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, List.contains_iff_mem] at kn
      rw [e]; exact (kn.2.1 i hi).1
    · have pos : 0 < (univ.filter fun v => (T.nbr v).card = F.d).card := by
        have := k.2 j jc
        rw [e] at this
        rw [this]; omega
      obtain ⟨v, hv⟩ := card_pos.mp pos
      exact ⟨v, (mem_filter.mp hv).2⟩
  refine ⟨by omega, fun ⟨_, _, _, H, _⟩ => H.sphere, ?_, ?_, fun I => (cls I).2, ?_, ?_⟩
  · rintro T ⟨Y, R, g, H, s, K, -⟩ - a b x ab bx xa
    rcases K.clique a b x ab bx xa with t | t
    · exact Or.inl t.a.next
    · exact Or.inr t.b.next
  · intro T I r no M len G good goal
    have I' := I
    obtain ⟨Y, R, g, H, s, K, q, hq, k⟩ := I
    have dd : ∃ l, dictHead (F.dc r) l = true ∧ DictP (tau h) T (F.dc r) 0 := by
      by_cases hr : r < Ws.length + 1
      · have := dic r hr
        unfold FamD.dcOK at this
        rw [Bool.and_eq_true] at this
        exact ⟨_, this.1, dict_early ⟨H.reg, H.linked, H.map, H.anti.inv, H.not_tau h0 h2, fun e => H.not_both h0 h2 e⟩ K.stars (fun v => (K.hi v).trans d11) (cls I').1 this.2 no⟩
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

/-- the triangulation is one of the maps `L` -/
def OneOf (h : N = F.n + F.n) (L : List ℕ) (T : Atlas N) : Prop := ∃ w ∈ L, ∃ σ, Comm h σ ∧ Shows T σ (full h (triQ N F.n w))
/-- the small map `w` does not occur in the family -/
def NoF (Is : Atlas N → Prop) (h : N = F.n + F.n) (w : ℕ) : Prop := ∀ T, Is T → ∀ ψ, ¬ Embeds T (tau h) (patK w) ψ
/-- **The result of a family**: every triangulation is one of the maps `L` -/
theorem Dv.search {Is : Atlas N → Prop} (X : FamOk F h Is Ws) {L : List ℕ} (dis : ∀ w ∈ L, distinct 0 (dcode (full h (triQ N F.n w))) = true) (d0 : 0 < F.d) (fullW : (Ws.all fun W => W.all (· != 0)) = true)
    (st : startWords F.D F.ds Ws F.d F.Z F.G = true) (all : ∀ (r : ℕ) (W : List ℕ), Ws[r]? = some W → Dv F (NoF (F := F) Is h) (· ∈ L) r (.st (root F.D F.Z F.G W))) {T : Atlas N} (I : Is T) : OneOf h L T :=
  Dv.family X (fun _ no => no) (fun w hw => ⟨dis w hw, fun _ _ σ a b => ⟨w, hw, σ, a, b⟩⟩) d0 fullW st all I
end Lines.Gen
end
#print axioms Lines.Gen.famOk
#print axioms Lines.Gen.Dv.search
