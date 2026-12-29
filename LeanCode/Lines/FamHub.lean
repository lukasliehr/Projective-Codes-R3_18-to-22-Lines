import Lines.FamMix

/-! # Start at a line of the degree `d` with its whole rim given; the rims are ordered by the number of their large degrees

`cbig t W`: the number of letters `≥ t` of the rim `W`. A rim `W` is searched under the assumption that EVERY line of degree `d` has at most `cbig t W` neighbours of degree `≥ t` (take the line of degree `d` with the largest number).
Then a star that is forbidden is a pattern: degree `d` and more than `cbig t W` known letters `≥ t`; the kernel counts the letters of the pattern (`hubE`), it needs no table of the rims.
The number of a rim `W` is `B - cbig t W` (0 if it has `B` or more large letters: such a rim is searched without an assumption); `Big t d B r T`, for `r > 0`: a line of degree `d` has more than `B - r` neighbours of degree `≥ t`. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price Lines.Forbid

/-- the number of letters `≥ t` -/
def cbig (t : ℕ) (w : List ℕ) : ℕ := (w.filter fun x => decide (t ≤ x)).length
/-- the number of digits `≥ t` among the `d` last ones -/
def cdig (t d key : ℕ) : ℕ := ((List.range d).filter fun i => decide (t ≤ key / 16 ^ i % 16)).length
def Big {N : ℕ} (t d B r : ℕ) (T : Atlas N) : Prop := 0 < r ∧ ∃ v u, T.edge v u ∧ (T.nbr v).card = d ∧ B < r + cbig t (T.word v u)
/-- every entry is a star that never occurs, or a star of degree `d` with more than `B - r` letters `≥ t` -/
def hubE (tips : List (ℕ × ℕ × ℕ)) (cap : ℕ → ℕ) (low F len t d B r : ℕ) : Bool :=
  F >>> (64 * len) == 0 && (List.range len).all fun e => Tammes.FaceK.force (F >>> (64 * e) % 2 ^ 40) fun key => (decide (0 < r) && (key / 16 ^ d == d && decide (B < r + cdig t d key))) || Word.bad tips cap low key
namespace FamD
/-- the dictionary of a family with this order -/
def hubOK (F : FamD) (low t B : ℕ) : Bool :=
  decide (0 < t) && (F.rk >>> (16 * (B + 1)) == 0 && (List.range (B + 1)).all fun r => dictHead (F.dc r) (F.cnt r) && hubE [] Fours.cap low (F.dc r) (F.cnt r) t F.d B r)
end FamD

section
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)}
theorem Big.mono {t d B i j : ℕ} (h : i ≤ j) : Big t d B i T → Big t d B j T := fun ⟨p, v, u, e, a, b⟩ => ⟨by omega, v, u, e, a, by omega⟩
theorem cbig_same {t : ℕ} {W w : List ℕ} (s : same W w = true) : cbig t W = cbig t w := by
  obtain ⟨k, -, s⟩ := List.any_eq_true.mp s
  have p : W.Perm w := by
    rcases Bool.or_eq_true _ _ |>.mp s with e | e
    · rw [← beq_iff_eq.mp e]; exact (List.rotate_perm W k).symm
    · rw [← beq_iff_eq.mp e]; exact ((List.rotate_perm W.reverse k).trans (List.reverse_perm W)).symm
  exact (p.filter _).length_eq
theorem cbig_range (t : ℕ) (w : List ℕ) : cbig t w = ((List.range w.length).filter fun i => decide (t ≤ w.getD (w.length - 1 - i) 0)).length := by
  have e : w.reverse = (List.range w.length).map fun i => w.getD (w.length - 1 - i) 0 := by
    refine List.ext_getElem (by simp) fun i a b => ?_
    have hi : i < w.length := by simpa using a
    rw [List.getElem_reverse, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by omega)]
  unfold cbig
  rw [← ((List.reverse_perm w).filter _).length_eq, e, List.filter_map, List.length_map]
  rfl
/-- a star that fits to the pattern has at least as many large letters as the pattern -/
theorem cdig_le {t d key : ℕ} {w : List ℕ} (_ : 0 < t) (l : w.length = d) (fit : Fit key d w) : cdig t d key ≤ cbig t w := by
  rw [cbig_range, l]
  unfold cdig
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine List.countP_mono_left fun i hi h => ?_
  rw [List.mem_range] at hi
  rw [decide_eq_true_eq] at h ⊢
  rcases fit.2 i hi with z | z
  · omega
  · rwa [← z]
/-- the dictionary is right, if no line of degree `d` has more than `B - r` neighbours of degree `≥ t` -/
theorem dict_big (E : Quo T τ) {F lenF low d t B r : ℕ} {tips : List (ℕ × ℕ × ℕ)} {cap : ℕ → ℕ} (S : StarFacts T tips cap low) (deg : ∀ v, (T.nbr v).card ≤ 11) (t0 : 0 < t)
    (hF : hubE tips cap low F lenF t d B r = true) (no : ¬ Big t d B r T) : DictP τ T F 0 := by
  unfold hubE at hF
  simp only [forceB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hF
  obtain ⟨hF1, hF⟩ := hF
  refine ⟨fun _ => 0, fun _ => rfl, by simp, fun v u e k fit => ?_⟩
  exfalso
  have : Price.ent F k % 2 ^ 40 = F >>> (64 * k) % 2 ^ 40 := by
    show F >>> (64 * k) % 18446744073709551616 % 2 ^ 40 = _
    rw [show (18446744073709551616 : ℕ) = 2 ^ 40 * 2 ^ 24 by norm_num, Nat.mod_mul_right_mod]
  rw [this] at fit
  by_cases hk : k < lenF
  · rcases (hF k hk).symm with b | ⟨r0, h1, b⟩
    · exact Word.bad_ok E.reg S deg b v u e fit
    · have L := deg_unique h1 fit.1
      rw [← L] at fit
      have := cdig_le t0 (by rw [word_length, L]) fit
      exact no ⟨r0, v, u, e, L.symm, by omega⟩
  · rw [show 64 * k = 64 * lenF + 64 * (k - lenF) by omega, Nat.shiftRight_add, hF1, Nat.zero_shiftRight, Nat.zero_mod] at fit
    exact noStar_zero E.reg v u e fit
end

variable {N : ℕ} [NeZero N]
/-- what the search needs to know about the triangulations `Is` of a family, as `FamOk`, with any order: below the number `r` it is assumed that `Ea r` does not hold -/
structure FamOkE (F : FamD) (h : N = F.n + F.n) (Is : Atlas N → Prop) (Ea : ℕ → Atlas N → Prop) : Prop where
  mono : ∀ {i j : ℕ} {T : Atlas N}, i ≤ j → Ea i T → Ea j T
  n30 : F.n ≤ 30
  sphere : ∀ {T}, Is T → T.Sphere
  clq : ∀ {T}, Is T → F.clq ≠ 0 → Clq T
  ctx : ∀ {T}, Is T → ∀ {r}, ¬ Ea r T → ∀ {M len : ℕ} {G : Prop}, (∀ m < len, distinct 0 (dcode (full h (triQ N F.n (mapF F.n M m)))) = true) →
    (∀ m < len, ∀ σ, Comm h σ → Shows T σ (full h (triQ N F.n (mapF F.n M m))) → G) → Ctx h T (F.cl (F.dc r)) (fun _ => 0) M len F.Z F.G G
  exits : ∀ {T}, Is T → ∀ {Goal : Atlas N → Prop} {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}, ExOk h Goal X T F.D (fun _ => 0) → ExOk h Goal (exitF F.w (F.n + 1) F.lo F.rg F.TB F.S X) T F.D fun _ => 0
  len : ∀ {T}, Is T → ∀ {Goal : Atlas N → Prop}, ExOk h Goal (W.exitL F.debt F.bud F.cap) T F.D fun _ => 0

section
variable {F : FamD} {n : ℕ} {h : N = F.n + F.n} {c0 : ℝ} {Dm low c dg j t B : ℕ} {lm qs : List ℕ} {pr : Rows.Sparse.Prices}
/-- **What the search needs, from the facts of the case**: `famOk` with the dictionary of this order -/
theorem famOkBig (h0 : 0 ≤ c0) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) (n25 : F.n ≤ 25) (d11 : Dm ≤ 11) (num : F.numOK c dg j lm qs = true) (dic : F.hubOK low t B = true)
    (bnd : ∀ {T : Atlas N} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}, IsHullA (tau h) T c0 Y R g → Sep c0 Y → Rows.Sparse.Bounds pr T c0 Y) (db : W.Debt pr F.debt) (hb : F.bud = pr.budget) (hc : F.cap = pr.cap) :
    FamOkE F h (InF h c0 Dm low c dg qs) (Big t F.d B) := by
  unfold FamD.numOK at num
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at num
  obtain ⟨st, jc, e, hf, hw, fq, ft⟩ := num
  unfold FamD.hubOK at dic
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at dic
  obtain ⟨t0, dz, dic⟩ := dic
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
  refine ⟨Big.mono, by omega, fun ⟨_, _, _, H, _⟩ => H.sphere, ?_, ?_, ?_, ?_⟩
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
        exact ⟨_, this.1, dict_big ⟨H.reg, H.linked, H.map, H.anti.inv, H.not_tau h0 h2, fun e => H.not_both h0 h2 e⟩ K.stars (fun v => (K.hi v).trans d11) t0 this.2 no⟩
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

variable {F : FamD} {h : N = F.n + F.n} {Is Goal : Atlas N → Prop} {Ea : ℕ → Atlas N → Prop} {No Ok : ℕ → Prop} {r : ℕ} {i : It}
/-- **The meaning of `DvR`** for any order -/
theorem DvR.soundE (X : FamOkE F h Is Ea) (hNo : ∀ w, No w → ∀ T, Is T → ∀ ψ, ¬ Embeds T (tau h) (patK w) ψ)
    (hOk : ∀ w, Ok w → distinct 0 (dcode (full h (triQ N F.n w))) = true ∧ ∀ T, Is T → ∀ σ, Comm h σ → Shows T σ (full h (triQ N F.n w)) → Goal T) (d : DvR F No Ok r i) :
    i.Mean F h Is fun T => Goal T ∨ Ea r T := by
  induction d with
  | @unit r P k M len E cs t A u ms _ _ tb cu =>
    intro T I
    by_cases no : Ea r T
    · exact Fd.of (Or.inr no) A
    have x := X.ctx I no (M := M) (len := len) (G := Goal T ∨ Ea r T) (fun m hm => (hOk _ (ms m hm)).1) fun m hm σ a b => Or.inl ((hOk _ (ms m hm)).2 T I σ a b)
    unfold FamD.UnR at u
    rw [fc] at u
    exact unitR_ok x.env (X.sphere I) (X.clq I) x.deg x.good x.goal
      (ex_cyc (Goal := fun T => Goal T ∨ Ea r T) (X.sphere I) (X.exits I (ex_done X.n30 (X.sphere I).toRegular (fun j hj => tb j hj T I) (X.len I))) E) u fun c hc => cu c hc T I
  | no hw => exact fun T I ψ e => (hNo _ hw T I ψ e).elim
  | @fin r w m c _ ok ih =>
    intro T I ψ e
    by_cases no : Ea r T
    · exact Or.inr no
    exact done_tab (X.ctx I no (M := 0) (len := 0) (G := Goal T ∨ Ea r T) (fun _ q => absurd q (Nat.not_lt_zero _)) fun _ q => absurd q (Nat.not_lt_zero _)) ok (ih T I) e
  | @up r r' i hr _ ih =>
    cases i with
    | st A => exact fun T I => Fd.imp (fun g => g.imp id (X.mono hr)) (ih T I)
    | sm w => exact fun T I ψ e => (ih T I ψ e).imp id (X.mono hr)


/-- **The result of a family that starts at a line of degree `d` with its whole rim given**, the rims ordered by the number of their letters `≥ t`: every rim `W` of `Rs` is finished with the number `B - cbig t W` -/
theorem DvR.searchBig {t B : ℕ} (X : FamOkE F h Is (Big t F.d B)) {L : List ℕ} {Rs : List (List ℕ)} (dis : ∀ w ∈ L, distinct 0 (dcode (full h (triQ N F.n w))) = true)
    (all : ∀ W ∈ Rs, DvR F (NoF (F := F) Is h) (· ∈ L) (B - cbig t W) (.st (root F.D F.Z F.G W))) {T : Atlas N} (I : Is T) (E : Quo T (tau h)) (hub : ∃ v u, T.edge v u ∧ (T.nbr v).card = F.d)
    (cov : ∀ v u, T.edge v u → (T.nbr v).card = F.d → ∃ W ∈ Rs, same W (T.word v u) = true) : OneOf h L T := by
  classical
  -- a line of degree `d` with the largest number of large neighbours
  have fin : ∃ m, ∃ v u, T.edge v u ∧ (T.nbr v).card = F.d ∧ m = cbig t (T.word v u) ∧ ∀ v' u', T.edge v' u' → (T.nbr v').card = F.d → cbig t (T.word v' u') ≤ m := by
    let A : Finset (Fin N × Fin N) := univ.filter fun p => T.edge p.1 p.2 ∧ (T.nbr p.1).card = F.d
    obtain ⟨v, u, e, a⟩ := hub
    obtain ⟨p, hp, hm⟩ := A.exists_max_image (fun p => cbig t (T.word p.1 p.2)) ⟨(v, u), mem_filter.mpr ⟨mem_univ _, e, a⟩⟩
    exact ⟨_, p.1, p.2, (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2, rfl, fun v' u' e' a' => hm (v', u') (mem_filter.mpr ⟨mem_univ _, e', a'⟩)⟩
  obtain ⟨m, v, u, e, a, hm, mx⟩ := fin
  obtain ⟨W, hW, s⟩ := cov v u e a
  have w1 : cbig t W = m := by rw [cbig_same s, hm]
  have no : ¬ Big t F.d B (B - cbig t W) T := fun ⟨r0, v', u', e', a', b⟩ => by have := mx v' u' e' a'; omega
  obtain ⟨v1, u1, ed, o⟩ := same_ok E e s
  have x := X.ctx I no (M := 0) (len := 0) (G := True) (fun _ q => absurd q (Nat.not_lt_zero _)) fun _ q => absurd q (Nat.not_lt_zero _)
  have f : FitW T v1 u1 W := ⟨by rw [← o, word_length], fun j hj => Or.inr (by subst o; rw [List.getD_eq_getElem _ _ hj]; simp only [Atlas.word, List.getElem_map, List.getElem_range])⟩
  exact ((all W hW).soundE X (Goal := OneOf h L) (fun _ no => no) (fun w hw => ⟨dis w hw, fun _ _ σ a b => ⟨w, hw, σ, a, b⟩⟩) T I (root_ok x.env x.start ed f)).resolve_right no
end Lines.Gen
end
#print axioms Lines.Gen.famOkBig
#print axioms Lines.Gen.DvR.searchBig
