import Lines.CertPairTreeK
import Lines.CertPair
import Tammes.CertBoxSub
import Tammes.MainRun

/-! # Trees of boxes for paired certificates: soundness

`Into h c0 F EL Z Ls`: every configuration with the triangulation `full h (triQ N n F)` in the box `Z` lies, after renumbering with a symmetry, in one of the boxes `Ls`. An accepted tree proves it
(`into_of_run`). `Into.out`: if `Ls` is empty, there is no configuration, that is, `SOutL`. -/

noncomputable section
namespace Lines.Pair
open Tammes Tammes.CertK Tammes.CertK.Row Hull27
open Tammes.FaceK (force and2)
open Tammes.CertK.Blk (nth co Good blt_no)

variable {n N : ℕ} (h : N = n + n) [NeZero N]

/-- a configuration with the triangulation, in the box `Z` -/
def Cfg (h : N = n + n) (c0 : ℝ) (F : ℕ) (EL : List (ℕ × ℕ)) (Z : ℕ) (X : Fin n → V) (s : Equiv.Perm (Fin N)) : Prop :=
  ∃ (T : Atlas N) (R g : Fin N → Fin N → ℝ), Seen h c0 X T R g s ∧ Shows T s (full h (triQ N n F)) ∧ BoxQ h c0 EL Z X s
/-- the box `Z` leads to the boxes `Ls` -/
def Into (h : N = n + n) (c0 : ℝ) (F : ℕ) (EL : List (ℕ × ℕ)) (Z : ℕ) (Ls : List ℕ) : Prop := ∀ (X : Fin n → V) (s : Equiv.Perm (Fin N)), SepL c0 X → Cfg h c0 F EL Z X s →
  ∃ Z' ∈ Ls, ∃ s' : Equiv.Perm (Fin N), Cfg h c0 F EL Z' X s'

/-- `P` is the permutation of the edges that belongs to a symmetry of the map -/
def AutQ (h : N = n + n) (F : ℕ) (EL : List (ℕ × ℕ)) (P : ℕ) : Prop := ∃ ρ : Equiv.Perm (Fin N), Comm h ρ ∧
  (∀ f ∈ full h (triQ N n F), HasT (full h (triQ N n F)) (ρ f.1) (ρ f.2.1) (ρ f.2.2)) ∧
  ∀ i < EL.length, im P i < EL.length ∧ canQ n (ρ (fin N (nth (0, 0) EL i).1)).1 (ρ (fin N (nth (0, 0) EL i).2)).1 = nth (0, 0) EL (im P i)

variable {c0 : ℝ} {F : ℕ} {EL : List (ℕ × ℕ)}

/-- the triangulation in the numbering changed by a symmetry -/
theorem shows_aut {t : List (Triple N)} {T : Atlas N} {s P : Equiv.Perm (Fin N)} (r : T.Regular) (S : Shows T s t) (k : ∀ f ∈ t, HasT t (P f.1) (P f.2.1) (P f.2.2)) :
    Shows T (P.trans s) t := by
  have k' : IsAut t P := Or.inl k
  refine ⟨fun f hf => HasT.tri (s := s) S (k f hf), fun x u e => List.count_eq_one_of_mem S.dart_nodup (k'.dart_symm r S ?_)⟩
  rw [S.dart_iff, s.apply_symm_apply, s.apply_symm_apply]; exact e

theorem stab_spec {X P : ℕ} : ∀ {E : ℕ}, stab X P E = true → ∀ i < E, fld X (im P i) = fld X i
  | 0, _, i, hi => by omega
  | E + 1, e, i, hi => by
    obtain ⟨a, b⟩ := and2_iff.mp e
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with c | rfl
    · exact stab_spec b i c
    · exact Nat.eq_of_beq_eq_true a

/-- renumbering with a symmetry that preserves the box -/
theorem Cfg.sym {Z P : ℕ} {X : Fin n → V} {s : Equiv.Perm (Fin N)} (C : Cfg h c0 F EL Z X s) {ρ : Equiv.Perm (Fin N)} (c : Comm h ρ)
    (k : ∀ f ∈ full h (triQ N n F), HasT (full h (triQ N n F)) (ρ f.1) (ρ f.2.1) (ρ f.2.2))
    (e : ∀ i < EL.length, im P i < EL.length ∧ canQ n (ρ (fin N (nth (0, 0) EL i).1)).1 (ρ (fin N (nth (0, 0) EL i).2)).1 = nth (0, 0) EL (im P i))
    (st : stab Z P EL.length = true) : Cfg h c0 F EL Z X (ρ.trans s) ∧ ∀ i < EL.length, xe h c0 X (ρ.trans s) EL i = xe h c0 X s EL (im P i) := by
  obtain ⟨T, R, g, S, Sh, B⟩ := C
  have ex : ∀ i < EL.length, xe h c0 X (ρ.trans s) EL i = xe h c0 X s EL (im P i) := fun i hi => by
    unfold xe
    rw [← (e i hi).2, ip_can h S.comm]; rfl
  refine ⟨⟨T, R, g, { S with comm := c.trans S.comm }, shows_aut S.reg Sh k, fun i hi => ?_⟩, ex⟩
  rw [ex i hi, ← stab_spec st i hi]; exact B _ (e i hi).1

theorem BoxQ.put {Z e r : ℕ} {X : Fin n → V} {s : Equiv.Perm (Fin N)} (B : BoxQ h c0 EL Z X s) (hr : r < 16777216) (k : InF r (xe h c0 X s EL e)) : BoxQ h c0 EL (put Z e r) X s :=
  fun i hi => by
    rw [Tammes.CertK.fld_put (j := e) i hr]
    split_ifs with c
    · rw [c]; exact k
    · exact B i hi

/-- all images of `e` are in the interval `r`, or one of them is in the other interval -/
theorem putA_spec {X : Fin n → V} {s : Equiv.Perm (Fin N)} {Z e r nA : ℕ} {AU : List (ℕ × ℕ)} (nAU : nA = AU.length) (hA : ∀ p ∈ AU, AutQ h F EL p.2) (he : e < EL.length)
    (hr : r < 16777216) {k : ℕ → Bool} (C : Cfg h c0 F EL Z X s) : ∀ (J : List ℕ) (W : ℕ), putA Z e r EL.length nA AU k J W = true → BoxQ h c0 EL W X s →
      (∃ W', k W' = true ∧ BoxQ h c0 EL W' X s) ∨ ∃ s', Cfg h c0 F EL Z X s' ∧ ¬ InF r (xe h c0 X s' EL e)
  | [], W, q, B => .inl ⟨W, q, B⟩
  | j :: J, W, q, B => by
    obtain ⟨a, q⟩ := and2_iff.mp q
    rw [fast_force] at q
    obtain ⟨b, q⟩ := and2_iff.mp q
    rw [fast_force] at q
    have a : j < AU.length := nAU ▸ Nat.le_of_ble_eq_true a
    obtain ⟨ρ, c, k1, k2⟩ := hA _ (nth_mem (z := (0, 0)) a)
    obtain ⟨C', ex⟩ := C.sym h c k1 k2 b
    by_cases i : InF r (xe h c0 X (ρ.trans s) EL e)
    · rw [ex e he] at i
      exact putA_spec nAU hA he hr C J _ q (B.put h hr i)
    · exact .inr ⟨_, C', i⟩

theorem subX_spec {X Z : ℕ} : ∀ {E : ℕ}, subX X Z E = true → ∀ i < E, ∀ x : ℝ, InF (fld X i) x → InF (fld Z i) x
  | 0, _, i, hi => by omega
  | E + 1, e, i, hi => by
    obtain ⟨a, b⟩ := and2_iff.mp e
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with c | rfl
    · exact subX_spec b i c
    · exact fun x hx => subF_sound a hx

theorem run_sound {one : Rq → ℕ → Bool} {X : Fin n → V} (one_ok : ∀ C Z s0, one C (salt Z s0) = true → ∀ s, ¬ Cfg h c0 F EL Z X s) {AU : List (ℕ × ℕ)} (hA : ∀ p ∈ AU, AutQ h F EL p.2)
    {Ls : List ℕ} : ∀ (t : Tr) (Z : ℕ), run one EL.length AU.length Ls.length AU Ls t Z = true → ∀ s : Equiv.Perm (Fin N), Cfg h c0 F EL Z X s →
      ∃ Z' ∈ Ls, ∃ s' : Equiv.Perm (Fin N), Cfg h c0 F EL Z' X s'
  | .X C, Z, q, s, K => absurd K (one_ok C Z _ q s)
  | .L i, Z, q, s, K => by
    obtain ⟨a, q⟩ := and2_iff.mp q
    rw [fast_force] at q
    obtain ⟨T, R, g, S, Sh, B⟩ := K
    exact ⟨_, nth_mem (z := 0) (Nat.le_of_ble_eq_true a), s, T, R, g, S, Sh, fun i hi => subX_spec q i hi _ (B i hi)⟩
  | .S e σ cut J a o, Z, q, s, K => by
    have q : and2 (and2 (Nat.blt cut 4096) (Nat.blt e EL.length)) (force (fld Z e) fun f =>
      and2 (force (put Z e (Bool.rec (motive := fun _ => ℕ) (low f cut) (high f cut) (Nat.beq σ 1))) (run one EL.length AU.length Ls.length AU Ls a))
        (force (Bool.rec (motive := fun _ => ℕ) (high f cut) (low f cut) (Nat.beq σ 1)) fun r => force (put Z e r) fun W =>
          putA Z e r EL.length AU.length AU (run one EL.length AU.length Ls.length AU Ls o) J W)) = true := q
    obtain ⟨q0, q⟩ := and2_iff.mp q
    obtain ⟨hc, he⟩ := and2_iff.mp q0
    have hc : cut < 4096 := Nat.le_of_ble_eq_true hc
    have he : e < EL.length := Nat.le_of_ble_eq_true he
    simp only [fast_force] at q
    obtain ⟨qa, qo⟩ := and2_iff.mp q
    have fl := CertK.fld_lt Z e
    -- the two parts
    obtain ⟨A, O, hA', hO', dis, qa, qo⟩ : ∃ A O : ℕ, A < 16777216 ∧ O < 16777216 ∧ (∀ x : ℝ, InF (fld Z e) x → ¬ InF O x → InF A x) ∧
        run one EL.length AU.length Ls.length AU Ls a (put Z e A) = true ∧ putA Z e O EL.length AU.length AU (run one EL.length AU.length Ls.length AU Ls o) J (put Z e O) = true := by
      cases b : Nat.beq σ 1 with
      | false => rw [b] at qa qo; exact ⟨_, _, low_lt hc, high_lt fl hc, fun x hx nx => (inF_split hc hx).resolve_right nx, qa, qo⟩
      | true => rw [b] at qa qo; exact ⟨_, _, high_lt fl hc, low_lt hc, fun x hx nx => (inF_split hc hx).resolve_left nx, qa, qo⟩
    have toA : ∀ s : Equiv.Perm (Fin N), Cfg h c0 F EL Z X s → ¬ InF O (xe h c0 X s EL e) → ∃ Z' ∈ Ls, ∃ s' : Equiv.Perm (Fin N), Cfg h c0 F EL Z' X s' := fun s K ni => by
      obtain ⟨T, R, g, S, Sh, B⟩ := K
      exact run_sound one_ok hA a _ qa s ⟨T, R, g, S, Sh, B.put h hA' (dis _ (B e he) ni)⟩
    by_cases i : InF O (xe h c0 X s EL e)
    · have B := K.choose_spec.choose_spec.choose_spec.2.2
      rcases putA_spec h rfl hA he hO' K J _ qo (B.put h hO' i) with ⟨W, q1, q2⟩ | ⟨s', K', ni⟩
      · obtain ⟨T, R, g, S, Sh, _⟩ := K
        exact run_sound one_ok hA o _ q1 s ⟨T, R, g, S, Sh, q2⟩
      · exact toA s' K' ni
    · exact toA s K i

/-- **An accepted tree leads to its exits.** -/
theorem into_of_run (h0 : 0 ≤ c0) (h1 : c0 < 1) {T : T8} (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) (m : MapQ n F EL) {PT : List (ℕ × ℕ × ℕ)} (hP : PathsOK h c0 F EL PT) {P : Mq}
    (eP : P = mkMq n F EL) {AU : List (ℕ × ℕ)} (hA : ∀ p ∈ AU, AutQ h F EL p.2) {Ls : List ℕ} {E nA nL : ℕ} (eE : E = EL.length) (eA : nA = AU.length) (eL : nL = Ls.length) {t : Tr} {Z : ℕ}
    (q : run (one T PT P) E nA nL AU Ls t Z = true) : Into h c0 F EL Z Ls := fun X s sep K => by
  subst eE eA eL
  exact run_sound h (fun C Z s0 q s K => by
    obtain ⟨T, R, g, S, Sh, B⟩ := K
    exact one_sound h h0 h1 HT m hP eP q sep S Sh B) hA t Z q s K

omit [NeZero N] h in
theorem fld_root : ∀ (E i : ℕ), i < E → fld (rootQ E) i = 12582912
  | 0, i, hi => by omega
  | E + 1, 0, _ => by show (12582912 + 16777216 * rootQ E) >>> (24 * 0) % 16777216 = _; rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_mul_mod_self_left]
  | E + 1, i + 1, hi => by
    show (12582912 + 16777216 * rootQ E) >>> (24 * (i + 1)) % 16777216 = _
    rw [show 24 * (i + 1) = 24 + 24 * i by ring, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 24, show (2 : ℕ) ^ 24 = 16777216 by norm_num, Nat.add_mul_div_left _ _ (by norm_num), show 12582912 / 16777216 = 0 by norm_num, zero_add]
    exact fld_root E i (by omega)
/-- the box without bounds -/
theorem start (h0 : 0 ≤ c0) (h1 : c0 < 1) (m : MapQ n F EL) {X : Fin n → V} {T : Atlas N} {R g : Fin N → Fin N → ℝ} {s : Equiv.Perm (Fin N)} (sep : SepL c0 X) (S : Seen h c0 X T R g s)
    (Sh : Shows T s (full h (triQ N n F))) : Cfg h c0 F EL (rootQ EL.length) X s := by
  refine ⟨T, R, g, S, Sh, fun i hi => ?_⟩
  rw [fld_root _ _ hi]
  refine inF_root ?_
  obtain ⟨l1, l2, l3⟩ := m.lab i hi
  refine xc_nonneg h1 ((sep.lift h (by linarith)).2 _ _ (s.injective.ne fun e => ?_))
  have e := congrArg Fin.val e
  rw [fin_val (N := N) (by omega), fin_val (N := N) (by omega)] at e
  rw [← e, Nat.mod_eq_of_lt l1] at l3; omega
/-- **A tree without exits excludes the triangulation.** -/
theorem Into.out (h0 : 0 ≤ c0) (h1 : c0 < 1) (m : MapQ n F EL) (q : Into h c0 F EL (rootQ EL.length) []) : SOutL h c0 (full h (triQ N n F)) := fun X T R g s sep S Sh => by
  obtain ⟨_, a, _⟩ := q X s sep (start h h0 h1 m sep S Sh)
  exact absurd a (by simp)
/-- the exits of one tree are the starts of others -/
theorem Into.trans {Z : ℕ} {Ls Ms : List ℕ} (q : Into h c0 F EL Z Ls) (k : ∀ W ∈ Ls, Into h c0 F EL W Ms) : Into h c0 F EL Z Ms := fun X s sep K => by
  obtain ⟨W, a, s', K'⟩ := q X s sep K
  exact k W a X s' sep K'
end Lines.Pair
#print axioms Lines.Pair.into_of_run
#print axioms Lines.Pair.Into.out
