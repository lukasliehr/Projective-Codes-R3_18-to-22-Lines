import Lines.RimMap

/-! # The rim layer: every tile of the hull is paid by its three darts -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Lines.Forbid.Rim
open Tammes Hull27 Hull27.Atlas Star Lines.Gen
open Tammes.CertK.Blk (Bk)
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {p : Pat} {ψ : ℕ → Fin N} {r : Rw} {ds : List (ℕ × ℕ)} {a b v : ℕ}

/-! ### What a dart carries -/
variable (T p ψ r)
/-- weight of the corner at `u`; convexity and charge of the side -/
def cw (x u : Fin N) : ℤ := if Kd p ψ x u ∨ Mk T (Kd p ψ) x u then wt r.toRow (ix p ψ u) else (ce r.toRow (T.nbr u).card).w
def Af (x u : Fin N) : Poly := if Kd p ψ x u ∨ Kd p ψ u x then pol r.toRow (code (ix p ψ x) (ix p ψ u)) else r.p0
def Bf (x u : Fin N) : ℤ := if Kd p ψ x u ∨ Kd p ψ u x then chg r.toRow (code (ix p ψ x) (ix p ψ u)) else -r.z
/-- payment of the corner at `u`, of the side at the rim, a third of the payment of a known tile -/
def cpay (x u : Fin N) : ℝ := if Kd p ψ x u then 0 else if Mk T (Kd p ψ) x u then (rc r (ix p ψ u) : ℝ) / 65536 else ((ce r.toRow (T.nbr u).card).P : ℝ) / 65536
def rpay (x u : Fin N) : ℝ := if Rm (Kd p ψ) x u then (pm r (ix p ψ x) (ix p ψ u) : ℝ) / 65536 else 0
def kpay (x u : Fin N) : ℝ := Function.extend (dart (tr p ψ)) (fun e => ((r.m.getD e.1.1 0 : ℤ) : ℝ) / 65536 / 3) (fun _ => 0) (x, u)
def pay (x u : Fin N) : ℝ := cpay T p ψ r x u + rpay p ψ r x u + kpay p ψ r x u
variable {T p ψ r}

theorem pm_comm (ha : a < 64) (hb : b < 64) (ne : a / 2 ≠ b / 2) : pm r b a = pm r a b := by unfold pm; rw [key_comm ha hb ne]
theorem pm_anti (ne : a / 2 ≠ b / 2) : pm r (Lines.Gen.anti b) (Lines.Gen.anti a) = pm r a b := by unfold pm; rw [code_anti ne]
theorem rc_anti : rc r (Lines.Gen.anti a) = rc r a := by unfold rc; rw [show Nat.div (Lines.Gen.anti a) 2 = Nat.div a 2 from anti_div a]
theorem wide_anti : wide r p (Lines.Gen.anti a) = wide r p a := by unfold wide; rw [show Nat.div (Lines.Gen.anti a) 2 = Nat.div a 2 from anti_div a]

variable (X : Cx T τ c Y R g p ψ r ds)
include X

theorem Cx.kpay0 {x u : Fin N} (h : ¬ Kd p ψ x u) : kpay p ψ r x u = 0 := by
  unfold kpay
  rw [Function.extend_apply']
  rintro ⟨⟨e, j⟩, k⟩
  exact h ⟨_, _, ⟨e, j, rfl, rfl⟩, congrArg Prod.fst k, congrArg Prod.snd k⟩

theorem Cx.Af_comm (x u : Fin N) : Af p ψ r u x = Af p ψ r x u := by
  unfold Af
  by_cases h : Kd p ψ x u ∨ Kd p ψ u x
  · rw [if_pos h, if_pos h.symm]
    have key {x u : Fin N} (h : Kd p ψ x u) : pol r.toRow (code (ix p ψ u) (ix p ψ x)) = pol r.toRow (code (ix p ψ x) (ix p ψ u)) := by
      obtain ⟨a, b, h, rfl, rfl⟩ := h
      obtain ⟨ha, hb, ne⟩ := h.rng X.F
      rw [ix_of X.E h.lab.1, ix_of X.E h.lab.2]; unfold pol; rw [key_comm ha hb ne]
    exact h.elim key fun h => (key h).symm
  · rw [if_neg h, if_neg fun k => h k.symm]

/-! ### Values at labels -/
theorem Cx.Af_lab (ha : Lab p a) (hb : Lab p b) (h : Kd p ψ (ψ a) (ψ b) ∨ Kd p ψ (ψ b) (ψ a)) : Af p ψ r (ψ a) (ψ b) = pol r.toRow (code a b) := by
  unfold Af; rw [if_pos h, ix_of X.E ha, ix_of X.E hb]
theorem Cx.Bf_lab (ha : Lab p a) (hb : Lab p b) (h : Kd p ψ (ψ a) (ψ b) ∨ Kd p ψ (ψ b) (ψ a)) : Bf p ψ r (ψ a) (ψ b) = chg r.toRow (code a b) := by
  unfold Bf; rw [if_pos h, ix_of X.E ha, ix_of X.E hb]
theorem Cx.cw_lab (ha : Lab p a) {x : Fin N} (h : Kd p ψ x (ψ a) ∨ Mk T (Kd p ψ) x (ψ a)) : cw T p ψ r x (ψ a) = wt r.toRow a := by
  unfold cw; rw [if_pos h, ix_of X.E ha]
omit X in
theorem cw_free {x u : Fin N} (h : ¬ Kd p ψ x u) (k : ¬ Mk T (Kd p ψ) x u) : cw T p ψ r x u = (ce r.toRow (T.nbr u).card).w := by unfold cw; rw [if_neg (not_or.mpr ⟨h, k⟩)]
omit X in
theorem Af_free {x u : Fin N} (h : ¬ Kd p ψ x u) (k : ¬ Kd p ψ u x) : Af p ψ r x u = r.p0 := by unfold Af; rw [if_neg (not_or.mpr ⟨h, k⟩)]
omit X in
theorem Bf_free {x u : Fin N} (h : ¬ Kd p ψ x u) (k : ¬ Kd p ψ u x) : Bf p ψ r x u = -r.z := by unfold Bf; rw [if_neg (not_or.mpr ⟨h, k⟩)]
theorem Cx.cpay_lab (ha : Lab p a) {x : Fin N} (h : ¬ Kd p ψ x (ψ a)) (k : Mk T (Kd p ψ) x (ψ a)) : cpay T p ψ r x (ψ a) = (rc r a : ℝ) / 65536 := by
  unfold cpay; rw [if_neg h, if_pos k, ix_of X.E ha]
omit X in
theorem cpay_free {x u : Fin N} (h : ¬ Kd p ψ x u) (k : ¬ Mk T (Kd p ψ) x u) : cpay T p ψ r x u = ((ce r.toRow (T.nbr u).card).P : ℝ) / 65536 := by unfold cpay; rw [if_neg h, if_neg k]
theorem Cx.rpay_lab (ha : Lab p a) (hb : Lab p b) (h : Rm (Kd p ψ) (ψ a) (ψ b)) : rpay p ψ r (ψ a) (ψ b) = (pm r a b : ℝ) / 65536 := by
  unfold rpay; rw [if_pos h, ix_of X.E ha, ix_of X.E hb]
omit X in
theorem rpay_free {x u : Fin N} (h : ¬ Rm (Kd p ψ) x u) : rpay p ψ r x u = 0 := by unfold rpay; rw [if_neg h]

/-- a side that is not in the table -/
theorem Cx.no_side (ha : a < 64) (hb : b < 64) (ne : a / 2 ≠ b / 2) (h : ¬ PP p.faces a b) (k : ¬ PP p.faces b a) : pol r.toRow (code a b) = r.p0 ∧ chg r.toRow (code a b) = -r.z := by
  obtain ⟨ev, nd⟩ := grow_spec X.Q.gr
  have f : find r.toRow (key (code a b)) = ⟨key (code a b), r.p0, -r.z, -r.z⟩ := by
    rcases find_spec nd (key (code a b)) with ⟨h1, h2⟩ | h
    · exfalso
      have s := X.Q.seen _ h1
      rw [h2] at s
      have : code a b ∈ codes p.faces ∨ code b a ∈ codes p.faces := by
        rw [← code_swap ha hb ne]
        rcases of_key (code a b) with q | q
        · rw [← q] at s; exact s
        · rw [show key (code a b) = code a b ^^^ 65 by conv_rhs => rw [q]; rw [xor_xor65], xor_xor65] at s; exact s.symm
      rw [PP_code X.F ha hb, PP_code X.F hb ha] at this
      tauto
    · exact h.1
  refine ⟨by unfold pol; rw [f], ?_⟩
  rw [chg_eq]
  rw [key_eq] at f
  split_ifs at f ⊢ <;> rw [f]

/-! ### The four kinds of tiles -/
variable {L : List Bk} {nT : ℕ} {sT dT : List ℕ} (good : CertK.Blk.Good c nT sT dT L)
include good

theorem Cx.tile_known (kn : known L r.toRow p.faces = true) {x u y : Fin N} (t : T.Tri x u y) (h : Kd p ψ x u) : Paid c (cw T p ψ r) (Bf p ψ r) (Af p ψ r) (pay T p ψ r) x u y := by
  have h2 := X.whole _ _ _ t h
  have h3 := X.whole _ _ _ t.rot h2
  have t' := t
  obtain ⟨_, _, ⟨e, j, rfl, rfl⟩, rfl, rfl⟩ := h
  have k := (tri_all (tr_tri X.E X.H.map X.H.reg) e j).a.next
  obtain rfl : y = ψ (lab p.faces e (j + 2)) := t.a.next.symm.trans k
  have ln : p.faces.length = r.m.length := by
    unfold known at kn
    exact Nat.beq_eq.mp (Bool.and_eq_true _ _ ▸ kn).1
  have tb : TileBound c (sd r.toRow (lab p.faces e 0) (lab p.faces e 1)) (sd r.toRow (lab p.faces e 1) (lab p.faces e 2)) (sd r.toRow (lab p.faces e 2) (lab p.faces e 0)) (r.m.getD e.1 0) := by
    obtain ⟨i, s⟩ := e
    have k0 := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ kn).2 _ (getD_zip ln i)
    have k1 : TileBound c (sd r.toRow (cr p.faces i 0) (cr p.faces i 1)) (sd r.toRow (cr p.faces i 1) (cr p.faces i 2)) (sd r.toRow (cr p.faces i 2) (cr p.faces i 0)) (r.m.getD i 0) := tileOK_sound X.h1 good k0
    clear k
    cases s
    · exact k1
    · have r0 : cr p.faces i 0 / 2 ≠ cr p.faces i 1 / 2 := (X.F.rng i 0).2.2
      have r1 : cr p.faces i 1 / 2 ≠ cr p.faces i 2 / 2 := (X.F.rng i 1).2.2
      have r2 : cr p.faces i 2 / 2 ≠ cr p.faces i 0 / 2 := (X.F.rng i 2).2.2
      have k := TileBound.rot' (TileBound.rot' (TileBound.swap' k1))
      rw [← sd_anti r0, ← sd_anti (r := r.toRow) r1, ← sd_anti (r := r.toRow) r2] at k
      exact k
  have tj : TileBound c (sd r.toRow (lab p.faces e j) (lab p.faces e (j + 1))) (sd r.toRow (lab p.faces e (j + 1)) (lab p.faces e (j + 2))) (sd r.toRow (lab p.faces e (j + 2)) (lab p.faces e j)) (r.m.getD e.1 0) := by
    fin_cases j
    · exact tb
    · exact TileBound.rot' tb
    · exact TileBound.rot' (TileBound.rot' tb)
  refine ⟨r.m.getD e.1 0, ?_, ?_⟩
  · rw [X.cw_lab (lab_mem _ _) (.inl h3), X.cw_lab (lab_mem _ _) (.inl ⟨_, _, ⟨e, j, rfl, rfl⟩, rfl, rfl⟩), X.cw_lab (lab_mem _ _) (.inl h2), X.Af_lab (lab_mem _ _) (lab_mem _ _) (.inl ⟨_, _, ⟨e, j, rfl, rfl⟩, rfl, rfl⟩),
      X.Bf_lab (lab_mem _ _) (lab_mem _ _) (.inl ⟨_, _, ⟨e, j, rfl, rfl⟩, rfl, rfl⟩), X.Af_lab (lab_mem _ _) (lab_mem _ _) (.inl h2), X.Bf_lab (lab_mem _ _) (lab_mem _ _) (.inl h2),
      X.Af_lab (lab_mem _ _) (lab_mem _ _) (.inl h3), X.Bf_lab (lab_mem _ _) (lab_mem _ _) (.inl h3)]
    exact tj
  · have inj := dart_inj X.E X.F
    have val (j : Fin 3) : pay T p ψ r (ψ (lab p.faces e j)) (ψ (lab p.faces e (j + 1))) = ((r.m.getD e.1 0 : ℤ) : ℝ) / 65536 / 3 := by
      have q : Kd p ψ (ψ (lab p.faces e j)) (ψ (lab p.faces e (j + 1))) := ⟨_, _, ⟨e, j, rfl, rfl⟩, rfl, rfl⟩
      unfold pay cpay kpay
      rw [if_pos q, rpay_free fun k => k.1 q, zero_add, zero_add]
      exact inj.extend_apply (fun e : (Fin p.faces.length × Bool) × Fin 3 => ((r.m.getD e.1.1 0 : ℤ) : ℝ) / 65536 / 3) _ (e, j)
    have v0 := val j
    have v1 := val (j + 1)
    have v2 := val (j + 2)
    rw [j4] at v1
    rw [j3] at v2
    rw [v0, v1, v2]; linarith

theorem Cx.tile_free (ms : miss L r.p0 r.z r.cls = true) {x u y : Fin N} (t : T.Tri x u y) (h1 : ¬ Kd p ψ x u) (h2 : ¬ Kd p ψ u y) (h3 : ¬ Kd p ψ y x) (k1 : ¬ Kd p ψ u x) (k2 : ¬ Kd p ψ y u) (k3 : ¬ Kd p ψ x y) :
    Paid c (cw T p ψ r) (Bf p ψ r) (Af p ψ r) (pay T p ψ r) x u y := by
  have m1 : ¬ Mk T (Kd p ψ) x u := by unfold Mk Rm; rw [t.a.next]; tauto
  have m2 : ¬ Mk T (Kd p ψ) u y := by unfold Mk Rm; rw [t.b.next]; tauto
  have m3 : ¬ Mk T (Kd p ψ) y x := by unfold Mk Rm; rw [t.c.next]; tauto
  obtain ⟨x1, x2⟩ := ce_mem (r := r.toRow) X.eq X.C x
  obtain ⟨u1, u2⟩ := ce_mem (r := r.toRow) X.eq X.C u
  obtain ⟨y1, y2⟩ := ce_mem (r := r.toRow) X.eq X.C y
  have ind {e : Cl} (h : e ∈ r.cls) : (e.d, e.q) ∈ ds := by rw [← X.eq]; exact List.mem_map.mpr ⟨e, h, rfl⟩
  refine ⟨(ce r.toRow (T.nbr x).card).P + (ce r.toRow (T.nbr u).card).P + (ce r.toRow (T.nbr y).card).P, ?_, ?_⟩
  · rw [cw_free h1 m1, cw_free h2 m2, cw_free h3 m3, Af_free h1 k1, Af_free h2 k2, Af_free h3 k3, Bf_free h1 k1, Bf_free h2 k2, Bf_free h3 k3]
    exact miss_spec X.h1 good ms _ x1 _ u1 _ y1 (fits_of X.H X.h0 X.h2 X.C t (ind x1) (ind u1) (ind y1) x2.symm u2.symm y2.symm)
  · unfold pay
    rw [cpay_free h1 m1, cpay_free h2 m2, cpay_free h3 m3, rpay_free fun k => k1 k.2, rpay_free fun k => k2 k.2, rpay_free fun k => k3 k.2, X.kpay0 h1, X.kpay0 h2, X.kpay0 h3]
    push_cast; linarith

/-- one side at the rim -/
theorem Cx.tile_one (l1 : layer1 L r p = true) {x u y : Fin N} (t : T.Tri x u y) (h1 : ¬ Kd p ψ x u) (h2 : ¬ Kd p ψ u y) (h3 : ¬ Kd p ψ y x) (k1 : Kd p ψ u x) (k2 : ¬ Kd p ψ y u) (k3 : ¬ Kd p ψ x y) :
    Paid c (cw T p ψ r) (Bf p ψ r) (Af p ψ r) (pay T p ψ r) x u y := by
  have m1 : Mk T (Kd p ψ) x u := .inl ⟨h1, k1⟩
  have m2 : ¬ Mk T (Kd p ψ) u y := by unfold Mk Rm; rw [t.b.next]; tauto
  have m3 : Mk T (Kd p ψ) y x := by right; rw [t.c.next]; exact ⟨h1, k1⟩
  obtain ⟨y1, y2⟩ := ce_mem (r := r.toRow) X.eq X.C y
  set e := ce r.toRow (T.nbr y).card with he
  obtain ⟨a, b, h, rfl, rfl⟩ := k1
  obtain ⟨a1, b1, ne⟩ := h.rng X.F
  obtain ⟨la, lb⟩ := h.lab
  have nb : ¬ PP p.faces b a := fun k => h1 ⟨_, _, k, rfl, rfl⟩
  have q0 : ¬ Nat.beq e.q 0 = true := fun k => by
    have k := Nat.beq_eq.mp k
    have num := X.C.num (e.d, e.q) (by rw [← X.eq]; exact List.mem_map.mpr ⟨_, y1, rfl⟩)
    dsimp only at num
    rw [k, mul_zero, card_eq_zero] at num
    exact absurd (mem_filter.mpr ⟨mem_univ y, y2.symm⟩) (by rw [num]; simp)
  -- the corners at the two ends are not alone in their gaps
  have ca : ¬ Rim.closes r p a = true := fun k => k2 (by have := (both X.H.reg X.whole _ t.xu h1 (X.closes la k)).2; rwa [t.a.next] at this)
  have cb : ¬ Rim.closes r p b = true := fun k => k3 (both X.H.reg X.whole _ t.yx h3 (X.closes lb k)).1
  -- the test on one sheet gives both sheets
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℕ → ℕ → Prop, B1 = fun a b => TileBound c (sd r.toRow b a) (Forbid.mk (wt r.toRow a + e.w) r.p0 (-r.z)) (Forbid.mk (e.w + wt r.toRow b) r.p0 (-r.z)) (pm r a b + rc r a + rc r b + e.P) := ⟨_, rfl⟩
  have fl {a b : ℕ} (ne : a / 2 ≠ b / 2) (k : B1 (Lines.Gen.anti b) (Lines.Gen.anti a)) : B1 a b := by
    rw [hB1] at k ⊢
    dsimp only at k ⊢
    rw [sd_anti ne.symm, wt_anti, wt_anti, pm_anti ne, rc_anti, rc_anti] at k
    have k := TileBound.rot' (TileBound.rot' (TileBound.swap' k))
    rw [show wt r.toRow a + e.w = e.w + wt r.toRow a by ring, show e.w + wt r.toRow b = wt r.toRow b + e.w by ring, show pm r a b + rc r a + rc r b + e.P = pm r a b + rc r b + rc r a + e.P by ring]
    exact k
  have core {a b : ℕ} (i : Fin p.faces.length) (j : Fin 3) (ea : cr p.faces i j = a) (eb : cr p.faces i (j + 1) = b) (nb : ¬ PP p.faces b a) (ca : ¬ Rim.closes r p a = true) (cb : ¬ Rim.closes r p b = true) : B1 a b := by
    have k := List.all_eq_true.mp l1 _ (mem_crns.mpr ⟨i, j, rfl⟩)
    dsimp only at k
    rw [ea, eb] at k
    have h : PP p.faces a b := ⟨(i, false), j, ea, eb⟩
    obtain ⟨a1, b1, ne⟩ := h.rng X.F
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, seen_iff X.F b1 a1] at k
    rcases k with k | k | k | k
    · exact absurd k nb
    · exact absurd k ca
    · exact absurd k cb
    · have k := List.all_eq_true.mp k _ y1
      rw [Bool.or_eq_true, Bool.or_eq_true] at k
      rcases k.resolve_left q0 with k | k
      · rw [hB1]; exact tileOK_sound X.h1 good k
      · refine fl ne ?_
        rw [hB1]; exact tileOK_sound X.h1 good k
  have tb : B1 a b := by
    obtain ⟨⟨i, s⟩, j, ea, eb⟩ := h
    cases s
    · exact core i j ea eb nb ca cb
    · rw [(lab_true i j).1] at ea
      rw [(lab_true i j).2] at eb
      have ea' : cr p.faces i (sg j + 1) = Lines.Gen.anti a := by rw [← ea, anti_anti]
      have eb' : cr p.faces i (sg j) = Lines.Gen.anti b := by rw [← eb, anti_anti]
      have cl (d : ℕ) : Rim.closes r p (Lines.Gen.anti d) = Rim.closes r p d := by unfold Rim.closes; rw [show Nat.div (Lines.Gen.anti d) 2 = Nat.div d 2 from anti_div d]
      exact fl ne (core i (sg j) eb' ea' (fun k => nb (by have := k.anti X.F; rwa [anti_anti, anti_anti] at this)) (by rw [cl]; exact cb) (by rw [cl]; exact ca))
  rw [hB1] at tb
  refine ⟨pm r a b + rc r a + rc r b + e.P, ?_, ?_⟩
  · rw [X.cw_lab lb (.inr m3), X.cw_lab la (.inr m1), cw_free h2 m2, X.Af_lab lb la (.inr ⟨_, _, h, rfl, rfl⟩), X.Bf_lab lb la (.inr ⟨_, _, h, rfl, rfl⟩), Af_free h2 k2, Bf_free h2 k2, Af_free h3 k3, Bf_free h3 k3]
    exact tb
  · unfold pay
    rw [X.cpay_lab la h1 m1, cpay_free h2 m2, X.cpay_lab lb h3 m3, X.rpay_lab lb la ⟨h1, _, _, h, rfl, rfl⟩, rpay_free fun k => k2 k.2, rpay_free fun k => k3 k.2, X.kpay0 h1, X.kpay0 h2, X.kpay0 h3, pm_comm a1 b1 ne]
    push_cast; linarith

omit X good in
theorem rims_mem (H : Fine p.faces r.s.length) (h : PP p.faces a b) (k : ¬ PP p.faces b a) : (a, b) ∈ rims p.faces := by
  have q := h.rng H
  refine List.mem_filter.mpr ⟨?_, ?_⟩
  · obtain ⟨⟨i, s⟩, j, rfl, rfl⟩ := h
    unfold darts
    rw [List.mem_flatMap]
    cases s
    · exact ⟨_, mem_crns.mpr ⟨i, j, rfl⟩, List.mem_cons_self⟩
    · exact ⟨_, mem_crns.mpr ⟨i, sg j, rfl⟩, List.mem_cons_of_mem _ (List.mem_singleton.mpr (Prod.ext (lab_true i j).1 (lab_true i j).2))⟩
  · dsimp only
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, seen_iff H q.2.1 q.1]; exact k

/-- two sides at the rim that meet in `u`, and perhaps the third one -/
theorem Cx.tile_two (l2 : layer2 L r p = true) {x u y : Fin N} (t : T.Tri x u y) (h1 : ¬ Kd p ψ x u) (h2 : ¬ Kd p ψ u y) (h3 : ¬ Kd p ψ y x) (k1 : Kd p ψ u x) (k2 : Kd p ψ y u) :
    Paid c (cw T p ψ r) (Bf p ψ r) (Af p ψ r) (pay T p ψ r) x u y := by
  have m1 : Mk T (Kd p ψ) x u := .inl ⟨h1, k1⟩
  have m2 : Mk T (Kd p ψ) u y := .inl ⟨h2, k2⟩
  have m3 : Mk T (Kd p ψ) y x := by right; rw [t.c.next]; exact ⟨h1, k1⟩
  have Kvb := k1
  have Kav := k2
  obtain ⟨v, b, hvb, rfl, rfl⟩ := k1
  obtain ⟨a, v', hav, rfl, e⟩ := k2
  obtain ⟨lv, lb⟩ := hvb.lab
  obtain ⟨la, lv'⟩ := hav.lab
  obtain rfl := X.E.inj _ _ lv' lv e
  obtain ⟨v1, b1, nvb⟩ := hvb.rng X.F
  obtain ⟨a1, -, nav⟩ := hav.rng X.F
  have nab := X.half la lb t.yx
  have n1 : ¬ PP p.faces b v' := fun k => h1 ⟨_, _, k, rfl, rfl⟩
  have n2 : ¬ PP p.faces v' a := fun k => h2 ⟨_, _, k, rfl, rfl⟩
  have n3 : ¬ PP p.faces a b := fun k => h3 ⟨_, _, k, rfl, rfl⟩
  have n4 : ¬ PP p.faces a (Lines.Gen.anti b) := fun k => X.H.not_both X.h0 X.h2 t.yx (by have := X.edge ⟨_, _, k, rfl, rfl⟩; rwa [X.E.anti _ lb] at this)
  have n5 : ¬ PP p.faces (Lines.Gen.anti b) a := fun k => X.H.not_both X.h0 X.h2 t.yx (by have := X.H.reg.rev (X.edge ⟨_, _, k, rfl, rfl⟩); rwa [X.E.anti _ lb] at this)
  have nw : ¬ Rim.wide r p v' = true := fun k => by
    obtain ⟨w1, w2⟩ := X.wide lv k
    exact w2 (alone X.H.reg X.whole _ t.xu h1 Kvb (by rw [t.a.next]; exact Kav) w1)
  -- the test for one parity of `v` gives both
  have core {a v b : ℕ} (hav : PP p.faces a v) (hvb : PP p.faces v b) (n1 : ¬ PP p.faces b v) (n2 : ¬ PP p.faces v a) (n3 : ¬ PP p.faces a b) (n4 : ¬ PP p.faces a (Lines.Gen.anti b)) (n5 : ¬ PP p.faces (Lines.Gen.anti b) a) (nw : ¬ Rim.wide r p v = true) (ev : v % 2 = 0) :
      TileBound c (sd r.toRow v a) (sd r.toRow a b) (sd r.toRow b v) (pm r a v + pm r v b + (if PP p.faces b a then pm r a b else 0) + rc r v + rc r a + rc r b) := by
    have k := List.all_eq_true.mp l2 _ (rims_mem X.F hav n2)
    dsimp only at k
    rw [Bool.or_eq_true, Bool.or_eq_true] at k
    rcases k with k | k | k
    · exact absurd (Nat.beq_eq.mp k) (by rw [show Nat.land v 1 = v % 2 from Nat.and_one_is_mod _, ev]; norm_num)
    · exact absurd k nw
    · have k := List.all_eq_true.mp k _ (rims_mem X.F hvb n1)
      dsimp only at k
      have la := (hav.rng X.F).1
      have lb := (hvb.rng X.F).2.1
      rw [Bool.or_eq_true, Bool.or_eq_true] at k
      rcases k with k | k | k
      · rw [Nat.beq_refl] at k; simp at k
      · unfold joined at k
        rw [Bool.or_eq_true, Bool.or_eq_true, seen_iff X.F la lb, seen_iff X.F la (anti_lt lb), seen_iff X.F (anti_lt lb) la] at k
        exact absurd k (not_or.mpr ⟨n3, not_or.mpr ⟨n4, n5⟩⟩)
      · have k := tileOK_sound X.h1 good k
        have q : (bif seen p.faces b a then pm r a b else 0) = if PP p.faces b a then pm r a b else 0 := by
          by_cases s : PP p.faces b a
          · rw [if_pos s, (seen_iff X.F lb la).mpr s, cond_true]
          · rw [if_neg s, show seen p.faces b a = false by rw [Bool.eq_false_iff, ne_eq, seen_iff X.F lb la]; exact s, cond_false]
        rw [q] at k; exact k
  have tb : TileBound c (sd r.toRow v' a) (sd r.toRow a b) (sd r.toRow b v') (pm r a v' + pm r v' b + (if PP p.faces b a then pm r a b else 0) + rc r v' + rc r a + rc r b) := by
    rcases Nat.mod_two_eq_zero_or_one v' with ev | ev
    · exact core hav hvb n1 n2 n3 n4 n5 nw ev
    · have an {a b : ℕ} : PP p.faces (Lines.Gen.anti b) (Lines.Gen.anti a) ↔ PP p.faces a b := ⟨fun k => by have := k.anti X.F; rwa [anti_anti, anti_anti] at this, fun k => k.anti X.F⟩
      have k := core (hvb.anti X.F) (hav.anti X.F) (by rw [an]; exact n2) (by rw [an]; exact n1) (by rw [an]; exact n3) (by rw [anti_anti]; exact n5) (by rw [anti_anti]; exact n4) (by rw [wide_anti]; exact nw) (by rw [anti_mod, ev])
      rw [sd_anti nvb.symm, sd_anti nab, sd_anti nav.symm, pm_anti nvb, pm_anti nav, pm_anti nab, rc_anti, rc_anti, rc_anti, if_congr an rfl rfl] at k
      have k := TileBound.swap' k
      rw [show pm r a v' + pm r v' b + (if PP p.faces b a then pm r a b else 0) + rc r v' + rc r a + rc r b = pm r v' b + pm r a v' + (if PP p.faces b a then pm r a b else 0) + rc r v' + rc r b + rc r a by ring]
      exact k
  have third : Af p ψ r (ψ a) (ψ b) = pol r.toRow (code a b) ∧ Bf p ψ r (ψ a) (ψ b) = chg r.toRow (code a b) ∧ rpay p ψ r (ψ a) (ψ b) = ((if PP p.faces b a then pm r a b else 0 : ℤ) : ℝ) / 65536 := by
    by_cases k : PP p.faces b a
    · have q : Kd p ψ (ψ b) (ψ a) := ⟨_, _, k, rfl, rfl⟩
      rw [if_pos k]
      exact ⟨X.Af_lab la lb (.inr q), X.Bf_lab la lb (.inr q), X.rpay_lab la lb ⟨h3, q⟩⟩
    · have q : ¬ Kd p ψ (ψ b) (ψ a) := fun q => k ((Kd_iff X.E lb la).mp q)
      obtain ⟨s1, s2⟩ := X.no_side a1 b1 nab n3 k
      rw [if_neg k, s1, s2]
      exact ⟨Af_free h3 q, Bf_free h3 q, by rw [rpay_free fun k => q k.2]; simp⟩
  obtain ⟨t1, t2, t3⟩ := third
  refine ⟨pm r a v' + pm r v' b + (if PP p.faces b a then pm r a b else 0) + rc r v' + rc r a + rc r b, ?_, ?_⟩
  · rw [X.cw_lab lb (.inr m3), X.cw_lab lv (.inr m1), X.cw_lab la (.inr m2), X.Af_lab lb lv (.inr Kvb), X.Bf_lab lb lv (.inr Kvb), X.Af_lab lv la (.inr Kav), X.Bf_lab lv la (.inr Kav), t1, t2]
    exact TileBound.rot' (TileBound.rot' tb)
  · unfold pay
    rw [X.cpay_lab lv h1 m1, X.cpay_lab la h2 m2, X.cpay_lab lb h3 m3, X.rpay_lab lb lv ⟨h1, Kvb⟩, X.rpay_lab lv la ⟨h2, Kav⟩, t3, X.kpay0 h1, X.kpay0 h2, X.kpay0 h3, pm_comm v1 b1 nvb, pm_comm a1 v1 nav]
    push_cast; linarith

/-- **Every tile is paid by its darts.** -/
theorem Cx.paid (kn : known L r.toRow p.faces = true) (ms : miss L r.p0 r.z r.cls = true) (l1 : layer1 L r p = true) (l2 : layer2 L r p = true) {x u y : Fin N} (t : T.Tri x u y) :
    Paid c (cw T p ψ r) (Bf p ψ r) (Af p ψ r) (pay T p ψ r) x u y := by
  by_cases h1 : Kd p ψ x u
  · exact X.tile_known good kn t h1
  have h2 : ¬ Kd p ψ u y := fun k => h1 (X.whole _ _ _ t.rot.rot (X.whole _ _ _ t.rot k))
  have h3 : ¬ Kd p ψ y x := fun k => h1 (X.whole _ _ _ t.rot.rot k)
  by_cases k1 : Kd p ψ u x <;> by_cases k2 : Kd p ψ y u <;> by_cases k3 : Kd p ψ x y
  · exact X.tile_two good l2 t h1 h2 h3 k1 k2
  · exact X.tile_two good l2 t h1 h2 h3 k1 k2
  · exact (X.tile_two good l2 t.rot.rot h3 h1 h2 k3 k1).rot.rot
  · exact X.tile_one good l1 t h1 h2 h3 k1 k2 k3
  · exact (X.tile_two good l2 t.rot h2 h3 h1 k2 k3).rot
  · exact (X.tile_one good l1 t.rot h2 h3 h1 k2 k3 k1).rot
  · exact (X.tile_one good l1 t.rot.rot h3 h1 h2 k3 k1 k2).rot.rot
  · exact X.tile_free good ms t h1 h2 h3 k1 k2 k3

end Lines.Forbid.Rim
end
#print axioms Lines.Forbid.Rim.Cx.paid
