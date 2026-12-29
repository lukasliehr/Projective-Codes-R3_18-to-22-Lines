import Lines.CertPairEnd
import Lines.LocPass

/-! # The end of a tree in a neighbourhood with edges without an upper bound

`NearU` (`Lines/LocPass.lean`): all inner products on the edges `E` are smaller than those of the reference by at most `del`, on the edges `U` also larger by at most `del`.
`ends_cap`: a tree with exits in such neighbourhoods of the reference `X` ends at sets of lines that are congruent to `X`. -/

noncomputable section
namespace Lines.Pair
open Tammes Tammes.CertK Lines Lines.LocK
open scoped RealInnerProductSpace

/-- the field `f` of a side: all inner products are at least `tp / 10 ^ 24 - dn / dd`; `c0 = cn / cd` -/
def above (cn cd tp dn dd : ℤ) (f : ℕ) : Bool :=
  decide (f / 4096 ≠ 3072 ∧ (tp * dd - dn * 10 ^ 24) * (1024 * cd) ≤ (1024 * cn - (cd - cn) * ((f / 4096 : ℕ) : ℤ)) * (10 ^ 24 * dd))

theorem above_ok {cn cd tp dn dd : ℤ} {f : ℕ} (hd : 0 < cd) (hn : cn < cd) (dd0 : 0 < dd) (h : above cn cd tp dn dd f = true) {p : ℝ}
    (k : InF f (xc ((cn : ℝ) / cd) p)) : -((dn : ℝ) / dd) ≤ p - (tp : ℝ) / 10 ^ 24 := by
  obtain ⟨ne, a⟩ := of_decide_eq_true h
  have k2 := k.2.resolve_left ne
  clear ne k
  generalize f / 4096 = hi at a k2
  have hd' : (0 : ℝ) < cd := by exact_mod_cast hd
  have hn' : (0 : ℝ) < cd - cn := by have : (cn : ℝ) < cd := by exact_mod_cast hn
                                     linarith
  have dd' : (0 : ℝ) < dd := by exact_mod_cast dd0
  have e : xc ((cn : ℝ) / cd) p = (cn - cd * p) / (cd - cn) := by unfold xc; field_simp
  rw [e] at k2
  have k2' : 1024 * (cn - cd * p) ≤ (hi : ℝ) * (cd - cn) := by rw [← mul_div_assoc, div_le_iff₀ hn'] at k2; exact k2
  have a' : ((tp : ℝ) * dd - dn * 10 ^ 24) * (1024 * cd) ≤ (1024 * cn - (cd - cn) * (hi : ℝ)) * (10 ^ 24 * dd) := by exact_mod_cast a
  have q : (0 : ℝ) < 10 ^ 24 * dd := by positivity
  have u1 : ((tp : ℝ) * dd - dn * 10 ^ 24) * (1024 * cd) ≤ p * (10 ^ 24 * dd) * (1024 * cd) := by
    refine a'.trans ((mul_le_mul_of_nonneg_right (?_ : _ ≤ 1024 * cd * p) q.le).trans (le_of_eq (by ring))); linarith
  have v1 := le_of_mul_le_mul_right u1 (by positivity)
  have e2 : (tp : ℝ) / 10 ^ 24 - (dn : ℝ) / dd ≤ p := by
    rw [div_sub_div _ _ (by positivity) dd'.ne', div_le_iff₀ q]; linarith
  linarith

variable {n N F G : ℕ} [NeZero N] {EL : List (ℕ × ℕ)} {c0 : ℝ} (h : N = n + n)

/-- the test of an exit box: the edges `E` of the reference are edges of the map; `U`: with both bounds, the others only with the lower bound -/
def capQ (n : ℕ) (EL : List (ℕ × ℕ)) (E U : List (Fin N × Fin N)) (cn cd : ℤ) (tp : Fin N → Fin N → ℤ) (dn dd : ℤ) (W Z : ℕ) : Bool :=
  endQ n EL U cn cd tp dn dd W Z && E.all fun e => U.elem e || (dartQ n EL (ap n W e.1.1) (ap n W e.2.1) && above cn cd (tp e.1 e.2) dn dd (fld Z (eidQ n EL (ap n W e.1.1) (ap n W e.2.1))))

/-- a configuration in an exit box that passes the test is in the neighbourhood -/
theorem Cfg.near_cap {Z : ℕ} {X : Fin n → V} {s : Equiv.Perm (Fin N)} (C : Cfg h c0 F EL Z X s) {v w : ℕ} (iso : isoQ n F G v w = true) {E U : List (Fin N × Fin N)} {cn cd dn dd : ℤ}
    {tp : Fin N → Fin N → ℤ} (hc : c0 = (cn : ℝ) / cd) (e : capQ n EL E U cn cd tp dn dd w Z = true) :
    ∃ ρ : Equiv.Perm (Fin N), Comm h ρ ∧ NearU E U (full h (triQ N n G)) (fun i j => (tp i j : ℝ) / 10 ^ 24) ((dn : ℝ) / dd) (lift h X ∘ ρ) := by
  unfold capQ at e
  rw [Bool.and_eq_true] at e
  obtain ⟨e0, e2⟩ := e
  have dd0 := e0
  unfold endQ at dd0
  rw [Bool.and_eq_true] at dd0
  obtain ⟨hd, hn, dd0⟩ := of_decide_eq_true dd0.1
  obtain ⟨T, R, g, S, Sh, B⟩ := C
  obtain ⟨ρ, c, h3, _, m2⟩ := isoQ_sound h iso
  have fv : ∀ x : Fin N, fin N x.1 = x := fun x => Fin.ext (Nat.mod_eq_of_lt x.2)
  have wv : ∀ x : Fin N, ρ.symm x = fin N (ap n w x.1) := fun x => by
    have := (h3 x.1 (by have := x.2; omega)).1
    rwa [fv] at this
  have both : ∀ e ∈ U, |⟪(lift h X ∘ (ρ.symm.trans s)) e.1, (lift h X ∘ (ρ.symm.trans s)) e.2⟫ - (tp e.1 e.2 : ℝ) / 10 ^ 24| ≤ (dn : ℝ) / dd := fun e he => by
    unfold endQ at e0
    simp only [Bool.and_eq_true, List.all_eq_true] at e0
    obtain ⟨a, b⟩ := e0.2 e he
    have d := dartQ_sound a
    have k := B _ d.lt
    rw [d.xe_eq h S.comm, ← wv, ← wv] at k
    rw [hc] at k
    exact inside_ok hd hn dd0 b k
  refine ⟨ρ.symm.trans s, c.symm.trans S.comm, fun e he => ?_, fun e he => (abs_le.mp (both e he)).2, ?_⟩
  · have q := List.all_eq_true.mp e2 e he
    rw [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq, Bool.and_eq_true] at q
    rcases q with q | ⟨a, b⟩
    · exact (abs_le.mp (both e q)).1
    · have d := dartQ_sound a
      have k := B _ d.lt
      rw [d.xe_eq h S.comm, ← wv, ← wv] at k
      rw [hc] at k
      exact above_ok hd hn dd0 b k
  · obtain ⟨e, he, o⟩ := S.toMetric.ori
    refine ⟨e, he, fun f hf => ?_⟩
    have k := HasT.tri (s := s) Sh (m2 f hf)
    have := o _ _ k.xu
    rw [k.a.next] at this; exact this

/-- **A tree with exits in the neighbourhood of one reference.** `D`: the renumberings that lead from the labels of the certificate to those of the reference, and back;
`u`: local uniqueness of `X` in the neighbourhood. -/
theorem ends_cap (h0 : 0 ≤ c0) (h1 : c0 < 1) (m : MapQ n F EL) {Ls : List ℕ} (q : Into h c0 F EL (rootQ EL.length) Ls) {D : List (ℕ × ℕ)} (ne : D ≠ [])
    (iso : (D.all fun d => isoQ n F G d.1 d.2) = true) {E U : List (Fin N × Fin N)} {cn cd dn dd : ℤ} {tp : Fin N → Fin N → ℤ}
    (e : (Ls.all fun Z => D.any fun d => capQ n EL E U cn cd tp dn dd d.2 Z) = true) (hc : c0 = (cn : ℝ) / cd) {c : ℝ} (c1 : -1 ≤ c) (cc : c ≤ c0) {X : Fin n → V}
    (u : ∀ Z : Fin n → V, SepL c Z → NearU E U (full h (triQ N n G)) (fun i j => (tp i j : ℝ) / 10 ^ 24) ((dn : ℝ) / dd) (lift h Z) → CongruentL Z X) :
    SEndL h c0 c (full h (triQ N n G)) fun Y => CongruentL Y X := fun Y T R g s sep S Sh => by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨Z, hZ, s', C⟩ := Into.exits h h0 h1 m q (List.all_eq_true.mp iso d hd) (sep.mono cc) S Sh
  obtain ⟨d', hd', e'⟩ := List.any_eq_true.mp (List.all_eq_true.mp e Z hZ)
  obtain ⟨ρ, r, near⟩ := C.near_cap h (List.all_eq_true.mp iso d' hd') hc e'
  rw [r.lift] at near
  exact (r.congruent Y).symm.trans (u _ (sep.pull c1 r) near)
end Lines.Pair
#print axioms Lines.Pair.ends_cap
