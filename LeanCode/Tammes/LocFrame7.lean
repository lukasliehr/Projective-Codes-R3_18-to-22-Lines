import Tammes.LocBox
import Tammes.LocPass
import Tammes.LocSum
import Tammes.LocFrame7K

/-! # Leaves of the box chains around any centre, with vertices of degree 7

The statements of `Tammes/LocBox.lean` and `Tammes/LocPass.lean` for frames with corners below 90 degrees (`Frame.ok7`). -/

noncomputable section
namespace Tammes.Loc.K
open Real
open scoped RealInnerProductSpace

variable {N : ℕ} {c0 c1 : ℝ} {t : List (Triple N)}

theorem Frame.core7 (F : Frame) {A : List N3} (ok : F.ok7 A = true) {X Y : Fin F.N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT F.T X) (hY : ∀ i, ‖Y i‖ = 1)
    {E : List (Fin F.N × Fin F.N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = F.E)
    {M : List (Triple F.N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = F.M)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (n2 : ∀ f ∈ M, 0 < s * det3 (Y f.1) (Y f.2.1) (Y f.2.2))
    (big : Rt (ex X) (ex Y) F.E F.big) : ∃ Con : ℕ → ℕ → Bool, F.es.map (fun e => e.1.ix) = List.range F.E.length ∧
      (∀ e ∈ F.es, (e.1.At F.E ∧ e.2.At F.E) ∧ (Val Con (ex X) (ex Y) e.1.k ∧ Val Con (ex X) (ex Y) e.2.k) ∧
        (e.1.k.a < F.N ∧ e.1.k.b < F.N ∧ e.1.k.c < F.N) ∧ (e.2.k.a < F.N ∧ e.2.k.b < F.N ∧ e.2.k.c < F.N)) ∧
      ∀ (w : ℕ → ℝ) (n : ℕ), 0 < n → ∃ ξ : Bool → ℕ → ℝ, (∀ leg, ∀ j < n, (j : ℝ) ≤ ξ leg j * n ∧ ξ leg j * n ≤ (j + 1 : ℕ) ∧ 0 ≤ ξ leg j ∧ ξ leg j ≤ 1) ∧
        (F.es.map fun e => (∑ j ∈ Finset.range n, (Fg w (pth Con (ex X) (ex Y) (Con e.1.k.b e.1.k.c) (ξ (Con e.1.k.b e.1.k.c) j)) (tri e.1.k)
          + Fg w (pth Con (ex X) (ex Y) (Con e.2.k.b e.2.k.c) (ξ (Con e.2.k.b e.2.k.c) j)) (tri e.2.k))) * del (ex X) (ex Y) e.1.k.b e.1.k.c).sum = 0 := by
  simp only [Frame.ok7, Bool.and_eq_true, all_iff, Nat.beq_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨tm, perm⟩, chains⟩, short⟩, pos⟩, idx⟩, -⟩ := ok
  have mM (f : N3) (h : f ∈ F.M) : ∃ g ∈ M, f = ((g.1 : ℕ), (g.2.1 : ℕ), (g.2.2 : ℕ)) := by
    rw [← hM] at h
    obtain ⟨g, hg, e⟩ := List.mem_map.mp h
    exact ⟨g, hg, e.symm⟩
  have oX : ∀ f ∈ M, 0 < (1:ℝ) * det3 (X f.1) (X f.2.1) (X f.2.2) := by
    intro f hf
    have m : ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ)) ∈ F.M := hM ▸ List.mem_map.mpr ⟨f, hf, rfl⟩
    have q := pos _ m
    dsimp only at q
    rw [one_mul]
    exact dt_sound (T := F.T) hT hX f.1 f.2.1 f.2.2 q
  let Con (i j : ℕ) : Bool := has i j F.C
  have pt (i j : ℕ) (h : has i j F.E = true) : ∃ a b : Fin F.N, (a : ℕ) = i ∧ (b : ℕ) = j := by
    rw [← hE, has_iff] at h
    rcases h with h | h <;> obtain ⟨e, he, hh⟩ := List.mem_map.mp h <;> rw [Prod.ext_iff] at hh <;> obtain ⟨rfl, rfl⟩ := hh
    · exact ⟨_, _, rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl⟩
  have side (i j n : ℕ) (x d : Iv) (k : Bool) (h : F.side i j n x d k = true) :
      In x (ip (ex X) i j) ∧ In d (Loc.K.del (ex X) (ex Y) i j) ∧ k = Con i j ∧ (n < F.E.length ∧ has i j [F.E.getD n (0, 0)] = true) := by
    simp only [Frame.side, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨e, l⟩, hk⟩, a⟩, b⟩ := h
    obtain ⟨a', b', rfl, rfl⟩ := pt i j (has_getD e l)
    refine ⟨?_, sub_sound b (del_has (X := ex X) (Y := ex Y) e ▸ big.get n l), hk, l, e⟩
    unfold ip; rw [ex_val, ex_val]; exact near_sound hT hX a' b' a
  have cv (t : Tm) (h : F.tmOk7 A t = true) : Val Con (ex X) (ex Y) t.k ∧ cornerOk t.k = true ∧ Cls (cls A F.loose (tri t.k)) t.k ∧ t.At F.E := by
    simp only [Frame.tmOk7, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, w⟩ := h
    have a' := side _ _ _ _ _ _ a
    have b' := side _ _ _ _ _ _ b
    have c' := side _ _ _ _ _ _ c
    exact ⟨⟨a'.1, b'.1, c'.1, a'.2.1, b'.2.1, c'.2.1, a'.2.2.1, b'.2.2.1, c'.2.2.1⟩, d, cls_sound w, ⟨a'.2.2.2, b'.2.2.2, c'.2.2.2⟩⟩
  let ed (e : Tm × Tm) : Edge := ⟨0, e.1.k, e.2.k⟩
  have sy : ∀ i j, Con i j = Con j i := fun i j => has_comm i j _
  have ck (n : ℕ) (n0 : 0 < n) : BaseW n (F.es.map ed) F.M F.chains (cls A F.loose) := by
    refine ⟨n0, fun e he => ?_, fun e he => ?_, fun e he => ?_, ?_, ?_, fun c hc => by have := short c hc; unfold shortOk at this; rw [arc_eq, Nat.ble_eq] at this; exact this⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact ⟨(cv _ (tm e' he').1.1.1).2.1, (cv _ (tm e' he').1.1.2).2.1⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact ⟨(cv _ (tm e' he').1.1.1).2.2.1, (cv _ (tm e' he').1.1.2).2.2.1⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have t := tm e' he'
      unfold K.twin
      simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, ed]
      refine ⟨⟨t.1.2, t.2⟩, ?_⟩
      rw [(cv _ t.1.1.1).1.kx, (cv _ t.1.1.2).1.kx, t.1.2, t.2]
      exact sy _ _
    · rw [List.flatMap_map]; exact List.isPerm_iff.mp perm
    · have := List.isPerm_iff.mp chains
      simp only [arc_eq] at this
      exact this
  have sgn {Z : Fin F.N → V} {t : ℝ} (h : ∀ f ∈ M, 0 < t * det3 (Z f.1) (Z f.2.1) (Z f.2.2)) :
      ∀ f ∈ F.M, 0 < t * det3 (ex Z f.1) (ex Z f.2.1) (ex Z f.2.2) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mM f hf
    simp only [ex_val]
    exact h g hg
  have small (t : Tm) (h : F.tmOk7 A t = true) : t.k.a < F.N ∧ t.k.b < F.N ∧ t.k.c < F.N := by
    simp only [Frame.tmOk7, Frame.side, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨a, b⟩, -⟩, -⟩, -⟩ := h
    obtain ⟨a', b', h1, h2⟩ := pt _ _ (has_getD a.1.1.1.1 a.1.1.1.2)
    obtain ⟨a'', b'', h3, h4⟩ := pt _ _ (has_getD b.1.1.1.1 b.1.1.1.2)
    exact ⟨h3 ▸ a''.2, h1 ▸ a'.2, h2 ▸ b'.2⟩
  refine ⟨Con, idx, fun e he => ⟨⟨(cv _ (tm e he).1.1.1).2.2.2, (cv _ (tm e he).1.1.2).2.2.2⟩, ⟨(cv _ (tm e he).1.1.1).1, (cv _ (tm e he).1.1.2).1⟩,
    small _ (tm e he).1.1.1, small _ (tm e he).1.1.2⟩, fun w n n0 => ?_⟩
  have := (ck n n0).relation (X := ex X) (Y := ex Y) ⟨ex_unit hX, ex_unit hY, ⟨1, Or.inl rfl, sgn oX⟩, ⟨s, hs, sgn n2⟩, fun e he => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact ⟨(cv _ (tm e' he').1.1.1).1, (cv _ (tm e' he').1.1.2).1⟩, sy⟩ w
  simp only [List.map_map] at this
  exact this

/-- the lists of a frame with `Fin N` -/
structure Frame.Is7 (F : Frame) (A : List N3) (E : List (Fin N × Fin N)) (M : List (Triple N)) : Prop where
  N : F.N = N
  ok : F.ok7 A = true
  unit : unitOk F.T F.N = true
  E : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = F.E
  M : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = F.M

theorem Frame.Is7.leaf {F : Frame} {E : List (Fin N × Fin N)} {M : List (Triple N)} {A : List N3} (i : F.Is7 A E M) {cn cd ch cd' : ℤ} (hc : c0 = (cn : ℝ) / cd) (hc' : c1 = (ch : ℝ) / cd')
    {ρ : Fin N → Fin N} {B : ℕ} {start : List Iv} (h : enter t E M cn cd ch cd' F.T ρ B start = true) {fin : List Iv → Bool} (g : F.Goes start fin) {Y : Fin N → V}
    {σ : Equiv.Perm (Fin N)} (s : Sep c1 Y) (k : CertK.Rz c0 t B Y σ) : ∃ (X : Fin N → V) (τ : Equiv.Perm (Fin N)) (st : List Iv), (∀ i, ‖X i‖ = 1) ∧ NearT F.T X ∧
      (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ f ∈ M, 0 < s * det3 ((Y ∘ τ) f.1) ((Y ∘ τ) f.2.1) ((Y ∘ τ) f.2.2)) ∧ fin st = true ∧
      Rt (ex X) (ex (Y ∘ τ)) (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) st := by
  obtain ⟨hN, ok, un, hE, hM⟩ := i
  subst hN
  obtain ⟨X, hX, hT⟩ := exists_unit un
  obtain ⟨τ, a, e, he, o⟩ := enter_sound hc hc' h hX hT s k
  rw [hE] at a
  obtain ⟨st, f, q⟩ := g hX hT (Y := Y ∘ τ) (fun i => s.1 _) hE hM he o a
  exact ⟨X, τ, st, hX, hT, ⟨e, he, o⟩, f, by rw [hE]; exact q⟩

/-- **The box is empty.** -/
theorem Frame.Is7.dead {F : Frame} {E : List (Fin N × Fin N)} {M : List (Triple N)} {A : List N3} (i : F.Is7 A E M) {cn cd ch cd' : ℤ} (hc : c0 = (cn : ℝ) / cd) (hc' : c1 = (ch : ℝ) / cd')
    {ρ : Fin N → Fin N} {B : ℕ} {start : List Iv} (h : enter t E M cn cd ch cd' F.T ρ B start = true) (g : F.Goes start void) (Y : Fin N → V) (σ : Equiv.Perm (Fin N))
    (s : Sep c1 Y) : ¬ CertK.Rz c0 t B Y σ := fun k => by
  obtain ⟨X, τ, st, _, _, _, f, r⟩ := i.leaf hc hc' h g s k
  exact void_sound f r

/-- **The box leads to the neighbourhood of the centre**, for a part `E'`, `M'` of the edges and faces. -/
theorem Frame.Is7.near {F : Frame} {E E' : List (Fin N × Fin N)} {M M' : List (Triple N)} {A : List N3} (i : F.Is7 A E M) {cn cd ch cd' : ℤ} (hc : c0 = (cn : ℝ) / cd) (hc' : c1 = (ch : ℝ) / cd')
    {ρ : Fin N → Fin N} {B : ℕ} {start : List Iv} (h : enter t E M cn cd ch cd' F.T ρ B start = true) {p q : ℕ} (q0 : 0 < q) {m : List Bool} (g : F.Goes start (finM p q m))
    (hE : marks E' E m = true) (hM : ∀ f ∈ M', f ∈ M) {pr : Fin N → Fin N → ℝ} (hp : ∀ i j, pr i j = (gr F.T i j : ℝ) / 10 ^ 24) {dd : ℝ} (hd : dd = (p : ℝ) / q)
    (Y : Fin N → V) (σ : Equiv.Perm (Fin N)) (s : Sep c1 Y) (k : CertK.Rz c0 t B Y σ) : ∃ τ : Equiv.Perm (Fin N), Near E' M' pr dd (Y ∘ τ) := by
  obtain ⟨X, τ, st, hX, hT, ⟨e, he, o⟩, f, r⟩ := i.leaf hc hc' h g s k
  refine ⟨τ, fun e he => ?_, e, he, fun f hf => o f (hM f hf)⟩
  simp only [marks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hE
  obtain ⟨len, hE⟩ := hE
  obtain ⟨x, hx, rfl⟩ := hE e he
  unfold Rt at r
  rw [List.forall₂_map_left_iff] at r
  obtain ⟨n, hn, hh⟩ := List.getElem_of_mem hx
  rw [List.length_zip] at hn
  rw [List.getElem_zip, Prod.mk.injEq] at hh
  obtain ⟨rfl, hm⟩ := hh
  have n1 : n < E.length := by omega
  have hn' : n < st.length := by rw [← r.length_eq]; exact n1
  have w := (List.forall₂_iff_get.mp r).2 n n1 hn'
  have b := finM_sound f n (by omega) hn' hm
  simp only [List.get_eq_getElem] at w
  unfold In Loc.K.del ip at w
  rw [ex_val, ex_val, ex_val, ex_val] at w
  have qp : (0:ℝ) < q := by exact_mod_cast q0
  rw [hp, hd]
  exact fin_arith qp b.1 b.2 w.1 w.2 (gr_sound hT hX E[n].1 E[n].2)

end Tammes.Loc.K

namespace Tammes.Loc.K.Ps
open Real

theorem _root_.Tammes.Loc.K.Frame.goes_pass7 (F : Frame) {A : List N3} (ok : F.ok7 A = true) {start : List Iv} {l : List Pass} {fin : List Iv → Bool} (g : F.pass start l fin = true) : F.Goes start fin := by
  intro X Y hX hT hY E hE M hM s hs n2 r
  simp only [Frame.pass, Bool.and_eq_true] at g
  obtain ⟨Con, idx, h, rel⟩ := F.core7 ok hX hT hY hE hM hs n2 (subs_sound g.1 r)
  have go : ∀ (l : List Pass) (st : List Iv), runs F.N F.m F.es fin l st = true → Rt (ex X) (ex Y) F.E st → ∃ st, fin st = true ∧ Rt (ex X) (ex Y) F.E st := by
    intro l
    induction l with
    | nil => intro st h r; exact ⟨st, h, r⟩
    | cons p l ih =>
      intro st q r
      obtain ⟨st', a, b⟩ := Pass.sound idx h rel r q
      exact ih st' a b
  exact go l start g.2 r

end Tammes.Loc.K.Ps
