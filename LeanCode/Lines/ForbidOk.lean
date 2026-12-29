import Lines.ForbidMiss
import Tammes.GenShow
import Tammes.GenCheck
import Tammes.GenFlip
import Tammes.GenBytes
import Mathlib.Data.Nat.SuccPred
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.GeomSum
import Tammes.GeoCount

/-! # Small forbidden maps: the test of a row is correct

`rowOK_sound`: a row that passes `rowOK` (`Lines/ForbidK.lean`) proves that the pattern does not occur in the hull of antipodal points with the given degrees. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas Star Lines.Gen
open Tammes.CertK.Blk (Bk)
variable {N n : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {p : Pat} {ψ : ℕ → Fin N} {r : Row} {ds : List (ℕ × ℕ)}

/-! ### The entries of the degrees -/
/-- the entry of the degree `d` -/
def ce (r : Row) (d : ℕ) : Cl := if h : ∃ e ∈ r.cls, e.d = d then Classical.choose h else ⟨0, 0, 0, 0⟩
theorem ce_of (eq : r.cls.map (fun e => (e.d, e.q)) = ds) (nd : (ds.map Prod.fst).Nodup) {e : Cl} (he : e ∈ r.cls) : ce r e.d = e := by
  have h : ∃ f ∈ r.cls, f.d = e.d := ⟨e, he, rfl⟩
  unfold ce
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  rw [← eq, List.map_map] at nd
  exact List.inj_on_of_nodup_map nd h1 he h2
theorem ce_mem (eq : r.cls.map (fun e => (e.d, e.q)) = ds) (C : Cls T ds) (v : Fin N) : ce r (T.nbr v).card ∈ r.cls ∧ (ce r (T.nbr v).card).d = (T.nbr v).card := by
  obtain ⟨q, hq⟩ := C.mem v
  rw [← eq] at hq
  obtain ⟨e, he, h⟩ := List.mem_map.mp hq
  have d := congrArg Prod.fst h
  dsimp only at d
  rw [← d, ce_of eq C.nd he]; exact ⟨he, rfl⟩

theorem base_le (eq : r.cls.map (fun e => (e.d, e.q)) = ds) (C : Cls T ds) :
    2 * (base r.cls : ℝ) ≤ scale * ∑ v, (2 * Real.pi * (ce r (T.nbr v).card).w - (T.nbr v).card * (((ce r (T.nbr v).card).P : ℝ) / 65536)) := by
  rw [C.sum fun d => 2 * Real.pi * (ce r d).w - d * (((ce r d).P : ℝ) / 65536), ← eq, List.map_map]
  have key : ∀ l : List Cl, (∀ e ∈ l, e ∈ r.cls) → 2 * (base l : ℝ) ≤
      scale * (l.map ((fun e : ℕ × ℕ => 2 * (e.2 : ℝ) * (2 * Real.pi * (ce r e.1).w - e.1 * (((ce r e.1).P : ℝ) / 65536))) ∘ fun e => (e.d, e.q))).sum := by
    intro l
    induction l with
    | nil => intro _; simp [base]
    | cons a l ih =>
      intro h
      have i := ih fun e he => h e (List.mem_cons_of_mem _ he)
      have b : base (a :: l) = (a.q : ℤ) * (ends a.w piL piH - a.d * a.P * scl) + base l := by unfold base; rw [List.map_cons, List.sum_cons]
      rw [b, List.map_cons, List.sum_cons, mul_add]
      simp only [Function.comp_apply]
      rw [ce_of eq C.nd (h a List.mem_cons_self)]
      have z := mul_le_mul_of_nonneg_left (ends_le (a := a.w) pi_bounds.1 pi_bounds.2) (by positivity : (0 : ℝ) ≤ 2 * a.q)
      push_cast
      have s : (scl : ℝ) = scale / 65536 := by norm_num [scl, scale]
      rw [s]
      linarith only [z, i]
  exact key r.cls fun _ h => h

/-! ### All tests together -/
theorem shape_iff {pr : Rows.Sparse.Prices} (h : shape pr ds p r = true) :
    r.cls.map (fun e => (e.d, e.q)) = ds ∧ Fine p.faces r.s.length ∧ (∀ i < r.s.length, 1 ≤ nc p.faces i) ∧ Ready p r ∧ 0 ≤ r.z ∧ nonneg r.p0 = true ∧
      r.path.all (pathOK pr) = true ∧ r.star.all (starOK pr p) = true ∧ conv r (mask (codes p.faces)) = true ∧ (loads p r).all (fun e => r.tab.any fun t => Nat.beq t.k e.1) = true ∧
      bal r (mask (codes p.faces)) (loads p r) = true := by
  unfold shape at h
  simp only [ff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, h12, h13, h14⟩ := h
  refine ⟨h1, ⟨fun i j => ?_, (distinct_ok h6).1⟩, fun i hi => ?_, ⟨fun q hq => ?_, fun q hq => ?_, (distinct_ok h5).1, h9, fun e he => ?_⟩, h7, h8, h10, h11, h12, h13, h14⟩
  · have k := List.all_eq_true.mp h2 _ (mem_crns.mpr ⟨i, j, rfl⟩)
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq] at k
    exact ⟨k.1, k.2.1, k.2.2⟩
  · exact Nat.ble_eq.mp (List.all_eq_true.mp h3 i (List.mem_range.mpr hi))
  · have k := List.all_eq_true.mp h4 q hq
    simp only [Bool.and_eq_true, Nat.ble_eq] at k
    exact k.1
  · have k := List.all_eq_true.mp h4 q hq
    simp only [Bool.and_eq_true, Nat.ble_eq] at k
    exact k.2
  · have k := List.all_eq_true.mp h14 e he
    simp only [Bool.and_eq_true, Bool.or_eq_true, mask_bit] at k
    exact k.1

theorem nonneg_pos {a : Poly} (h : nonneg a = true) : Pos a := by
  unfold nonneg at h
  have k : 0 ≤ a.1 ∧ 0 ≤ a.2.1 ∧ 0 ≤ a.2.2 := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
  exact k

theorem isum_eq (f : ℕ → ℤ) (n : ℕ) : isum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

/-- the multipliers -/
theorem gain_le {pr : Rows.Sparse.Prices} (E : Embeds T τ p ψ) (F : Fine p.faces n) (H : IsHullA τ T c Y R g) (sep : Sep c Y) (h0 : 0 ≤ c) (hc : c < 1) (h2 : 1 ≤ 2 * c ^ 2) (B : Rows.Sparse.Bounds pr T c Y) (Q : Ready p r)
    (hp : r.path.all (pathOK pr) = true) (hs : r.star.all (starOK pr p) = true) (lk : (loads p r).all (fun e => r.tab.any fun t => Nat.beq t.k e.1) = true) :
    (gain pr p r : ℝ) ≤ 1000000 * ((loads p r).map fun e => (e.2 : ℝ) * xc c Y ψ e.1).sum := by
  have ink {k : ℕ} {m : ℤ} (h : (k, m) ∈ loads p r) : k ∈ codes p.faces ∨ k ^^^ 65 ∈ codes p.faces := by
    obtain ⟨t, ht, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp lk _ h)
    have e := Nat.beq_eq.mp e
    dsimp only at e
    rw [← e]; exact Q.seen t ht
  have flat {α : Type} (f : α → List ℕ) (m : α → ℤ) (fee : α → ℕ) : ∀ l : List α, (∀ a ∈ l, 0 ≤ m a ∧ (fee a : ℝ) ≤ 1000000 * ((f a).map (xc c Y ψ)).sum) →
      ((l.map fun a => m a * (fee a : ℤ)).sum : ℝ) ≤ 1000000 * ((l.flatMap fun a => (f a).map fun k => (k, m a)).map fun e => (e.2 : ℝ) * xc c Y ψ e.1).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro h
      have i := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      obtain ⟨m0, k⟩ := h a List.mem_cons_self
      have k := mul_le_mul_of_nonneg_left k (by exact_mod_cast m0 : (0 : ℝ) ≤ m a)
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map]
      have e : ((f a).map ((fun e : ℕ × ℤ => (e.2 : ℝ) * xc c Y ψ e.1) ∘ fun k => (k, m a))).sum = m a * ((f a).map (xc c Y ψ)).sum := by
        rw [← List.sum_map_mul_left]; rfl
      rw [e]; push_cast at i ⊢; linarith only [i, k]
  unfold gain
  have e : loads p r = (r.path.flatMap fun q => (steps (q.2.headD 0) q.2.tail).map fun k => (k, q.1)) ++ r.star.flatMap fun q => (star p.faces q.2 (dgr p.degs q.2)).map fun k => (k, q.1) := rfl
  have a1 := flat (fun q : ℤ × List ℕ => steps (q.2.headD 0) q.2.tail) (fun q => q.1) (fun q => pr.path q.2.tail.length) r.path fun q hq => by
    have k := List.all_eq_true.mp hp q hq
    simp only [pathOK, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq, List.all_eq_true] at k
    obtain ⟨⟨k1, k2⟩, k3, k4, k5⟩ := k
    refine ⟨k2, ?_⟩
    have seen : ∀ k ∈ steps (q.2.headD 0) q.2.tail, k ∈ codes p.faces ∨ k ^^^ 65 ∈ codes p.faces := fun k hk =>
      ink (m := q.1) (by rw [e]; exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, hq, List.mem_map.mpr ⟨k, hk, rfl⟩⟩))
    obtain ⟨m, _ | ⟨a, l⟩⟩ := q
    · simp at k3
    · exact path_pay E F H sep h0 hc h2 B (k1 a List.mem_cons_self) (fun b hb => k1 b (List.mem_cons_of_mem _ hb)) (by simpa using k3) k4 k5 seen
  have a2 := flat (fun q : ℤ × ℕ => star p.faces q.2 (dgr p.degs q.2)) (fun q => q.1) (fun q => pr.star (dgr p.degs q.2)) r.star fun q hq => by
    have k := List.all_eq_true.mp hs q hq
    simp only [starOK, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at k
    obtain ⟨k1, ⟨k2, k3⟩, k4⟩ := k
    refine ⟨k1, star_pay E F H B k2 k3 ?_ k4⟩
    have l := (lab_of (k3 ▸ k2)).1
    rcases dgr_spec (i := q.2) Q.d1 with ⟨-, x, hx, x1, x2⟩ | ⟨h, -⟩
    · rw [(deg_half E H l (b := x.1) (by omega)).1, E.deg x hx, x2]
    · omega
  rw [e, List.map_append, List.sum_append]
  push_cast at a1 a2 ⊢
  linarith only [a1, a2]

/-- the corners of the vertices -/
theorem vert_le (E : Embeds T τ p ψ) (F : Fine p.faces n) (H : IsHullA τ T c Y R g) (C : Cls T ds) (Q : Ready p r) (eq : r.cls.map (fun e => (e.d, e.q)) = ds) {lo hi : ℤ}
    (bounds : ∀ v u, T.edge v u → (lo : ℝ) / 65536 ≤ IsHull.crn T R g v u ∧ IsHull.crn T R g v u ≤ (hi : ℝ) / 65536) (hn : ∀ i < n, 1 ≤ nc p.faces i) :
    2 * (isum (fun i => low lo hi p r i) n : ℝ) ≤ scale * ∑ i, ∑ j, (((ce r (T.nbr (tr p ψ i j)).card).P : ℝ) / 65536 +
      ((wt r (lab p.faces i j) : ℝ) - (ce r (T.nbr (tr p ψ i j)).card).w) * IsHull.crn T R g (tr p ψ i j) (tr p ψ i (j + 2))) := by
  set G : (Fin p.faces.length × Bool) × Fin 3 → ℝ := fun e => ((ce r (T.nbr (tr p ψ e.1 e.2)).card).P : ℝ) / 65536 +
      ((wt r (lab p.faces e.1 e.2) : ℝ) - (ce r (T.nbr (tr p ψ e.1 e.2)).card).w) * IsHull.crn T R g (tr p ψ e.1 e.2) (tr p ψ e.1 (e.2 + 2)) with hG
  have one (x : ℕ) (hx : Lab p x) (nx : 1 ≤ nc p.faces (x / 2)) : (low lo hi p r (x / 2) : ℝ) ≤ scale * ∑ e ∈ cs p ψ (ψ x), G e := by
    obtain ⟨m1, m2⟩ := ce_mem eq C (ψ x)
    set e := ce r (T.nbr (ψ x)).card with he
    have ed : (e.d, e.q) ∈ ds := by rw [← eq]; exact List.mem_map.mpr ⟨e, m1, rfl⟩
    have h1 := low_le (lo := lo) (hi := hi) m1 (may_of E F H C Q hx nx ed m2.symm)
    have h2 := corr_le H.toIsHull (ψ x) _ (pv_nbr E H (ψ x)) (fun u hu => bounds _ u (mem_nbr.mp hu)) (r.s.getD (x / 2) 0) e m2 (pv_card E F hx).1
    have h1 : (low lo hi p r (x / 2) : ℝ) ≤ corr lo hi (r.s.getD (x / 2) 0) e (nc p.faces (x / 2)) := by exact_mod_cast h1
    refine (h1.trans h2).trans_eq ?_
    congr 1
    rw [sum_image (pv_inj E F _), mul_sum, ← (pv_card E F hx).2, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    have t : tr p ψ a.1 a.2 = ψ x := (mem_filter.mp ha).2
    have l : lab p.faces a.1 a.2 = x := E.inj _ _ (lab_mem _ _) hx t
    rw [hG]; dsimp only
    rw [t, l, ← he]; rfl
  have all : ∑ i, ∑ j, G (i, j) = ∑ i ∈ range n, (∑ e ∈ cs p ψ (ψ (2 * i)), G e + ∑ e ∈ cs p ψ (ψ (2 * i + 1)), G e) := by
    rw [← Fintype.sum_prod_type (f := G), ← sum_fiberwise_of_maps_to (s := univ) (t := range n) (g := fun e : (Fin p.faces.length × Bool) × Fin 3 => lab p.faces e.1 e.2 / 2) fun e _ => mem_range.mpr (F.lab_rng e.1 e.2).2.1]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨l1, l2⟩ := lab_of (hn i (mem_range.mp hi))
    rw [cs, cs, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    have q {x : ℕ} (hx : Lab p x) : tr p ψ e.1 e.2 = ψ x ↔ lab p.faces e.1 e.2 = x := ⟨fun h => E.inj _ _ (lab_mem _ _) hx h, fun h => by unfold tr; rw [h]⟩
    have := F.lab_rng e.1 e.2
    simp only [q l1, q l2]
    split_ifs <;> first | omega | simp
  change _ ≤ scale * ∑ i, ∑ j, G (i, j)
  rw [all, isum_eq, mul_sum]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := hn i (mem_range.mp hi)
  obtain ⟨l1, l2⟩ := lab_of h
  have a := one _ l1 (by rw [show 2 * i / 2 = i by omega]; exact h)
  have b := one _ l2 (by rw [show (2 * i + 1) / 2 = i by omega]; exact h)
  rw [show 2 * i / 2 = i by omega] at a
  rw [show (2 * i + 1) / 2 = i by omega] at b
  linarith only [a, b]

theorem getD_zip {α : Type*} {l : List α} {m : List ℤ} (h : l.length = m.length) (i : Fin l.length) : (l[i], m.getD i 0) ∈ l.zip m := by
  have hi : i.1 < (l.zip m).length := by rw [List.length_zip, ← h, min_self]; exact i.2
  have e : (l.zip m)[i.1] = (l[i], m.getD i 0) := by
    rw [List.getElem_zip, List.getD_eq_getElem _ _ (h ▸ i.2)]; rfl
  exact e ▸ List.getElem_mem hi

/-- **A row that passes the test excludes the pattern.** -/
theorem rowOK_sound {L : List Bk} {nT : ℕ} {sT dT : List ℕ} {pr : Rows.Sparse.Prices} {lo hi : ℤ} (good : CertK.Blk.Good c nT sT dT L) (hL : TileBound c (-1, 0, 0, 0) (-1, 0, 0, 0) (0, 0, 0, 0) (-lo))
    (hU : TileBound c (1, 0, 0, 0) (1, 0, 0, 0) (0, 0, 0, 0) hi) (H : IsHullA τ T c Y R g) (sep : Sep c Y) (h0 : 0 ≤ c) (hc : c < 1) (h2 : 1 ≤ 2 * c ^ 2) (B : Rows.Sparse.Bounds pr T c Y)
    (C : Cls T ds) (ms : miss L r.p0 r.z r.cls = true) (ok : rowOK L pr lo hi ds p r = true) : None T τ p := by
  intro ψ E
  unfold rowOK at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨sh, tot, kn⟩ := ok
  obtain ⟨eq, F, hn, Q, z0, p0, pth, str, cv, lk, bl⟩ := shape_iff sh
  have gr := grow_spec Q.gr
  -- the corners
  have bounds (v u : Fin N) (e : T.edge v u) : (lo : ℝ) / 65536 ≤ IsHull.crn T R g v u ∧ IsHull.crn T R g v u ≤ (hi : ℝ) / 65536 := by
    have t := H.reg.corner (H.reg.rev e)
    have tw := H.toMetric.tile H.reg sep t
    have l := hL _ _ _ _ tw
    have h := hU _ _ _ _ tw
    rw [H.toIsHull.crn_tri t]
    simp [side] at l h
    constructor <;> linarith
  -- the convexities
  have cv' (e : Ed) (he : e ∈ r.tab) : Pos e.p ∧ (e.p = r.p0 ∨ (e.k ∈ codes p.faces ∧ e.k ^^^ 65 ∈ codes p.faces)) := by
    have k := List.all_eq_true.mp cv e he
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, mask_bit] at k
    exact ⟨nonneg_pos k.1, k.2⟩
  have pl (k : ℕ) : Pos (pol r k) ∧ (pol r k = r.p0 ∨ (k ∈ codes p.faces ∧ k ^^^ 65 ∈ codes p.faces)) := by
    unfold pol
    rcases find_spec gr.2 (key k) with ⟨h1, h2⟩ | ⟨h, -⟩
    · obtain ⟨a, b⟩ := cv' _ h1
      refine ⟨a, b.imp id fun b => ?_⟩
      rw [h2] at b
      rcases of_key k with h | h
      · rw [← h] at b; exact b
      · rw [show key k = k ^^^ 65 by rw [h, xor_xor65, key_xor, key_of key_even], xor_xor65] at b; exact b.symm
    · rw [h]; exact ⟨nonneg_pos p0, .inl rfl⟩
  have cd (e : (Fin p.faces.length × Bool) × Fin 3) := F.lab_rng e.1 e.2
  have ln : p.faces.length = r.m.length := by
    unfold known at kn
    exact Nat.beq_eq.mp (Bool.and_eq_true _ _ ▸ kn).1
  have J := tiles H.toIsHull sep hc (tr p ψ) (tr_tri E H.map H.reg) (dart_inj E F) (fun v => (ce r (T.nbr v).card).w) (fun v => (ce r (T.nbr v).card).P) (fun e j => wt r (lab p.faces e j)) r.p0 r.z
    (fun e j => pol r (code (lab p.faces e j) (lab p.faces e (j + 1)))) (fun e j => chg r (code (lab p.faces e j) (lab p.faces e (j + 1)))) (fun e => r.m.getD e.1 0) (nonneg_pos p0) (fun e j => (pl _).1)
    (fun e f h => by
      have h1 : lab p.faces f.1 f.2 = lab p.faces e.1 (e.2 + 1) := E.inj _ _ (lab_mem _ _) (lab_mem _ _) (congrArg Prod.fst h)
      have h2 : lab p.faces f.1 (f.2 + 1) = lab p.faces e.1 e.2 := E.inj _ _ (lab_mem _ _) (lab_mem _ _) (congrArg Prod.snd h)
      have a := cd e
      have b := F.lab_rng e.1 (e.2 + 1)
      rw [h1, h2, ← code_swap a.1 b.1 a.2.2]
      unfold pol; rw [key_xor])
    (fun e h => by
      rcases (pl (code (lab p.faces e.1 e.2) (lab p.faces e.1 (e.2 + 1)))).2 with k | ⟨-, k⟩
      · exact k
      exfalso
      have a := cd e
      have b := F.lab_rng e.1 (e.2 + 1)
      rw [code_swap a.1 b.1 a.2.2] at k
      unfold codes at k
      obtain ⟨q, hq, k⟩ := List.mem_map.mp k
      obtain ⟨i, j, rfl⟩ := mem_crns.mp hq
      have k : code (cr p.faces i j) (cr p.faces i (j + 1)) = code (lab p.faces e.1 (e.2 + 1)) (lab p.faces e.1 e.2) := k
      rcases code_inj (F.rng i j).1 (F.rng i (j + 1)).1 b.1 a.1 k with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact h ((i, false), j) (Prod.ext (congrArg ψ k1) (congrArg ψ k2))
      · refine h ((i, true), sg j) (Prod.ext (congrArg ψ ?_) (congrArg ψ ?_))
        · rw [(lab_true i (sg j)).1, sg_sg, k2, anti_anti]
        · rw [(lab_true i (sg j)).2, sg_sg, k1, anti_anti])
    (fun x u y t => by
      obtain ⟨x1, x2⟩ := ce_mem eq C x
      obtain ⟨u1, u2⟩ := ce_mem eq C u
      obtain ⟨y1, y2⟩ := ce_mem eq C y
      have ind {e : Cl} (h : e ∈ r.cls) : (e.d, e.q) ∈ ds := by rw [← eq]; exact List.mem_map.mpr ⟨e, h, rfl⟩
      exact miss_spec hc good ms _ x1 _ u1 _ y1 (fits_of H h0 h2 C t (ind x1) (ind u1) (ind y1) x2.symm u2.symm y2.symm))
    (fun e => by
      obtain ⟨i, s⟩ := e
      have k := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ kn).2 _ (getD_zip ln i)
      have k : TileBound c (sd r (cr p.faces i 0) (cr p.faces i 1)) (sd r (cr p.faces i 1) (cr p.faces i 2)) (sd r (cr p.faces i 2) (cr p.faces i 0)) (r.m.getD i 0) := tileOK_sound hc good k
      cases s
      · exact k
      · have r0 : cr p.faces i 0 / 2 ≠ cr p.faces i 1 / 2 := (F.rng i 0).2.2
        have r1 : cr p.faces i 1 / 2 ≠ cr p.faces i 2 / 2 := (F.rng i 1).2.2
        have r2 : cr p.faces i 2 / 2 ≠ cr p.faces i 0 / 2 := (F.rng i 2).2.2
        have k := TileBound.rot' (TileBound.rot' (TileBound.swap' k))
        rw [← sd_anti r0, ← sd_anti (r := r) r1, ← sd_anti (r := r) r2] at k
        exact k)
  -- the five parts
  have A := base_le eq C
  have P := vert_le E F H C Q eq bounds hn
  have D := B.budget
  have G1 := gain_le E F H sep h0 hc h2 B Q pth str lk
  have G2 := balance E F H sep hc Q.gr lk bl
  have X : ∑ e, ∑ j, ((chg r (code (lab p.faces e j) (lab p.faces e (j + 1))) : ℝ) + r.z) * Rows.ex c Y (tr p ψ e j) (tr p ψ e (j + 1)) =
      2 * ((codes p.faces).map fun k => ((chg r k : ℝ) + r.z) * xc c Y ψ (key k)).sum := by
    rw [codes, List.map_map, sum_crns, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have v (s : Bool) (j : Fin 3) : ((chg r (code (lab p.faces (i, s) j) (lab p.faces (i, s) (j + 1))) : ℝ) + r.z) * Rows.ex c Y (tr p ψ (i, s) j) (tr p ψ (i, s) (j + 1)) =
        (fun k => ((chg r k : ℝ) + r.z) * xc c Y ψ (key k)) (code (lab p.faces (i, s) j) (lab p.faces (i, s) (j + 1))) := by
      dsimp only
      rw [ex_key E H.anti (lab_mem _ _) (lab_mem _ _) (F.lab_rng _ _).1 (F.lab_rng _ _).1]; rfl
    have tt : ∑ j, (fun k => ((chg r k : ℝ) + r.z) * xc c Y ψ (key k)) (code (lab p.faces (i, true) j) (lab p.faces (i, true) (j + 1))) =
        ∑ j, (fun k => ((chg r k : ℝ) + r.z) * xc c Y ψ (key k)) (code (cr p.faces i j) (cr p.faces i (j + 1))) := by
      rw [← Equiv.sum_comp sgE fun j => (fun k => ((chg r k : ℝ) + r.z) * xc c Y ψ (key k)) (code (cr p.faces i j) (cr p.faces i (j + 1)))]
      refine sum_congr rfl fun j _ => ?_
      rw [F.code_lab i true j, if_pos rfl]; rfl
    rw [Fintype.sum_bool, sum_congr rfl fun j _ => v true j, sum_congr rfl fun j _ => v false j, two_mul, tt]
    rfl
  have M : ∑ e : Fin p.faces.length × Bool, ((r.m.getD e.1 0 : ℤ) : ℝ) / 65536 = 2 * (r.m.sum : ℝ) / 65536 := by
    have e : (r.m.sum : ℝ) = ∑ i : Fin p.faces.length, ((r.m.getD i 0 : ℤ) : ℝ) := by
      have k := Fin.sum_univ_fun_getElem r.m fun x : ℤ => (x : ℝ)
      rw [← Fin.sum_congr' _ ln] at k
      rw [show (r.m.sum : ℝ) = (r.m.map fun x : ℤ => (x : ℝ)).sum from map_list_sum (Int.castRingHom ℝ) r.m, ← k]
      exact sum_congr rfl fun i _ => by rw [List.getD_eq_getElem _ _ (ln ▸ i.2)]; rfl
    rw [Fintype.sum_prod_type, e, mul_sum, sum_div]
    exact sum_congr rfl fun i _ => by rw [Fintype.sum_bool]; ring
  rw [X, M] at J
  have sc : 0 ≤ scale := by norm_num [scale]
  have J := mul_le_mul_of_nonneg_left J sc
  have zr : (0 : ℝ) ≤ r.z := by exact_mod_cast z0
  have D : 1000000 * Star.ds T (Rows.ex c Y) ≤ 4 * (pr.budget : ℝ) := D
  have D := mul_le_mul_of_nonneg_left D zr
  have tot : (0 : ℝ) < (total pr lo hi p r : ℤ) := by exact_mod_cast tot
  unfold total at tot
  generalize r.m.sum = mm at tot J
  push_cast at tot
  generalize Star.ds T (Rows.ex c Y) = d1 at *
  generalize ((codes p.faces).map fun k => ((chg r k : ℝ) + r.z) * xc c Y ψ (key k)).sum = d2 at *
  generalize ((loads p r).map fun e => (e.2 : ℝ) * xc c Y ψ e.1).sum = d3 at *
  rw [mul_add, mul_add, mul_sub] at J
  have s1 : (scl : ℝ) = 10000000000 := by norm_num [scl]
  rw [s1] at tot
  have s2 : scale = 655360000000000 := by norm_num [scale]
  rw [s2] at J A P
  linarith only [J, A, P, D, G1, G2, tot]

end Lines.Forbid
end
#print axioms Lines.Forbid.rowOK_sound
