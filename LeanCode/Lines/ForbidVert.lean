import Lines.ForbidStar
import Lines.ForbidCls

/-! # The vertices of a small map: possible degrees, corners, prices -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas Star Lines.Gen
variable {N n : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {p : Pat} {ψ : ℕ → Fin N} {r : Row} {ds : List (ℕ × ℕ)}

/-! ### The interval of a sum of corners -/
theorem corner_interval (H : IsHull T c Y R g) (v : Fin N) (S : Finset (Fin N)) (sub : S ⊆ T.nbr v) {lo hi : ℝ} (bounds : ∀ u ∈ T.nbr v, lo ≤ IsHull.crn T R g v u ∧ IsHull.crn T R g v u ≤ hi) :
    let k : ℝ := S.card
    let m : ℝ := (T.nbr v).card - k
    let angle := ∑ u ∈ S, IsHull.crn T R g v u
    max (k * lo) (2 * Real.pi - m * hi) ≤ angle ∧ angle ≤ min (k * hi) (2 * Real.pi - m * lo) := by
  dsimp only
  have b (A : Finset (Fin N)) (h : A ⊆ T.nbr v) : A.card * lo ≤ ∑ u ∈ A, IsHull.crn T R g v u ∧ ∑ u ∈ A, IsHull.crn T R g v u ≤ A.card * hi := by
    constructor
    · simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (fun u hu => (bounds u (h hu)).1)
    · simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (fun u hu => (bounds u (h hu)).2)
  have known := b S sub
  have rest := b (T.nbr v \ S) sdiff_subset
  have total := sum_sdiff sub (f := IsHull.crn T R g v)
  rw [H.crn_sum] at total
  rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)] at rest
  exact ⟨max_le known.1 (by linarith only [rest.2, total]), le_min known.2 (by linarith only [rest.1, total])⟩

def scale : ℝ := 65536 * 10000000000
theorem pi_bounds : (piL : ℝ) ≤ scale * (2 * Real.pi) ∧ scale * (2 * Real.pi) ≤ (piH : ℝ) := by
  norm_num [piL, piH, scale]
  constructor <;> linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
theorem ends_le {a l h : ℤ} {x : ℝ} (low : (l : ℝ) ≤ x) (hi : x ≤ h) : (ends a l h : ℝ) ≤ a * x := by
  unfold ends
  push_cast
  by_cases z : (0 : ℝ) ≤ a
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left low z)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hi (le_of_not_ge z))

theorem corr_le (H : IsHull T c Y R g) (v : Fin N) (S : Finset (Fin N)) (sub : S ⊆ T.nbr v) {lo hi : ℤ}
    (bounds : ∀ u ∈ T.nbr v, (lo : ℝ) / 65536 ≤ IsHull.crn T R g v u ∧ IsHull.crn T R g v u ≤ (hi : ℝ) / 65536) (s : ℤ) (e : Cl) (hd : e.d = (T.nbr v).card) {k : ℕ} (hk : S.card = k) :
    (corr lo hi s e k : ℝ) ≤ scale * (k * ((e.P : ℝ) / 65536) + ((s : ℝ) - e.w) * ∑ u ∈ S, IsHull.crn T R g v u) := by
  have iv := corner_interval H v S sub bounds
  dsimp only at iv
  rw [hk, ← hd] at iv
  have sc : 0 ≤ scale := by norm_num [scale]
  have k1 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans iv.1) sc
  have k2 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans iv.1) sc
  have k3 := mul_le_mul_of_nonneg_left (iv.2.trans (min_le_left _ _)) sc
  have k4 := mul_le_mul_of_nonneg_left (iv.2.trans (min_le_right _ _)) sc
  obtain ⟨pl, pu⟩ := pi_bounds
  set t := ∑ u ∈ S, IsHull.crn T R g v u
  have low : ((max (k * lo * scl) (piL - ((e.d : ℤ) - k) * hi * scl) : ℤ) : ℝ) ≤ scale * t := by
    push_cast
    apply max_le <;> norm_num [scale, piL, scl] at k1 k2 pl ⊢ <;> linarith only [k1, k2, pl]
  have high : scale * t ≤ ((min (k * hi * scl) (piH - ((e.d : ℤ) - k) * lo * scl) : ℤ) : ℝ) := by
    push_cast
    apply le_min <;> norm_num [scale, piH, scl] at k3 k4 pu ⊢ <;> linarith only [k3, k4, pu]
  have z := ends_le (a := s - e.w) low high
  unfold corr
  rw [Int.cast_add]
  push_cast at z ⊢
  have : (k : ℝ) * e.P * (scl : ℝ) = scale * (k * ((e.P : ℝ) / 65536)) := by norm_num [scale, scl]; ring
  rw [this]; linarith only [z]

/-! ### Possible degrees -/
theorem dgr_spec {i : ℕ} : ∀ {D : List (ℕ × ℕ)}, (∀ q ∈ D, 1 ≤ q.2) → (dgr D i ≠ 0 ∧ ∃ q ∈ D, q.1 / 2 = i ∧ q.2 = dgr D i) ∨ (dgr D i = 0 ∧ ∀ q ∈ D, q.1 / 2 ≠ i)
  | [], _ => .inr ⟨rfl, by simp⟩
  | q :: D, h => by
    have e : dgr (q :: D) i = if q.1 / 2 = i then q.2 else dgr D i := by
      show (bif Nat.beq (q.1 / 2) i then q.2 else dgr D i) = _
      by_cases k : q.1 / 2 = i
      · rw [if_pos k, Nat.beq_eq.mpr k]; rfl
      · rw [if_neg k, show Nat.beq (q.1 / 2) i = false by rw [Bool.eq_false_iff]; exact fun j => k (Nat.beq_eq.mp j)]; rfl
    rw [e]
    split_ifs with k
    · exact .inl ⟨by have := h q List.mem_cons_self; omega, q, List.mem_cons_self, k, rfl⟩
    · rcases dgr_spec (D := D) fun q hq => h q (List.mem_cons_of_mem _ hq) with ⟨h1, x, h2, h3⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, x, List.mem_cons_of_mem _ h2, h3⟩
      · exact .inr ⟨h1, fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exacts [k, h2 x hx]⟩

theorem deg_half (E : Embeds T τ p ψ) (H : IsHullA τ T c Y R g) {a b : ℕ} (ha : Lab p a) (h : a / 2 = b / 2) : (T.nbr (ψ a)).card = (T.nbr (ψ b)).card ∧ Lab p b := by
  have e := anti_eq a
  by_cases q : b = a
  · rw [q]; exact ⟨rfl, ha⟩
  · have : b = anti a := by omega
    rw [this, E.anti _ ha, H.degree]; exact ⟨rfl, lab_anti ha⟩

theorem code_half {x y : ℕ} (hx : x < 64) (hy : y < 64) (h : x / 2 ≠ y / 2) : code x y / 64 / 2 < code x y % 64 / 2 := by
  have a := anti_lt hx
  have b := anti_div x
  have b' := anti_div y
  rw [code_eq]; split_ifs
  · rw [show (64 * x + y) / 64 = x by omega, show (64 * x + y) % 64 = y by omega]; assumption
  · rw [show (64 * anti y + anti x) / 64 = anti y by omega, show (64 * anti y + anti x) % 64 = anti x by omega]; omega

/-- the edges at a vertex are at most as many as its neighbours -/
theorem nb_le (E : Embeds T τ p ψ) (F : Fine p.faces n) (H : IsHullA τ T c Y R g) (gr : grow 0 r.tab = true) (seen : ∀ e ∈ r.tab, e.k ∈ codes p.faces ∨ e.k ^^^ 65 ∈ codes p.faces) (i : ℕ) :
    nb r i ≤ (T.nbr (ψ (2 * i))).card := by
  obtain ⟨ev, nd⟩ := grow_spec gr
  set P : ℕ → Bool := fun k => Nat.beq (Nat.div k 128) i || Nat.beq (Nat.div (Nat.mod k 64) 2) i with hP
  have e1 : nb r i = (((r.tab.map Ed.k).filter P).toFinset).card := by
    rw [List.toFinset_card_of_nodup (nd.filter _), ← List.countP_eq_length_filter, List.countP_map]; rfl
  rw [e1]
  set U : ℕ → ℕ := fun k => if k / 64 / 2 = i then k % 64 else if k % 64 % 2 = 0 then k / 64 else anti (k / 64) with hU
  have facts (k : ℕ) (hk : k ∈ ((r.tab.map Ed.k).filter P).toFinset) : k / 64 % 2 = 0 ∧ k / 64 / 2 < k % 64 / 2 ∧ (k / 64 / 2 = i ∨ k % 64 / 2 = i) ∧ Lab p (k / 64) ∧ Lab p (k % 64) ∧ T.edge (ψ (k / 64)) (ψ (k % 64)) := by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hk)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
    have h3 := seen e he
    have h4 := (ev e he).2
    have h5 : e.k / 64 % 2 = 0 := by rw [even_iff, decide_eq_true_eq] at h4; exact h4
    have h6 : e.k / 64 / 2 < e.k % 64 / 2 ∧ e.k < 4096 := by
      have get {k : ℕ} (hk : k ∈ codes p.faces) : ∃ x y, k = code x y ∧ x < 64 ∧ y < 64 ∧ x / 2 ≠ y / 2 := by
        unfold codes at hk
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
        obtain ⟨i, j, rfl⟩ := mem_crns.mp hq
        exact ⟨_, _, rfl, (F.rng i j).1, (F.rng i (j + 1)).1, (F.rng i j).2.2⟩
      rcases h3 with h | h
      · obtain ⟨x, y, h, lx, ly, ne⟩ := get h
        rw [h]; exact ⟨code_half lx ly ne, code_lt lx ly⟩
      · obtain ⟨x, y, h, lx, ly, ne⟩ := get h
        rw [show e.k = code y x by rw [← code_swap lx ly ne, ← h, xor_xor65]]; exact ⟨code_half ly lx ne.symm, code_lt ly lx⟩
    have h7 : key (code (e.k / 64) (e.k % 64)) = e.k := by
      rw [code_eq, if_pos h6.1, show 64 * (e.k / 64) + e.k % 64 = e.k by omega, key_of h4]
    obtain ⟨a, b, d⟩ := edge_of E F H (by omega) (Nat.mod_lt _ (by norm_num)) h7 h3
    refine ⟨h5, h6.1, ?_, a, b, d⟩
    have h2 : (Nat.beq (e.k / 128) i || Nat.beq (e.k % 64 / 2) i) = true := h2
    rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at h2
    omega
  have lu (k : ℕ) (hk : k ∈ ((r.tab.map Ed.k).filter P).toFinset) : Lab p (U k) ∧ T.edge (ψ (2 * i)) (ψ (U k)) := by
    obtain ⟨h1, h2, h3, la, lb, e⟩ := facts k hk
    rw [hU]; dsimp only
    split_ifs with q1 q2
    · rw [show 2 * i = k / 64 by omega]; exact ⟨lb, e⟩
    · rw [show 2 * i = k % 64 by omega]; exact ⟨la, H.reg.rev e⟩
    · have := anti_eq (k % 64)
      rw [show 2 * i = anti (k % 64) by omega, E.anti _ la, E.anti _ lb]; exact ⟨lab_anti la, H.map.edge (H.reg.rev e)⟩
  refine card_le_card_of_injOn (fun k => ψ (U k)) (fun k hk => mem_coe.mpr (mem_nbr.mpr (lu k hk).2)) fun k hk k' hk' h => ?_
  have h := E.inj _ _ (lu k hk).1 (lu k' hk').1 h
  obtain ⟨a1, a2, a3, -⟩ := facts k hk
  obtain ⟨b1, b2, b3, -⟩ := facts k' hk'
  have q := anti_eq (k / 64)
  have q' := anti_eq (k' / 64)
  rw [hU] at h; dsimp only at h
  split_ifs at h <;> omega

/-- another vertex with an unknown degree `d` needs room -/
theorem ndg_lt (E : Embeds T τ p ψ) (H : IsHullA τ T c Y R g) (C : Cls T ds) (lb : ∀ q ∈ p.degs, 1 ≤ nc p.faces (q.1 / 2)) (nd : (p.degs.map fun q => q.1 / 2).Nodup) {i : ℕ} (hi : 1 ≤ nc p.faces i)
    (no : ∀ q ∈ p.degs, q.1 / 2 ≠ i) {d q : ℕ} (dq : (d, q) ∈ ds) (hd : (T.nbr (ψ (2 * i))).card = d) : ndg p.degs d < q := by
  set hs : Finset ℕ := ((p.degs.filter fun q => Nat.beq q.2 d).map fun q => q.1 / 2).toFinset with hhs
  have c1 : hs.card = ndg p.degs d := by
    rw [hhs, List.toFinset_card_of_nodup (nd.sublist (List.Sublist.map _ List.filter_sublist)), List.length_map, ← List.countP_eq_length_filter]; rfl
  have ni : i ∉ hs := fun h => by
    obtain ⟨q, hq, h⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact no q (List.mem_filter.mp hq).1 h
  have fact (h : ℕ) (hh : h ∈ insert i hs) (b : ℕ) (hb : b < 2) : Lab p (2 * h + b) ∧ (T.nbr (ψ (2 * h + b))).card = d := by
    have l : Lab p (2 * h) ∧ (T.nbr (ψ (2 * h))).card = d := by
      rcases mem_insert.mp hh with rfl | hh
      · exact ⟨(lab_of hi).1, hd⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
        obtain ⟨hq, qd⟩ := List.mem_filter.mp hq
        have l := (lab_of (lb q hq)).1
        refine ⟨l, ?_⟩
        rw [(deg_half E H l (b := q.1) (by omega)).1, E.deg q hq]; exact Nat.beq_eq.mp qd
    have k := deg_half E H l.1 (b := 2 * h + b) (by omega)
    exact ⟨k.2, k.1 ▸ l.2⟩
  have k : ((insert i hs) ×ˢ range 2).card ≤ (univ.filter fun v => (T.nbr v).card = d).card :=
    card_le_card_of_injOn (fun x => ψ (2 * x.1 + x.2)) (fun x hx => by
      obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hx)
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (fact _ h1 _ (mem_range.mp h2)).2⟩)) fun x hx y hy h => by
      obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hx)
      obtain ⟨k1, k2⟩ := mem_product.mp (mem_coe.mp hy)
      have h2 := mem_range.mp h2
      have k2 := mem_range.mp k2
      have := E.inj _ _ (fact _ h1 _ h2).1 (fact _ k1 _ k2).1 h
      exact Prod.ext (by omega) (by omega)
  rw [card_product, card_insert_of_notMem ni, card_range, c1, C.num _ dq] at k
  dsimp only at k; omega

/-- what the shape test says about the known degrees and the edges -/
structure Ready (p : Pat) (r : Row) : Prop where
  d1 : ∀ q ∈ p.degs, 1 ≤ q.2
  lb : ∀ q ∈ p.degs, 1 ≤ nc p.faces (q.1 / 2)
  nd : (p.degs.map fun q => q.1 / 2).Nodup
  gr : grow 0 r.tab = true
  seen : ∀ e ∈ r.tab, e.k ∈ codes p.faces ∨ e.k ^^^ 65 ∈ codes p.faces

theorem may_of (E : Embeds T τ p ψ) (F : Fine p.faces n) (H : IsHullA τ T c Y R g) (C : Cls T ds) (Q : Ready p r) {x : ℕ} (hx : Lab p x) (hn : 1 ≤ nc p.faces (x / 2)) {e : Cl} (he : (e.d, e.q) ∈ ds)
    (hd : (T.nbr (ψ x)).card = e.d) : may p r (x / 2) e = true := by
  have hd2 : (T.nbr (ψ (2 * (x / 2)))).card = e.d := by rw [← (deg_half E H hx (b := 2 * (x / 2)) (by omega)).1, hd]
  unfold may
  rcases dgr_spec (i := x / 2) Q.d1 with ⟨h1, q, hq, h2, h3⟩ | ⟨h1, h2⟩
  · rw [show Nat.beq (dgr p.degs (x / 2)) 0 = false by rw [Bool.eq_false_iff]; exact fun j => h1 (Nat.beq_eq.mp j), cond_false, Nat.beq_eq, ← h3, ← E.deg q hq, ← hd]
    exact (deg_half E H (deg_half E H hx h2.symm).2 h2).1
  · rw [h1, show Nat.beq 0 0 = true from rfl, cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    exact ⟨hd2 ▸ nb_le E F H Q.gr Q.seen (x / 2), ndg_lt E H C Q.lb Q.nd hn h2 he hd2⟩

theorem low_le {lo hi : ℤ} {i : ℕ} {e : Cl} (he : e ∈ r.cls) (h : may p r i e = true) : low lo hi p r i ≤ corr lo hi (r.s.getD i 0) e (nc p.faces i) := by
  unfold low
  generalize r.cls = l at he
  induction l with
  | nil => simp at he
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp he with rfl | he
    · rw [h, cond_true]; exact min_le_left _ _
    · cases may p r i a
      · exact ih he
      · exact (min_le_right _ _).trans (ih he)

end Lines.Forbid
end
