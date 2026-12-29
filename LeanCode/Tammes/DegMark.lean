import Tammes.Deg

/-! # One marked vertex

All vertices have the weight `w0`, except one vertex `v` with the weight `w1`. `mark_hub`: the convexity is used at the edges of `v` only, two kinds of tiles
(it excludes large degrees). `mark_rim`: convexity and transfer at the edges opposite `v`, three kinds of tiles (it excludes the degree 3). -/

namespace Tammes
open Finset Hull27
open scoped RealInnerProductSpace
noncomputable section
set_option linter.unusedSimpArgs false

variable {N : ℕ} {T : Atlas N} {c0 c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

theorem IsHull.darts (H : IsHull T c0 Y R g) : ∑ v, ((T.nbr v).card : ℝ) = 6 * N - 12 := by
  have : (∑ v, ((T.nbr v).card : ℝ)) + 12 = 6 * N := by exact_mod_cast H.degsum
  linarith

theorem Hull27.Atlas.Regular.turn_ne (r : T.Regular) {x u : Fin N} (e : T.edge x u) : T.turn x u ≠ x ∧ T.turn x u ≠ u :=
  ⟨r.ne (r.corner e).yx, (r.ne (r.corner e).uy).symm⟩

/-- the tile of the marked vertex: corner `v` between the sides `g2` and `g0` -/
def hubT (w0 w1 : ℝ) (ns no b : ℝ → ℝ) (R g0 g1 g2 : ℝ) : ℝ :=
  phi (w1 + w0) (ns (prd R g0)) 0 R g0 + phi (w0 + w0) (no (prd R g1)) (b (prd R g1)) R g1 + phi (w0 + w1) (ns (prd R g2)) 0 R g2
/-- the tile on the other side of the edge opposite the marked vertex -/
def rimT (w0 : ℝ) (no b : ℝ → ℝ) (R g0 g1 g2 : ℝ) : ℝ :=
  phi (w0 + w0) (no (prd R g0)) (-b (prd R g0)) R g0 + phi (w0 + w0) 0 0 R g1 + phi (w0 + w0) 0 0 R g2
/-- all other tiles -/
def ordT (w0 : ℝ) (R g0 g1 g2 : ℝ) : ℝ := phi (w0 + w0) 0 0 R g0 + phi (w0 + w0) 0 0 R g1 + phi (w0 + w0) 0 0 R g2

theorem sum_mark (v : Fin N) (w0 w1 : ℝ) : ∑ x, (if x = v then w1 else w0) = w1 + (N - 1) * w0 := by
  have : ∀ x : Fin N, (if x = v then w1 else w0) = w0 + if x = v then w1 - w0 else 0 := fun x => by split <;> ring
  simp only [this, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true]; ring

theorem mark_hub (H : IsHull T c0 Y R g) (s : Sep c Y) (v : Fin N) {w0 w1 mc mo : ℝ} {ns : ℝ → ℝ} (n0 : ∀ t, t ≤ c → 0 ≤ ns t)
    (hc : ∀ R g0 g1 g2 : ℝ, Tile c0 c R g0 g1 g2 → hubT w0 w1 ns (fun _ => 0) (fun _ => 0) R g0 g1 g2 ≤ mc)
    (ho : ∀ R g0 g1 g2 : ℝ, Tile c0 c R g0 g1 g2 → ordT w0 R g0 g1 g2 ≤ mo) :
    2 * Real.pi * (w1 + (N - 1) * w0) ≤ (T.nbr v).card * mc + (2 * N - 4 - (T.nbr v).card) * mo := by
  classical
  have r := H.sphere.toRegular
  have M := H.toMetric
  have a := M.prices r (fun x => if x = v then w1 else w0) (fun x u => if x = v ∨ u = v then ns (prd (R x u) (g x u)) else 0) (fun _ _ => 0)
    (fun x _ => mo / 3 + if x = v then mc - mo else 0)
    (fun x u e => by
      split
      · exact n0 _ (by rw [← M.prd_eq e]; exact s.2 _ _ (r.ne e))
      · exact le_rfl)
    (fun x u e => by simp only [M.prd_rev r e, or_comm]) (fun _ _ _ => by simp) (fun x u y t => by
      have tl := M.tile r s t
      have e1 := M.R_tri t
      have e2 := (M.R_tri t.rot).trans e1
      have xu := r.ne t.xu
      have uy := r.ne t.uy
      have yx := r.ne t.yx
      rw [e1, e2]
      by_cases hx : x = v
      · subst hx
        have := hc _ _ _ _ tl
        simp only [hubT] at this
        simp only [xu.symm, yx, if_true, if_false, true_or, or_true, or_self]
        linarith
      by_cases hu : u = v
      · subst hu
        have := hc _ _ _ _ tl.rot
        simp only [hubT] at this
        simp only [xu, uy.symm, if_true, if_false, true_or, or_true, or_self]
        linarith
      by_cases hy : y = v
      · subst hy
        have := hc _ _ _ _ tl.rot.rot
        simp only [hubT] at this
        simp only [uy, yx.symm, if_true, if_false, true_or, or_true, or_self]
        linarith
      · have := ho _ _ _ _ tl
        simp only [ordT] at this
        simp only [hx, hu, hy, if_false, or_self]
        linarith)
  simp only [sum_sub_distrib, sum_mark, sum_const, nsmul_eq_mul, mul_add, sum_add_distrib, ← sum_mul, H.darts, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, if_true] at a
  linarith

/-- No vertex of degree at least `k0`. -/
theorem no_large_degree (H : IsHull T c0 Y R g) (s : Sep c Y) {k0 : ℕ} {w0 w1 mc mo : ℝ} {ns : ℝ → ℝ} (n0 : ∀ t, t ≤ c → 0 ≤ ns t)
    (hc : ∀ R g0 g1 g2 : ℝ, Tile c0 c R g0 g1 g2 → hubT w0 w1 ns (fun _ => 0) (fun _ => 0) R g0 g1 g2 ≤ mc)
    (ho : ∀ R g0 g1 g2 : ℝ, Tile c0 c R g0 g1 g2 → ordT w0 R g0 g1 g2 ≤ mo) (le : mc ≤ mo)
    (no : k0 * mc + (2 * N - 4 - k0) * mo < 2 * Real.pi * (w1 + (N - 1) * w0)) (v : Fin N) : (T.nbr v).card < k0 := by
  by_contra h
  have h' : (k0 : ℝ) ≤ (T.nbr v).card := by exact_mod_cast not_lt.mp h
  have := mark_hub H s v n0 hc ho
  nlinarith

/-- the darts on the rim of the star of `v`, seen from outside -/
def Hull27.Atlas.rim (T : Atlas N) (v x u : Fin N) : Prop := T.turn u x = v

theorem mark_rim (H : IsHull T c0 Y R g) (s : Sep c Y) (v : Fin N) {w0 w1 mc mr mo : ℝ} {ns no b : ℝ → ℝ} (n0 : ∀ t, t ≤ c → 0 ≤ ns t)
    (n1 : ∀ t, t ≤ c → 0 ≤ no t)
    (hc : ∀ R g0 g1 g2 : ℝ, Tile c0 c R g0 g1 g2 → hubT w0 w1 ns no b R g0 g1 g2 ≤ mc)
    (hr : ∀ R g0 g1 g2 : ℝ, Tile c0 c R g0 g1 g2 → rimT w0 no b R g0 g1 g2 ≤ mr)
    (ho : ∀ R g0 g1 g2 : ℝ, Tile c0 c R g0 g1 g2 → ordT w0 R g0 g1 g2 ≤ mo)
    (one : ∀ x u y, T.Tri x u y → ¬ (T.rim v x u ∧ T.rim v u y)) :
    2 * Real.pi * (w1 + (N - 1) * w0) ≤ (T.nbr v).card * mc + (T.nbr v).card * mr + (2 * N - 4 - 2 * (T.nbr v).card) * mo := by
  classical
  have r := H.sphere.toRegular
  have M := H.toMetric
  have a := M.prices r (fun x => if x = v then w1 else w0)
    (fun x u => if x = v ∨ u = v then ns (prd (R x u) (g x u)) else if T.turn x u = v ∨ T.turn u x = v then no (prd (R x u) (g x u)) else 0)
    (fun x u => if T.turn x u = v then b (prd (R x u) (g x u)) else if T.turn u x = v then -b (prd (R x u) (g x u)) else 0)
    (fun x u => mo / 3 + (if x = v then mc - mo else 0) + if T.turn u x = v then mr - mo else 0)
    (fun x u e => by
      have h := s.2 _ _ (r.ne e)
      rw [M.prd_eq e] at h
      split
      · exact n0 _ h
      split
      · exact n1 _ h
      · exact le_rfl)
    (fun x u e => by simp only [M.prd_rev r e, or_comm])
    (fun x u e => by
      have := r.sides e
      simp only [M.prd_rev r e]
      by_cases h1 : T.turn x u = v
      · have h2 : T.turn u x ≠ v := fun h => this (h1.trans h.symm)
        simp only [h1, h2, if_true, if_false]
      · by_cases h2 : T.turn u x = v <;> simp only [h1, h2, if_true, if_false, neg_neg, neg_zero])
    (fun x u y t => by
      have tl := M.tile r s t
      have e1 := M.R_tri t
      have e2 := (M.R_tri t.rot).trans e1
      have xu := r.ne t.xu
      have uy := r.ne t.uy
      have yx := r.ne t.yx
      have sxu := r.sides t.xu; rw [t.a.next] at sxu
      have suy := r.sides t.uy; rw [t.b.next] at suy
      have syx := r.sides t.yx; rw [t.c.next] at syx
      have o1 := one _ _ _ t
      have o2 := one _ _ _ t.rot
      have o3 := one _ _ _ t.rot.rot
      simp only [Hull27.Atlas.rim] at o1 o2 o3
      rw [e1, e2, t.a.next, t.b.next, t.c.next]
      -- if the marked vertex is a corner, the two sides at it have it on neither side
      have nr {p q : Fin N} (e : T.edge p q) : T.turn q p ≠ p ∧ T.turn q p ≠ q := ⟨(r.turn_ne (r.rev e)).2, (r.turn_ne (r.rev e)).1⟩
      by_cases hx : x = v
      · subst hx
        have := hc _ _ _ _ tl
        simp only [hubT] at this
        simp only [xu.symm, yx, yx.symm, uy, uy.symm, (nr t.xu).1, (nr t.yx).2, suy.symm, if_true, if_false, true_or, or_true, or_self, false_or, or_false]
        linarith
      by_cases hu : u = v
      · subst hu
        have := hc _ _ _ _ tl.rot
        simp only [hubT] at this
        simp only [xu, xu.symm, yx, yx.symm, uy.symm, uy, (nr t.uy).1, (nr t.xu).2, syx.symm, if_true, if_false, true_or, or_true, or_self, false_or, or_false]
        linarith
      by_cases hy : y = v
      · subst hy
        have := hc _ _ _ _ tl.rot.rot
        simp only [hubT] at this
        simp only [uy, uy.symm, xu, xu.symm, yx, yx.symm, (nr t.yx).1, (nr t.uy).2, sxu.symm, if_true, if_false, true_or, or_true, or_self, false_or, or_false]
        linarith
      simp only [hx, hu, hy, if_false, or_self, false_or]
      by_cases h1 : T.turn u x = v
      · have h2 : T.turn y u ≠ v := fun h => o1 ⟨h1, h⟩
        have h3 : T.turn x y ≠ v := fun h => o3 ⟨h, h1⟩
        have := hr _ _ _ _ tl
        simp only [rimT] at this
        simp only [h1, h2, h3, if_true, if_false]
        linarith
      by_cases h2 : T.turn y u = v
      · have h3 : T.turn x y ≠ v := fun h => o2 ⟨h2, h⟩
        have := hr _ _ _ _ tl.rot
        simp only [rimT] at this
        simp only [h1, h2, h3, if_true, if_false]
        linarith
      by_cases h3 : T.turn x y = v
      · have := hr _ _ _ _ tl.rot.rot
        simp only [rimT] at this
        simp only [h1, h2, h3, if_true, if_false]
        linarith
      · have := ho _ _ _ _ tl
        simp only [ordT] at this
        simp only [h1, h2, h3, if_false]
        linarith)
  have cnt : ∑ x, ∑ u ∈ T.nbr x, (if T.turn u x = v then mr - mo else 0) = (T.nbr v).card * (mr - mo) := by
    -- the reverse dart, then the rotation
    have swap (F : Fin N → Fin N → ℝ) : ∑ x, ∑ u ∈ T.nbr x, F u x = ∑ x, ∑ u ∈ T.nbr x, F x u := by
      simp only [Atlas.nbr, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
      by_cases e : T.edge x u
      · rw [if_pos e, if_pos (r.rev e)]
      · rw [if_neg e, if_neg fun h => e (r.rev h)]
    rw [swap fun u x => if T.turn u x = v then mr - mo else 0]
    have b := r.sum_dart_turn fun x u => if T.turn x u = v then mr - mo else 0
    have e : ∑ x, ∑ u ∈ T.nbr x, (if T.turn u (T.turn x u) = v then mr - mo else 0) = ∑ x, ∑ u ∈ T.nbr x, (if x = v then mr - mo else 0) :=
      sum_congr rfl fun x _ => sum_congr rfl fun u hu => by rw [(r.corner (Hull27.Atlas.mem_nbr.mp hu)).b.next]
    rw [← b, e]
    simp only [sum_const, nsmul_eq_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  simp only [sum_sub_distrib, ← mul_sum, sum_mark, sum_add_distrib, cnt] at a
  simp only [sum_const, nsmul_eq_mul, ← sum_mul, H.darts, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true] at a
  linarith

/-! ## Degree 3 -/

/-- If a tile that does not contain the vertex `v` of degree 3 has two sides on the rim of its star, then there are only four vertices. -/
theorem IsHull.one_rim (H : IsHull T c0 Y R g) (hN : 5 ≤ N) {v : Fin N} (h3 : (T.nbr v).card = 3) {x u y : Fin N} (t : T.Tri x u y) :
    ¬ (T.rim v x u ∧ T.rim v u y) := by
  classical
  rintro ⟨h1, h2⟩
  simp only [Hull27.Atlas.rim] at h1 h2
  have r := H.sphere.toRegular
  have a : T.Tri u x v := by have := r.corner (r.rev t.xu); rwa [h1] at this
  have b : T.Tri y u v := by have := r.corner (r.rev t.uy); rwa [h2] at this
  have xu := r.ne t.xu
  have uy := r.ne t.uy
  have yx := r.ne t.yx
  have uv : u ≠ v := (r.ne a.yx).symm
  have xv : x ≠ v := r.ne a.uy
  have yv : y ≠ v := (r.ne b.yx).symm
  have nv : T.nbr v = {u, x, y} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact Hull27.Atlas.mem_nbr.mpr a.yx
      · exact Hull27.Atlas.mem_nbr.mpr (r.rev a.uy)
      · exact Hull27.Atlas.mem_nbr.mpr b.yx
    · rw [h3, card_eq_three.mpr ⟨u, x, y, xu.symm, uy, yx.symm, rfl⟩]
  have d : T.Tri v x y := by
    have c := r.corner (r.rev a.uy)
    have e : T.turn v x ∈ T.nbr v := Hull27.Atlas.mem_nbr.mpr (r.rev c.yx)
    rw [nv] at e
    simp only [mem_insert, mem_singleton] at e
    rcases e with e | e | e
    · exact absurd (r.inj (r.rev a.uy) t.yx (e.trans t.c.next.symm)) yv.symm
    · exact absurd e (r.turn_ne (r.rev a.uy)).2
    · rwa [e] at c
  let S : Finset (Fin N) := {u, v, x, y}
  have cl : ∀ i ∈ S, ∀ j, T.edge i j → j ∈ S := by
    have cyc (w : Fin N) (Q : Finset (Fin N)) (i : Fin N) (hi : i ∈ Q) (e : T.edge i w) (hc : ∀ k ∈ Q, T.turn k w ∈ Q) : ∀ j, T.edge w j → j ∈ Q :=
      fun j f => r.cycle w (· ∈ Q) (fun k _ hk => hc k hk) i e hi j (r.rev f)
    intro i hi j e
    simp only [S, mem_insert, mem_singleton] at hi ⊢
    rcases hi with rfl | rfl | rfl | rfl
    · have := cyc i {x, y, v} x (by simp) t.xu (by
        intro k hk; simp only [mem_insert, mem_singleton] at hk ⊢
        rcases hk with rfl | rfl | rfl
        · exact Or.inr (Or.inl t.a.next)
        · exact Or.inr (Or.inr b.a.next)
        · exact Or.inl a.c.next) j e
      simp only [mem_insert, mem_singleton] at this; tauto
    · have : j ∈ T.nbr i := Hull27.Atlas.mem_nbr.mpr e
      rw [nv] at this; simp only [mem_insert, mem_singleton] at this; tauto
    · have := cyc i {u, y, v} u (by simp) a.xu (by
        intro k hk; simp only [mem_insert, mem_singleton] at hk ⊢
        rcases hk with rfl | rfl | rfl
        · exact Or.inr (Or.inr a.a.next)
        · exact Or.inl t.c.next
        · exact Or.inr (Or.inl d.a.next)) j e
      simp only [mem_insert, mem_singleton] at this; tauto
    · have := cyc i {u, x, v} u (by simp) t.uy (by
        intro k hk; simp only [mem_insert, mem_singleton] at hk ⊢
        rcases hk with rfl | rfl | rfl
        · exact Or.inr (Or.inl t.b.next)
        · exact Or.inr (Or.inr d.b.next)
        · exact Or.inl b.c.next) j e
      simp only [mem_insert, mem_singleton] at this; tauto
  have all : ∀ j, j ∈ S := fun j => H.linked (· ∈ S) (fun i j _ _ e hi => cl i hi j (relation_edge.mp e)) u (by rw [relation_support r]; exact mem_univ _)
    (by simp [S]) j (by rw [relation_support r]; exact mem_univ _)
  have : (univ : Finset (Fin N)).card ≤ 4 := (card_le_card fun j _ => all j).trans card_le_four
  simp only [card_univ, Fintype.card_fin] at this
  omega

/-- No vertex of degree 3. -/
theorem no_degree_three (H : IsHull T c0 Y R g) (s : Sep c Y) (hN : 5 ≤ N) {w0 w1 mc mr mo : ℝ} {ns no b : ℝ → ℝ} (n0 : ∀ t, t ≤ c → 0 ≤ ns t)
    (n1 : ∀ t, t ≤ c → 0 ≤ no t)
    (hc : ∀ R g0 g1 g2 : ℝ, Tile c0 c R g0 g1 g2 → hubT w0 w1 ns no b R g0 g1 g2 ≤ mc)
    (hr : ∀ R g0 g1 g2 : ℝ, Tile c0 c R g0 g1 g2 → rimT w0 no b R g0 g1 g2 ≤ mr)
    (ho : ∀ R g0 g1 g2 : ℝ, Tile c0 c R g0 g1 g2 → ordT w0 R g0 g1 g2 ≤ mo)
    (lt : 3 * mc + 3 * mr + (2 * N - 10) * mo < 2 * Real.pi * (w1 + (N - 1) * w0)) (v : Fin N) : 4 ≤ (T.nbr v).card := by
  have h := H.sphere.degree v
  by_contra h'
  have e : (T.nbr v).card = 3 := by omega
  have := mark_rim H s v n0 n1 hc hr ho fun x u y t => H.one_rim hN e t
  rw [e] at this
  push_cast at this
  linarith

end
end Tammes
