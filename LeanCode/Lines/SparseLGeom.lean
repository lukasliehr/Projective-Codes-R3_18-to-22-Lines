import Lines.SparseLK
import Lines.Star
import Lines.GenSt
import Lines.GeoPath

noncomputable section
namespace Rows.Sparse
open Finset Tammes Tammes.Hull27 Lines Lines.Gen
open scoped RealInnerProductSpace
variable {N n : ℕ} {τ : Equiv.Perm (Fin N)} {T : Atlas N} {c : ℝ} {Y : Fin N → V}
  {R g : Fin N → Fin N → ℝ} {G H D K Z s : ℕ} {cost : Fin N → ℕ} {φ : ℕ → Fin N}

structure Bounds (pr : Prices) (T : Atlas N) (c : ℝ) (Y : Fin N → V) : Prop where
  budget : 1000000 * (∑ x, ∑ u ∈ T.nbr x, ex c Y x u) ≤ 4 * (pr.budget : ℝ)
  cap : 1000000 * (1+2*c) ≤ pr.cap
  star : ∀ v, let d := (T.nbr v).card
    0 < pr.star d → (pr.star d : ℝ) ≤ 1000000 * (∑ u ∈ T.nbr v,
      if d ≤ 5 then ex c Y (T.turn u v) u else ex c Y v u)
  path : ∀ k, 0 < pr.path k →
    (pr.path k : ℝ) ≤ 1000000 * ((k * c - k * Real.cos (Real.pi / k)) / (1 - c))

def val (c : ℝ) (Y : Fin N → V) (φ : ℕ → Fin N) (e : Dart) : ℝ :=
  1000000 * ex c Y (φ e.1) (φ e.2)

theorem seen_eq {e : Dart} : seen H e = true ↔ kn H e.1 e.2 := by
  simp [seen, kn, show turn H = tf H from rfl]

private theorem walk {a : ℕ} {l : List ℕ} (r : Gen.Real T τ D cost n K H Z G s φ)
    (reg : T.Regular) (h : ∀ e ∈ consecutive a l, kn H e.1 e.2) : Lines.Path T.edge (φ a) (l.map φ) := by
  induction l generalizing a with
  | nil => trivial
  | cons b l ih =>
    exact ⟨r.kn_edge reg (h (a,b) (by simp [consecutive])), ih (a := b) fun e he => h e (by simp [consecutive, he])⟩

private theorem walk_sum (a : ℕ) (l : List ℕ) :
    ((consecutive a l).map (val c Y φ)).sum = 1000000 * pathSum (ex c Y) (φ a) (l.map φ) := by
  induction l generalizing a with
  | nil => simp [consecutive,pathSum]
  | cons b l ih => simp [consecutive, pathSum, val, ih b, mul_add]

private theorem last_map (f : ℕ → Fin N) (a : ℕ) (l : List ℕ) :
    (l.map f).getLastD (f a) = f (l.getLastD a) := List.getLastD_map

theorem demand_bound {d : Demand} {pr : Prices}
    (hull : IsHullA τ T c Y R g) (sep : Sep c Y) (h0 : 0 ≤ c) (h1 : c < 1) (h2 : 1 ≤ 2*c^2)
    (B : Bounds pr T c Y) (r : Gen.Real T τ D cost n K H Z G s φ)
    (sh : d.shape H G = true) (ed : ∀ e ∈ d.edges H, kn H e.1 e.2) (pos : 0 < d.pay pr) :
    (d.pay pr : ℝ) ≤ ((d.edges H).map (val c Y φ)).sum := by
  classical
  cases d with
  | path a l =>
    simp only [Demand.shape, decide_eq_true_eq] at sh
    have ep := walk r hull.reg ed
    have la : Lb G a := by
      cases l with
      | nil => simp at sh
      | cons b l => exact (r.kn_lab (ed (a,b) (by simp [Demand.edges,consecutive]))).1
    have endp : (l.map φ).getLastD (φ a) = τ (φ a) := by rw [last_map, sh.2, (r.part.anti _ la).2]
    have p := hull.path_prod sep.1 h0 h2 ep endp (by simpa using sh.1)
    have q := hull.path_x h1 p
    have w := B.path l.length pos
    simp only [List.length_map] at q
    change (pr.path l.length : ℝ) ≤ ((consecutive a l).map (val c Y φ)).sum
    rw [walk_sum]
    exact w.trans (mul_le_mul_of_nonneg_left q (by norm_num))
  | star a l =>
    simp only [Demand.shape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at sh
    rcases sh with ⟨⟨a64,l3,deg,nd⟩, links⟩
    have le (b) (hb : b ∈ l) : kn H a b := seen_eq.mp (links b hb).1
    have ds : (T.nbr (φ a)).card = l.length := (r.dg a a64 (by omega)).2.trans deg
    have inj : Set.InjOn φ (↑l.toFinset : Set ℕ) := by
      intro b hb e he eq
      exact r.part.inj _ _ (r.kn_lab (le _ (List.mem_toFinset.mp hb))).2 (r.kn_lab (le _ (List.mem_toFinset.mp he))).2 eq
    have img : l.toFinset.image φ = T.nbr (φ a) := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
        exact Atlas.mem_nbr.mpr (r.kn_edge hull.reg (le b (List.mem_toFinset.mp hb)))
      · rw [card_image_of_injOn inj, List.toFinset_card_of_nodup nd, ds]
    have bo := B.star (φ a)
    dsimp only at bo
    rw [ds] at bo
    specialize bo pos
    rw [← img, sum_image fun i hi j hj e => inj hi hj e, Finset.mul_sum, List.sum_toFinset _ nd] at bo
    by_cases small : l.length ≤ 5
    · simp only [small, if_true, Demand.edges, List.map_map] at bo ⊢
      refine bo.trans_eq ?_
      apply congrArg List.sum
      apply List.map_congr_left
      intro b hb
      have nz : tf H b a ≠ 0 := by
        have := (links b hb).2
        simpa [Nat.not_lt.mpr small, show turn H = tf H from rfl] using this
      simp [Function.comp_def, val, show turn H = tf H from rfl, (r.part.edge b a nz).2]
    · simpa [small, Demand.edges, Demand.pay, List.map_map, Function.comp_def, val] using bo

end Rows.Sparse
