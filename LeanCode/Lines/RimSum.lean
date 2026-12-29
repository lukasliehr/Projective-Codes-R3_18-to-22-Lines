import Lines.ForbidSum
import Tammes.DegRows

/-! # The rim layer: the price inequality with a payment on each dart

`priced`: every dart `x → u` of the hull carries the weight `cw x u` of the corner at `u` of the tile on its left, the convexity `A x u` and the charge `B x u` of its side, and a payment `pay x u`. If every tile is
bounded by the payments of its three darts, then the weighted corners and the charges are at most the sum of all payments. No tile needs a number, so tiles that share several sides with a part of the hull need no case. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Lines.Forbid.Rim
open Tammes Hull27 Hull27.Atlas Star
variable {N : ℕ} {T : Atlas N} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- the tile `x u y` is bounded by the payments of its darts -/
def Paid (c : ℝ) (cw B : Fin N → Fin N → ℤ) (A : Fin N → Fin N → Poly) (pay : Fin N → Fin N → ℝ) (x u y : Fin N) : Prop :=
  ∃ M : ℤ, TileBound c (mk (cw y x + cw x u) (A x u) (B x u)) (mk (cw x u + cw u y) (A u y) (B u y)) (mk (cw u y + cw y x) (A y x) (B y x)) M ∧ (M : ℝ) / 65536 ≤ pay x u + pay u y + pay y x

theorem Paid.rot {cw B : Fin N → Fin N → ℤ} {A : Fin N → Fin N → Poly} {pay : Fin N → Fin N → ℝ} {x u y : Fin N} (h : Paid c cw B A pay u y x) : Paid c cw B A pay x u y := by
  obtain ⟨M, a, b⟩ := h
  exact ⟨M, TileBound.rot' (TileBound.rot' a), by linarith⟩

theorem ex_nonneg (H : IsHull T c Y R g) (sep : Sep c Y) (hc : c < 1) {x u : Fin N} (e : T.edge x u) : 0 ≤ Rows.ex c Y x u :=
  div_nonneg (sub_nonneg.mpr (sep.2 x u (H.reg.ne e))) (by linarith)

theorem priced (H : IsHull T c Y R g) (sep : Sep c Y) (hc : c < 1) (cw B : Fin N → Fin N → ℤ) (A : Fin N → Fin N → Poly) (pay : Fin N → Fin N → ℝ)
    (pos : ∀ x u, Pos (A x u)) (sym : ∀ x u, A u x = A x u) (tile : ∀ x u y, T.Tri x u y → Paid c cw B A pay x u y) :
    ∑ u, ∑ x ∈ T.nbr u, (cw x u : ℝ) * IsHull.crn T R g u x + ds T (fun x u => B x u * Rows.ex c Y x u) ≤ ds T pay := by
  set ω : Fin N → Fin N → ℝ := fun x u => om (R x u) (g x u) with hω
  set M : Fin N → Fin N → ℝ := fun x u => mom (A x u) (Rows.ex c Y x u) with hM
  set S : Fin N → Fin N → ℝ := fun x u => (cw (T.turn x u) x : ℝ) * ω x u + cw x u * ω x u + M x u * ω x u + B x u * Rows.ex c Y x u with hS
  have tl (x u : Fin N) (e : T.edge x u) : S x u + S u (T.turn x u) + S (T.turn x u) x ≤ pay x u + pay u (T.turn x u) + pay (T.turn x u) x := by
    have t := H.reg.corner e
    obtain ⟨m, k, hm⟩ := tile _ _ _ t
    have k := k _ _ _ _ (H.toMetric.tile H.reg sep t)
    change sf c _ _ _ + sf c _ _ _ + sf c _ _ _ ≤ _ at k
    rw [sf_mk, sf_mk, sf_mk] at k
    have r1 := H.R_tri t
    have r2 := (H.R_tri t.rot).trans r1
    have x0 := ex_xs H t.xu
    have x1 := ex_xs H t.uy
    have x2 := ex_xs H t.yx
    rw [r1] at x1
    rw [r2] at x2
    simp only [hS, hM, hω, t.b.next, t.c.next, r1, r2]
    simp only [phi, x0, x1, x2] at k
    push_cast at k
    norm_num at k hm ⊢
    linarith
  have s := ds_le tl
  rw [ds_three H.reg S, ds_three H.reg pay] at s
  have e1 : ds T (fun x u => (cw (T.turn x u) x : ℝ) * ω x u) = ds T fun x u => (cw x u : ℝ) * ω u (T.turn x u) := by
    rw [← ds_turn2 H.reg fun y x => (cw y x : ℝ) * ω x (T.turn y x)]
    exact ds_congr fun x u e => by rw [(H.reg.corner e).c.next]
  have e2 : 0 ≤ ds T fun x u => M x u * ω x u := by
    have a : ds T (fun x u => M u x * ω u x) = ds T fun x u => M x u * ω x u := ds_rev H.reg fun x u => M x u * ω x u
    have b : 0 ≤ ds T fun x u => M x u * ω x u + M u x * ω u x := sum_nonneg fun x _ => sum_nonneg fun u hu => by
      have e := mem_nbr.mp hu
      have q : M u x = M x u := by simp only [hM]; rw [sym, show Rows.ex c Y u x = Rows.ex c Y x u by unfold Rows.ex; rw [real_inner_comm]]
      show 0 ≤ M x u * ω x u + M u x * ω u x
      rw [q, ← mul_add]
      exact mul_nonneg (mom_nonneg (pos _ _) (ex_nonneg H sep hc e)) (H.conv x u e)
    rw [ds_add, a] at b; linarith
  have e3 : ∑ u, ∑ x ∈ T.nbr u, (cw x u : ℝ) * IsHull.crn T R g u x = ds T fun x u => (cw x u : ℝ) * ω x u + (cw x u : ℝ) * ω u (T.turn x u) := by
    rw [← ds_rev H.reg]
    exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by unfold IsHull.crn; ring
  have e4 : ds T S = ds T (fun x u => (cw (T.turn x u) x : ℝ) * ω x u) + ds T (fun x u => (cw x u : ℝ) * ω x u) + ds T (fun x u => M x u * ω x u) + ds T fun x u => B x u * Rows.ex c Y x u := by
    rw [← ds_add, ← ds_add, ← ds_add]
  rw [e3, ds_add]
  linarith

end Lines.Forbid.Rim
end
#print axioms Lines.Forbid.Rim.priced
