import Tammes.GeoAtlas
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # Stars of the triangulation as cyclic lists, and face terms as vertex terms -/

namespace Tammes.Hull27.Atlas
open Finset
open scoped Classical
noncomputable section
variable {nv : ℕ}

/-- The neighbours of `v` from `u` on, in the order of `turn`. -/
def ringAt (T : Atlas nv) (v u : Fin nv) (i : ℕ) : Fin nv := (fun x => T.turn x v)^[i] u
/-- The degrees of the neighbours of `v`, read from `u` on. -/
def word (T : Atlas nv) (v u : Fin nv) : List ℕ := (List.range (T.nbr v).card).map fun i => (T.nbr (T.ringAt v u i)).card

variable {T : Atlas nv} {v u : Fin nv}

@[simp] theorem ringAt_zero : T.ringAt v u 0 = u := rfl
theorem ringAt_succ (i : ℕ) : T.ringAt v u (i + 1) = T.turn (T.ringAt v u i) v := Function.iterate_succ_apply' _ _ _

theorem ringAt_edge (r : T.Regular) (e : T.edge v u) (i : ℕ) : T.edge v (T.ringAt v u i) := by
  induction i with
  | zero => exact e
  | succ i ih => rw [ringAt_succ]; exact r.post (r.rev ih)

theorem ringAt_all (r : T.Regular) (e : T.edge v u) {x : Fin nv} (h : T.edge v x) : ∃ i, T.ringAt v u i = x :=
  r.cycle v (fun x => ∃ i, T.ringAt v u i = x) (by rintro x - ⟨i, rfl⟩; exact ⟨i + 1, ringAt_succ i⟩) u (r.rev e) ⟨0, rfl⟩ x (r.rev h)

/-- The cycle around `v` has as many places as `v` has neighbours. -/
theorem ring_period (r : T.Regular) (e : T.edge v u) :
    Function.minimalPeriod (fun x => T.turn x v) u = (T.nbr v).card := by
  set f := fun x => T.turn x v with hf
  have maps : ∀ x ∈ T.nbr v, f x ∈ T.nbr v := fun x hx => mem_nbr.mpr (r.post (r.rev (mem_nbr.mp hx)))
  have inj : ∀ x ∈ T.nbr v, ∀ y ∈ T.nbr v, f x = f y → x = y := fun x hx y hy h =>
    r.inj (r.rev (mem_nbr.mp hx)) (r.rev (mem_nbr.mp hy)) h
  -- `u` returns
  have per : u ∈ Function.periodicPts f := by
    obtain ⟨i, j, ij, h⟩ : ∃ i j, i < j ∧ f^[i] u = f^[j] u := by
      by_contra! bad
      have : Function.Injective fun i : ℕ => f^[i] u := by
        intro i j h
        rcases lt_trichotomy i j with l | l | l
        · exact absurd h (bad i j l)
        · exact l
        · exact absurd h.symm (bad j i l)
      exact not_injective_infinite_finite _ this
    have back : ∀ i j, i < j → f^[i] u = f^[j] u → ∃ n, 0 < n ∧ f^[n] u = u := by
      intro i
      induction i with
      | zero => intro j h e; exact ⟨j, h, e.symm⟩
      | succ i ih =>
        intro j h e'
        obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at e'
        exact ih j (by omega) (inj _ (mem_nbr.mpr (ringAt_edge r e i)) _ (mem_nbr.mpr (ringAt_edge r e j)) e')
    obtain ⟨n, n0, hn⟩ := back i j ij h
    exact Function.mk_mem_periodicPts n0 hn
  have pos := Function.minimalPeriod_pos_of_mem_periodicPts per
  have im : (range (Function.minimalPeriod f u)).image (fun i => f^[i] u) = T.nbr v := by
    ext x; simp only [mem_image, mem_range]
    constructor
    · rintro ⟨i, -, rfl⟩; exact mem_nbr.mpr (ringAt_edge r e i)
    · intro hx
      obtain ⟨i, hi⟩ := ringAt_all r e (mem_nbr.mp hx)
      exact ⟨i % Function.minimalPeriod f u, Nat.mod_lt _ pos, by rw [Function.iterate_mod_minimalPeriod_eq]; exact hi⟩
  rw [← im, card_image_of_injOn, card_range]
  intro i hi j hj h
  exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) h

theorem ringAt_add_card (r : T.Regular) (e : T.edge v u) (i : ℕ) : T.ringAt v u (i + (T.nbr v).card) = T.ringAt v u i := by
  rw [← ring_period r e]; exact Function.iterate_add_minimalPeriod_eq

theorem ringAt_injOn (r : T.Regular) (e : T.edge v u) : Set.InjOn (T.ringAt v u) (range (T.nbr v).card) := by
  rw [← ring_period r e]
  intro i hi j hj h
  exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) h

theorem ringAt_image (r : T.Regular) (e : T.edge v u) : (range (T.nbr v).card).image (T.ringAt v u) = T.nbr v := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hx; exact mem_nbr.mpr (ringAt_edge r e i)
  · rw [card_image_of_injOn (ringAt_injOn r e), card_range]

/-- A sum over the neighbours is a sum along the cycle. -/
theorem sum_ring (r : T.Regular) (e : T.edge v u) (F : Fin nv → ℝ) :
    ∑ x ∈ T.nbr v, F x = ∑ i ∈ range (T.nbr v).card, F (T.ringAt v u i) := by
  conv_lhs => rw [← ringAt_image r e]
  exact sum_image (ringAt_injOn r e)

end
end Tammes.Hull27.Atlas
