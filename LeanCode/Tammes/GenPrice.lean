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

/-! # From prices of tiles to slacks of stars

`Prices T V M`: three times the sum of `V (degree)` over the vertices is at most the sum of `M (degrees)` over the darts. With integers `t d` and fees that the vertices of a tile
pay, the star of `v` pays `pay T R v`, and all stars together pay at most `6 Σ (d t d - V d)`. Divided by `den` this is the input of the search. -/

noncomputable section
open Finset
namespace Tammes.Gen
variable {nv : ℕ}
open Hull27 Hull27.Atlas

def Prices (T : Atlas nv) (V : ℕ → ℤ) (M : ℕ → ℕ → ℕ → ℤ) : Prop :=
  3 * ∑ v, V (T.nbr v).card ≤ ∑ x, ∑ u ∈ T.nbr x, M (T.nbr x).card (T.nbr u).card (T.nbr (T.turn x u)).card

variable {T : Atlas nv} {V : ℕ → ℤ} {M : ℕ → ℕ → ℕ → ℤ} {R : ℕ → ℕ → ℕ → ℕ}

/-- what the star of `v` pays -/
def pay (T : Atlas nv) (R : ℕ → ℕ → ℕ → ℕ) (v : Fin nv) : ℕ := ∑ u ∈ T.nbr v, R (T.nbr v).card (T.nbr u).card (T.nbr (T.turn v u)).card

open scoped Classical in
theorem sum_darts {A : Type*} [AddCommMonoid A] (T : Atlas nv) (f : Fin nv → Fin nv → A) : ∑ e : Ends T, f e.val.1 e.val.2 = ∑ x, ∑ u ∈ T.nbr x, f x u := by
  rw [Finset.sum_sigma']
  exact Finset.sum_bij' (fun e _ => ⟨e.val.1, e.val.2⟩) (fun e he => ⟨(e.1, e.2), mem_nbr.mp (mem_sigma.mp he).2⟩) (fun e _ => mem_sigma.mpr ⟨mem_univ _, mem_nbr.mpr e.property⟩)
    (fun _ _ => mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

open scoped Classical in
/-- a sum over the darts does not change if the darts of the faces are turned -/
theorem sum_turn {A : Type*} [AddCommMonoid A] (r : T.Regular) (f : Fin nv → Fin nv → A) : ∑ x, ∑ u ∈ T.nbr x, f u (T.turn x u) = ∑ x, ∑ u ∈ T.nbr x, f x u := by
  rw [← sum_darts T f, ← sum_darts T fun x u => f u (T.turn x u)]
  exact Equiv.sum_comp (r.step r.pure) fun e : Ends T => f e.val.1 e.val.2

theorem pay_le (r : T.Regular) (P : Prices T V M) {t : ℕ → ℤ}
    (h : ∀ x u, T.edge x u → ((R (T.nbr x).card (T.nbr u).card (T.nbr (T.turn x u)).card + R (T.nbr u).card (T.nbr (T.turn x u)).card (T.nbr x).card +
      R (T.nbr (T.turn x u)).card (T.nbr x).card (T.nbr u).card : ℕ) : ℤ) ≤
        6 * (t (T.nbr x).card + t (T.nbr u).card + t (T.nbr (T.turn x u)).card - M (T.nbr x).card (T.nbr u).card (T.nbr (T.turn x u)).card)) :
    ((∑ v, pay T R v : ℕ) : ℤ) ≤ 6 * ∑ v, ((T.nbr v).card * t (T.nbr v).card - V (T.nbr v).card) := by
  let d := fun v => (T.nbr v).card
  have tw {A : Type} [AddCommMonoid A] (f : Fin nv → Fin nv → A) := sum_turn r f
  -- three times the payments, as a sum over the darts
  have a1 : ∑ x, ∑ u ∈ T.nbr x, (R (d u) (d (T.turn x u)) (d x) : ℤ) = ∑ x, ∑ u ∈ T.nbr x, (R (d x) (d u) (d (T.turn x u)) : ℤ) := by
    rw [← tw fun x u => (R (d x) (d u) (d (T.turn x u)) : ℤ)]
    refine sum_congr rfl fun x _ => sum_congr rfl fun u hu => ?_
    rw [(r.corner (mem_nbr.mp hu)).b.next]
  have a2 : ∑ x, ∑ u ∈ T.nbr x, (R (d (T.turn x u)) (d x) (d u) : ℤ) = ∑ x, ∑ u ∈ T.nbr x, (R (d x) (d u) (d (T.turn x u)) : ℤ) := by
    rw [← a1, ← tw fun x u => (R (d u) (d (T.turn x u)) (d x) : ℤ)]
    refine sum_congr rfl fun x _ => sum_congr rfl fun u hu => ?_
    rw [(r.corner (mem_nbr.mp hu)).b.next]
  have b1 : ∑ x, ∑ u ∈ T.nbr x, t (d u) = ∑ x, ∑ u ∈ T.nbr x, t (d x) := tw fun x _ => t (d x)
  have b2 : ∑ x, ∑ u ∈ T.nbr x, t (d (T.turn x u)) = ∑ x, ∑ u ∈ T.nbr x, t (d x) := by rw [← b1]; exact tw fun _ u => t (d u)
  have b0 : ∑ x, ∑ u ∈ T.nbr x, t (d x) = ∑ x, (d x : ℤ) * t (d x) := sum_congr rfl fun x _ => by rw [sum_const, nsmul_eq_mul]
  have key : ∑ x, ∑ u ∈ T.nbr x, ((R (d x) (d u) (d (T.turn x u)) : ℤ) + R (d u) (d (T.turn x u)) (d x) + R (d (T.turn x u)) (d x) (d u)) ≤
      ∑ x, ∑ u ∈ T.nbr x, 6 * (t (d x) + t (d u) + t (d (T.turn x u)) - M (d x) (d u) (d (T.turn x u))) :=
    sum_le_sum fun x _ => sum_le_sum fun u hu => by have := h x u (mem_nbr.mp hu); push_cast at this; exact this
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib] at key
  rw [a1, a2, b1, b2, b0] at key
  have P : 3 * ∑ v, V (d v) ≤ ∑ x, ∑ u ∈ T.nbr x, M (d x) (d u) (d (T.turn x u)) := P
  have e : ((∑ v, pay T R v : ℕ) : ℤ) = ∑ x, ∑ u ∈ T.nbr x, (R (d x) (d u) (d (T.turn x u)) : ℤ) := by unfold pay; push_cast; rfl
  rw [e, sum_sub_distrib]
  linarith

/-! ## The words of the stars -/

/-- fees along a word; `a` the letter before, `f` the letter after the end -/
def path (W : ℕ → ℕ → ℕ) (f : ℕ) : ℕ → List ℕ → ℕ
  | a, [] => W a f
  | a, d :: l => W a d + path W f d l

variable {t : Tr} {den h F P : ℕ}

theorem path_map (W : ℕ → ℕ → ℕ) (f : ℕ) (c : ℕ → ℕ) : ∀ m k, path W f (c k) ((List.range m).map fun i => c (k + 1 + i)) = ∑ i ∈ range m, W (c (k + i)) (c (k + i + 1)) + W (c (k + m)) f
  | 0, k => by simp [path]
  | m + 1, k => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, path, sum_range_succ']
    have := path_map W f c m (k + 1)
    rw [show ((fun i => c (k + 1 + i)) ∘ Nat.succ) = fun i => c (k + 1 + 1 + i) from funext fun i => by simp only [Function.comp]; congr 1; omega]
    rw [Nat.add_zero, this, show k + 1 + m = k + (m + 1) by omega, Nat.add_zero, Nat.add_comm (W (c k) _), Nat.add_right_comm]
    congr 2
    exact sum_congr rfl fun i _ => by rw [show k + 1 + i = k + (i + 1) by omega]

/-! ## The input of a class -/

variable {N : List ℕ} {C : Cls} {ts : List ℤ}

/-- the numbers of the vertices of degree `4 .. 7` -/
def Counts (T : Atlas nv) (N : List ℕ) : Prop := ∀ k, 4 ≤ k → k ≤ 7 → (univ.filter fun v => (T.nbr v).card = k).card = N.getD (k - 4) 0

theorem Counts.sum (n : Counts T N) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (f : ℕ → ℤ) :
    ∑ v, f (T.nbr v).card = N.getD 0 0 * f 4 + N.getD 1 0 * f 5 + N.getD 2 0 * f 6 + N.getD 3 0 * f 7 := by
  have h := sum_fiberwise_of_maps_to (s := univ) (t := Icc 4 7) (g := fun v => (T.nbr v).card) (fun v _ => mem_Icc.mpr (reg v)) fun v => f (T.nbr v).card
  rw [← h]
  have k : ∀ d ∈ Icc 4 7, (∑ v ∈ univ.filter fun v => (T.nbr v).card = d, f (T.nbr v).card) = (N.getD (d - 4) 0 : ℤ) * f d := fun d hd => by
    have hd := mem_Icc.mp hd
    rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], sum_const, nsmul_eq_mul, n d hd.1 hd.2]
  rw [sum_congr rfl k, show Icc 4 7 = {4, 5, 6, 7} from rfl, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  show _ + (_ + (_ + _)) = _; ring

end Tammes.Gen
