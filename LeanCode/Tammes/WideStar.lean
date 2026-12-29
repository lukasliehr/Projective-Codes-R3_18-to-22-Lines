import Tammes.WideFlip

/-! # The first state: the star of a root vertex

The root has the label 1 and its neighbours the labels `2 .. h + 1`. `star_st`: if the number `w` passes the check
`encB`, it is the state of the star of every vertex with the word `ds`. -/

namespace Tammes.Wide
variable {nv : ℕ}
open Hull27 Hull27.Atlas Finset

def nx (h x : ℕ) : ℕ := if x = h + 1 then 2 else x + 1
def pv (h x : ℕ) : ℕ := if x = 2 then h + 1 else x - 1

theorem count_sum (k : ℕ) (l : List ℕ) : ∑ i ∈ range l.length, (if l.getD i 0 = k then 1 else 0) = l.count k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, sum_range_succ', List.count_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, beq_iff_eq]

variable {T : Atlas nv} {s : Fin nv → ℕ} {C : Cls} {u v : Fin nv} {N : ℕ → ℕ} {ds : List ℕ} {w : ℕ}

/-- `v` is the only vertex of degree more than 7, and its degree is at most 8. -/
def Lone (T : Atlas nv) (v : Fin nv) : Prop := ∀ z, 7 < (T.nbr z).card → z = v ∧ (T.nbr z).card = 8
theorem Lone.eight (h : Lone T v) : (T.nbr v).card ≤ 8 := by
  by_contra k; have := (h v (by omega)).2; omega
theorem Lone.ring (h : Lone T v) (r : T.Regular) (e : T.edge v u) (i : ℕ) : (T.nbr (T.ringAt v u i)).card ≤ 7 := by
  by_contra k; exact r.ne (ringAt_edge r e i) (h _ (by omega)).1.symm
end Tammes.Wide
