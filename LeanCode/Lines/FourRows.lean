import Lines.FourFan

/-! # Inequalities for the triangles of a patch from a list of checked rows

`perms`: the rows with the three sides in another order. `bind`: the data of a patch from rows of a list. `Data.rows_of`, `Data.gap_of`: the conditions of a certificate from tests with integers. -/

namespace Lines.Fours
open Tammes Hull27 CertK

/-- All side permutations reuse the same certified tile row. -/
def perms (r : Row) : List Row :=
  let (a,b,c,m) := r
  [(a,b,c,m),(b,c,a,m),(c,a,b,m),(c,b,a,m),(b,a,c,m),(a,c,b,m)]

/-- Each face selects one canonical row and one of its six permutations. -/
def bind (P : Shape) (rs : List Row) (ix : List (Nat × Nat)) (w : List ℤ)
    (convex : List (Dart × Nat × Nat)) : Data where
  faces := P.faces.zip (ix.map fun (i,j) => (perms (rs.getD i default)).getD j default)
  stars := P.stars.zip w
  convex := convex

theorem of_perm {c0 : ℝ} {a b : Row} (h : Holds c0 a) (m : b ∈ perms a) : Holds c0 b := by
  rcases a with ⟨a,b',c,M⟩
  simp only [perms,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h,TileBound.rot' h,TileBound.rot' (TileBound.rot' h),TileBound.swap' h,
    TileBound.rot' (TileBound.swap' h),TileBound.rot' (TileBound.rot' (TileBound.swap' h))]

def Data.covered (D : Data) (rs : List Row) : Bool :=
  D.faces.all (fun p => rs.any (fun r => (perms r).contains p.2))

theorem Data.rows_of (D : Data) {c0 : ℝ} {rs : List Row} (ok : ∀ r ∈ rs, Holds c0 r)
    (h : D.covered rs = true) : ∀ p ∈ D.faces, Holds c0 p.2 := by
  simp only [covered,List.all_eq_true,List.any_eq_true,List.contains_iff_mem] at h
  intro p hp
  obtain ⟨r,hr,hm⟩ := h p hp
  exact of_perm (ok r hr) hm

def Data.strict (D : Data) : Bool :=
  let w := (D.stars.map Prod.snd).sum
  decide (0 ≤ w ∧ (D.faces.map (fun p => p.2.2.2.2)).sum * 1000000 <
    w * (2 * 3141592 * 65536))

private theorem sum_scaled {α} (l : List α) (f : α → ℤ) (k : ℝ) :
    (l.map (fun a => (f a : ℝ) * k)).sum = ((l.map f).sum : ℤ) * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,add_mul]

theorem Data.gap_of (D : Data) (h : D.strict = true) :
    (D.faces.map fun p => (p.2.2.2.2 : ℝ) / 65536).sum <
    (D.stars.map fun p => (p.2 : ℝ) * (2 * Real.pi)).sum := by
  have ⟨pos,lt⟩ := of_decide_eq_true h
  simp only [div_eq_mul_inv,sum_scaled]
  have z : (0 : ℝ) ≤ ((D.stars.map Prod.snd).sum : ℤ) := by exact_mod_cast pos
  have q : (((D.faces.map (fun p => p.2.2.2.2)).sum : ℤ) : ℝ) * 1000000 <
      ((D.stars.map Prod.snd).sum : ℤ) * (2*3141592*65536 : ℝ) := by exact_mod_cast lt
  have p := mul_le_mul_of_nonneg_left (le_of_lt Real.pi_gt_d6) z
  linarith only [q,p]

end Lines.Fours
