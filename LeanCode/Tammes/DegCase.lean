import Tammes.DegTag
import Tammes.MainRow
import Tammes.GeoClique

/-! # The degree theorems of a case from numbers only

`satRows`, `TagData.rows`, `TagData.rows1` are lists of tile bounds computed from the weights; one evaluation of the packed check (`Tammes/MainRow.lean`) proves them all. -/

namespace Tammes
open Hull27 CertK
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- a row as a proposition -/
def Holds (c0 : ℝ) (r : Row) : Prop := TileBound c0 r.1 r.2.1 r.2.2.1 r.2.2.2

/-! ### No `n0` points -/
structure SatData where
  (wl wh n pl ph lam mu : ℤ)
def SatData.rows (S : SatData) : List Row :=
  [((2 * S.wl, S.n, 0, 0), (2 * S.wl, S.n, 0, 0), (2 * S.wl, S.n, 0, 0), 3 * S.pl), ((2 * S.wl, S.n, 0, 0), (S.wl + S.wh, S.n, 0, 0), (S.wl + S.wh, S.n, 0, 0), 2 * S.pl + S.ph),
   ((2 * S.wh, S.n, 0, 0), (S.wl + S.wh, S.n, 0, 0), (S.wl + S.wh, S.n, 0, 0), S.pl + 2 * S.ph), ((2 * S.wh, S.n, 0, 0), (2 * S.wh, S.n, 0, 0), (2 * S.wh, S.n, 0, 0), 3 * S.ph)]
/-- the inequalities between integers; vertices of degree at least 6 have the weight `wh` -/
def SatData.Num (S : SatData) (n0 : ℕ) : Prop :=
  S.wl ≤ 0 ∧ S.wh ≤ 0 ∧ 0 ≤ S.n ∧ 3 ≤ 6 ∧ S.ph ≤ -S.lam ∧ 0 ≤ S.mu ∧ 12 * S.lam < n0 * S.mu ∧
    (∀ k : ℕ, k < 6 → 3 ≤ k → S.mu * 10 ^ 6 ≤ S.wl * piHi + (-(k * S.pl) + S.lam * (6 - k)) * 10 ^ 6) ∧
    S.mu * 10 ^ 6 ≤ S.wh * piHi + (-((6 : ℕ) * S.ph) + S.lam * (6 - (6 : ℕ))) * 10 ^ 6
instance (S : SatData) (n0 : ℕ) : Decidable (S.Num n0) := by unfold SatData.Num; infer_instance

theorem SatData.none (S : SatData) (h0 : 0 ≤ c0) (h1 : c0 < 1) {n0 : ℕ} (h : ∀ r ∈ S.rows, Holds c0 r) (num : S.Num n0) : ∀ X : Fin n0 → V, ¬ Sep c0 X := by
  simp only [SatData.rows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  obtain ⟨a, b, c, d⟩ := h
  exact none_of_rows (n0 := n0) (K := 6) (wl := S.wl) (wh := S.wh) (n := S.n) (pl := S.pl) (ph := S.ph) (lam := S.lam) (mu := S.mu) h0 h1 a b c d num

/-! ### Marked vertices -/
namespace TagData
/-- weights and prices of the labels 0 to 3; `n`, `q` as upper triangular tables -/
def of (w p : List ℤ) (n q : List (List ℕ)) (b B : ℤ) : TagData where
  w i := w.getD i 0
  p i := p.getD i 0
  n i j := (((n.getD (min i j) []).getD (max i j) 0 : ℕ) : ℤ)
  q i j := (((q.getD (min i j) []).getD (max i j) 0 : ℕ) : ℤ)
  b := b
  B := B
theorem of_sym (w p : List ℤ) (n q : List (List ℕ)) (b B : ℤ) : (of w p n q b B).Sym where
  n i j := by simp only [of, min_comm i j, max_comm i j]
  q i j := by simp only [of, min_comm i j, max_comm i j]
  n0 _ _ := Int.natCast_nonneg _
  q0 _ _ := Int.natCast_nonneg _

variable (D : TagData)
def hubRow : Row := ((D.w 0 + D.w 1, D.n 0 1, D.q 0 1, 0), (D.w 1 + D.w 1, D.n 1 1, D.q 1 1, D.b), (D.w 1 + D.w 0, D.n 1 0, D.q 1 0, 0), D.p 0 + 2 * D.p 1 - D.B)
def ordRow (i j k : ℕ) : Row := (D.sd i j, D.sd j k, D.sd k i, D.p i + D.p j + D.p k + (D.bal i j + D.bal j k + D.bal k i))
/-- ten rows for a marked vertex of degree 3 -/
def rows : List Row := [D.hubRow, D.ordRow 1 1 2, D.ordRow 1 1 3, D.ordRow 1 2 2, D.ordRow 1 2 3, D.ordRow 1 3 3, D.ordRow 2 2 2, D.ordRow 2 2 3, D.ordRow 2 3 3, D.ordRow 3 3 3]
/-- one more for larger degrees -/
def rows1 : List Row := D.ordRow 1 1 1 :: D.rows

variable {D}
theorem hub_of (h : ∀ r ∈ D.rows, Holds c0 r) : D.Hub c0 := by
  have := h D.hubRow (by simp only [rows, List.mem_cons, true_or])
  exact this
theorem ords_of (h : ∀ r ∈ D.rows, Holds c0 r) : D.Ords c0 := by
  intro i j k h1 h2 h3 h4 h5
  have m : D.ordRow i j k ∈ D.rows := by
    have : i ≤ 3 := by omega
    have : j ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases k <;> first | (exfalso; omega) | simp only [rows, List.mem_cons, true_or, or_true]
  have := h _ m
  exact this
instance (N : ℕ) (lam mU m : ℤ) (k : ℕ) : Decidable (D.Num N lam mU m k) := by unfold Num; infer_instance
end TagData

theorem four_le_of_data (D : TagData) (S : D.Sym) (h1 : c0 < 1) (h : ∀ r ∈ D.rows, Holds c0 r) {lam mU m : ℤ} (hN : 5 ≤ N) (num : D.Num N lam mU m 3)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin N) : 4 ≤ (T.nbr v).card :=
  four_le_of_tags D S h1 (TagData.hub_of h) (TagData.ords_of h) hN num H s v

theorem lt_of_data (D : TagData) (S : D.Sym) (h1 : c0 < 1) (h : ∀ r ∈ D.rows1, Holds c0 r) {lam mU m : ℤ} {k0 : ℕ}
    (num : (D.b = 0 ∧ D.B = 0) ∧ ∀ k < N, k0 ≤ k → D.Num N lam mU m k) (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin N) : (T.nbr v).card < k0 := by
  have h' : ∀ r ∈ D.rows, Holds c0 r := fun r hr => h r (List.mem_cons_of_mem _ hr)
  have o : D.Ord c0 1 1 1 := by
    have := h (D.ordRow 1 1 1) (by simp only [TagData.rows1, List.mem_cons, true_or])
    exact this
  exact lt_of_tags D S h1 (TagData.hub_of h') (TagData.ords_of h') o num H s v

end Tammes
