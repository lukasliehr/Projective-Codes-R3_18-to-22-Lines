import Lines.GeoPair
import Tammes.DegSat
import Tammes.DegThreeA
import Tammes.GeoCliqueP
import Tammes.DegSlow

/-! # Around a vertex of degree 3: neighbours of degree 4, closed paths of three edges, large degrees

`no34_of`: a vertex of degree 3 has no neighbour of degree 4 (`w0`, `w1`: the weights of the two vertices, `p0`, `p1` their corner prices, `b`, `t` the transfer at the edges between `P` and the two
other neighbours). `clique3_of`: then every closed path of three edges is a face or runs around a vertex of degree 3. `le_eleven`: no vertex has more than 11 neighbours. -/

noncomputable section
namespace Lines
open Finset Tammes Tammes.Hull27 Tammes.CertK
open Tammes.Hull27.Atlas (mem_nbr)
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

namespace Loc34
def rim (i j : ℕ) : Bool := i + j == 3 && i * j == 2
def hub (w0 w1 b : ℤ) : Hub where
  w i := if i = 0 then w0 else if i = 1 then w1 else 0
  n _ _ := 0
  q _ _ := 0
  b i j := if rim i j then b else 0
  nc i := i == 1 || i == 2
def price (p0 p1 : ℤ) (i : ℕ) : ℤ := if i = 0 then p0 else if i = 1 then p1 else 0
def transfer (t : ℤ) (i j : ℕ) : ℤ := if rim i j then t else 0
def rows (w0 w1 b p0 p1 t : ℤ) : List Row := (hub w0 w1 b).list (price p0 p1) (transfer t) (fun _ _ => 0) [1, 2, 3, 4] okh4 oko4
theorem rim_comm (i j : ℕ) : rim i j = rim j i := by unfold rim; rw [add_comm, mul_comm]
end Loc34

open Loc34 in
theorem no34_of {w0 w1 b p0 p1 t : ℤ} (h1 : c0 < 1) (hN : 5 ≤ N) (rows : ∀ r ∈ rows w0 w1 b p0 p1 t, Holds c0 r)
    (num : 0 ≤ w0 + w1 ∧ (3 * p0 + 4 * p1) * 10 ^ 6 < (w0 + w1) * 411774746624) (H : IsHull T c0 Y R g) (s : Sep c0 Y) {C P : Fin N}
    (c : (T.nbr C).card = 3) (p : (T.nbr P).card = 4) : ¬ T.edge C P :=
  no_three_four (hub w0 w1 b) ⟨fun _ _ => rfl, fun _ _ => rfl, fun i j => by simp only [hub, rim_comm i j], fun _ _ => le_rfl, fun _ _ => le_rfl⟩ (fun _ => rfl)
    (p := price p0 p1) (B := transfer t) (fun i j => by simp only [transfer, rim_comm i j]) h1 hN rows ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, num⟩ H s c p

/-- the sum of the angles of a tile, and a bound for one angle -/
def geo2 : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -102945), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -34341)]

theorem geoTiles (h : ∀ r ∈ geo2, Holds c0 r) : CliqueTiles c0 (34341 / 65536) 0 (-34341 / 65536) := by
  simp only [geo2, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  convert CliqueTiles.of (W0 := 1) (W1 := 1) (W2 := 1) (b2 := 0) (M0 := 102945) (M1 := 34341) (M2 := -34341) (by decide) (by decide) (by decide) (by decide) h.1 h.2 h.2 using 1 <;> norm_num

theorem ge_five (hN : 5 ≤ N) (H : IsHull T c0 Y R g) (no34 : ∀ {C P : Fin N}, (T.nbr C).card = 3 → (T.nbr P).card = 4 → ¬ T.edge C P) {z v : Fin N} (h3 : (T.nbr z).card = 3)
    (e : T.edge z v) : 5 ≤ (T.nbr v).card := by
  have := H.reg.degree v
  by_contra h
  rcases (show (T.nbr v).card = 3 ∨ (T.nbr v).card = 4 by omega) with a | a
  · exact H.three_three hN h3 a e
  · exact no34 h3 a e

theorem le_eleven (rows : ∀ r ∈ geo2, Holds c0 r) (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin N) : (T.nbr v).card ≤ 11 := by
  have h := sum_le_sum (s := T.nbr v) fun u hu => H.crn_lo s (geoTiles rows) (H.reg.rev (mem_nbr.mp hu))
  simp only [sum_const, nsmul_eq_mul, H.crn_sum] at h
  by_contra hh
  have d : (12 : ℝ) ≤ (T.nbr v).card := by exact_mod_cast (show 12 ≤ (T.nbr v).card by omega)
  linarith [Real.pi_lt_d4]

end Lines
#print axioms Lines.no34_of
#print axioms Lines.le_eleven
