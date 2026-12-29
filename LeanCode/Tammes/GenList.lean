import Tammes.GenCheck
import Tammes.GenBytes
import Mathlib.Data.Fin.Basic

/-! # The list of the triangulations that the search leaves

All maps of a case are one number `HH`: the map with the number `k` (from 0 on) has the bytes `3 f k + 3 i + j`, `f = 2 nv - 4`, `i < f`, `j < 3`, and
such a byte is `8 (a + 1)`, where `a` is the vertex `j` of the triangle `i`, a label in `0 .. nv - 1`. -/

namespace Tammes.Gen

/-- the triangle `i` of the map `F` -/
def triOf (nv : ℕ) [NeZero nv] (F i : ℕ) : Fin nv × Fin nv × Fin nv :=
  (Fin.ofNat nv (byt F (3 * i) / 8 - 1), Fin.ofNat nv (byt F (3 * i + 1) / 8 - 1), Fin.ofNat nv (byt F (3 * i + 2) / 8 - 1))
/-- the triangles of one map -/
def mapOf (nv : ℕ) [NeZero nv] (F : ℕ) : List (Fin nv × Fin nv × Fin nv) := (List.range (fc nv)).map (triOf nv F)
/-- the maps `k, …, k + n - 1` of the list -/
def mapsFrom (nv : ℕ) [NeZero nv] (HH k n : ℕ) : List (List (Fin nv × Fin nv × Fin nv)) := (List.range n).map fun i => mapOf nv (hullAt (24 * fc nv) HH (k + i))

theorem mem_mapsFrom {nv : ℕ} [NeZero nv] {HH k n : ℕ} {l : List (Fin nv × Fin nv × Fin nv)} :
    l ∈ mapsFrom nv HH k n ↔ ∃ i < n, l = mapOf nv (hullAt (24 * fc nv) HH (k + i)) := by simp [mapsFrom, eq_comm]

/-- the first map apart from the others -/
theorem maps_cons {nv : ℕ} [NeZero nv] {HH n : ℕ} {l : List (Fin nv × Fin nv × Fin nv)} (h : mapOf nv (hullAt (24 * fc nv) HH 0) = l) :
    mapsFrom nv HH 0 (n + 1) = l :: mapsFrom nv HH 1 n := by
  rw [← h]; unfold mapsFrom
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  show mapOf nv (hullAt _ HH (0 + (i + 1))) = _
  rw [show 0 + (i + 1) = 1 + i by omega]

end Tammes.Gen
