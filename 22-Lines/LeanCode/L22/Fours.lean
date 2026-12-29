import Lines.Fours
import Lines.FourRows
import Tammes.DegSlow
import L22.Base
import L22.T16x16

/-! # 22 lines: a vertex of degree 4, 5, 6 has at most 1, 2, 3 neighbours of degree 4 -/

namespace Matching22
open L22 Tammes Hull27 CertK
set_option maxRecDepth 100000

-- Canonical side permutations. face indices [0, 1, 2], chain indices [3, 4, 4, 3].
def rows : List Row := [((2, 0, 0, 0), (2, 0, 0, 0), (2, 0, 0, 0), 234924),
    ((1, 0, 0, 0), (1, 0, 0, 0), (2, 0, 0, 0), 185340),
    ((0, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), 143466),
    ((0, 0, 0, 0), (3, 0, 0, 0), (3, 0, 0, 1), 449169),
    ((3, 0, 0, -1), (4, 1, 0, 0), (7, 0, 0, 0), 561559)]
theorem checked : ∀ r ∈ rows, Holds c0 r :=
  DegSlow.any_sound (Tammes.Grid.Cov.grid T16x16.cov (by norm_num)) (by decide +kernel)
theorem face_gap : (1221342 : ℝ) / 65536 < 6 * Real.pi := by
  linarith [Real.pi_gt_d6]
theorem chain_gap : (2021456 : ℝ) / 65536 < 10 * Real.pi := by
  linarith [Real.pi_gt_d6]
end Matching22

namespace Second22
open L22 Tammes Hull27 CertK
set_option maxRecDepth 100000

-- Canonical side permutations. five indices [0, 1, 2, 3, 2, 4, 2, 4, 2, 3], six indices [5, 6, 7, 8, 7, 8, 5, 6, 7, 8, 7, 8].
def rows : List Row := [((6, 0, 0, -1), (7, 0, 0, 0), (7, 0, 0, 0), 723971),
    ((3, 0, 0, -1), (3, 0, 0, -1), (6, 0, 0, 1), 430205),
    ((3, 0, 0, -1), (4, 1, 0, 0), (7, 0, 0, 0), 561559),
    ((0, 0, 0, 0), (3, 0, 0, 1), (3, 0, 0, 1), 467940),
    ((0, 0, 0, 0), (3, 0, 0, 0), (3, 0, 0, 1), 449169),
    ((8, 0, 0, 0), (8, 0, 0, 0), (8, 0, 0, 0), 939696),
    ((4, 0, 0, -1), (4, 0, 0, -1), (8, 0, 0, 0), 592523),
    ((4, 0, 0, -1), (4, 1, 0, 0), (8, 0, 0, 0), 658603),
    ((0, 0, 0, 0), (4, 0, 0, 1), (4, 0, 0, 1), 574034)]
theorem checked : ∀ r ∈ rows, Holds c0 r :=
  DegSlow.any_sound (Tammes.Grid.Cov.grid T16x16.cov (by norm_num)) (by decide +kernel)
theorem five_gap : (5234630 : ℝ) / 65536 < 26 * Real.pi := by
  linarith [Real.pi_gt_d6]
theorem six_gap : (7994986 : ℝ) / 65536 < 40 * Real.pi := by
  linarith [Real.pi_gt_d6]
end Second22

namespace L22.Fours
open Tammes Hull27 Lines Lines.Fours

private def faceData : Data :=
  bind faceShape Matching22.rows
    [(0, 0), (1, 1), (1, 2), (2, 0), (2, 2), (1, 0), (2, 1)] [1, 1, 1] []

private def faceCert : Certificate c0 faceShape where
  data := faceData
  balance := by decide +kernel
  fits := by decide +kernel
  rows := faceData.rows_of Matching22.checked (by decide +kernel)
  gap := faceData.gap_of (by decide +kernel)

private def chainData : Data :=
  bind chainShape Matching22.rows
    [(4, 2), (3, 5), (4, 4), (3, 1), (4, 2), (3, 5), (4, 4), (3, 1)] [4, 3, 3] [((2, 0), 1, 0), ((4, 0), 1, 0)]

private def chainCert : Certificate c0 chainShape where
  data := chainData
  balance := by decide +kernel
  fits := by decide +kernel
  rows := chainData.rows_of Matching22.checked (by decide +kernel)
  gap := chainData.gap_of (by decide +kernel)

private def fiveData : Data :=
  bind fiveShape Second22.rows
    [(0, 2), (1, 1), (2, 2), (3, 0), (2, 4), (4, 1), (2, 2), (4, 5), (2, 4), (3, 1)] [4, 3, 3, 3] [((3, 0), 1, 0), ((5, 0), 1, 0)]

private def fiveCert : Certificate c0 fiveShape where
  data := fiveData
  balance := by decide +kernel
  fits := by decide +kernel
  rows := fiveData.rows_of Second22.checked (by decide +kernel)
  gap := fiveData.gap_of (by decide +kernel)

private def sixData : Data :=
  bind sixShape Second22.rows
    [(5, 0), (6, 1), (7, 2), (8, 0), (7, 4), (8, 1), (5, 0), (6, 1), (7, 2), (8, 0), (7, 4), (8, 1)] [4, 4, 4, 4, 4] [((3, 0), 1, 0), ((6, 0), 1, 0)]

private def sixCert : Certificate c0 sixShape where
  data := sixData
  balance := by decide +kernel
  fits := by decide +kernel
  rows := sixData.rows_of Second22.checked (by decide +kernel)
  gap := sixData.gap_of (by decide +kernel)

def cert : Certificates c0 := ⟨faceCert,chainCert,fiveCert,sixCert⟩

theorem caps {N : Nat} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {Y : Fin N → V}
    {R g : Fin N → Fin N → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) :
    (∀ v u, T.edge v u → ∀ d ∈ [4,5,6], (T.nbr v).card = d → (T.word v u).count 4 ≤ d-3) ∧
    (∀ v, ∀ d ∈ [4,5,6], (T.nbr v).card = d →
      ((T.nbr v).filter (fun x => (T.nbr x).card = 4)).card ≤ d-3) :=
  cert.caps c0_lt_one H s

theorem neighbours {N : Nat} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {Y : Fin N → V}
    {R g : Fin N → Fin N → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (v : Fin N) :
    ((T.nbr v).filter (fun u => (T.nbr u).card = 4)).card ≤ Lines.Fours.cap (T.nbr v).card :=
  cert.neighbours c0_lt_one H s v

end L22.Fours
#print axioms L22.Fours.caps
