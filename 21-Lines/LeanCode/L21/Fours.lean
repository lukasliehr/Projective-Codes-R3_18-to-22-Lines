import Lines.Fours
import Lines.FourRows
import Tammes.DegSlow
import L21.Base
import L21.T16x16

/-! # 21 lines: a vertex of degree 4, 5, 6 has at most 1, 2, 3 neighbours of degree 4 -/

namespace Matching21
open L21 Tammes Hull27 CertK
set_option maxRecDepth 100000

-- Canonical side permutations. face indices [0, 1, 2], chain indices [3, 4, 4, 3].
def rows : List Row := [((2, 0, 0, 0), (2, 0, 0, 0), (2, 0, 0, 0), 235544),
    ((1, 0, 0, 0), (1, 0, 0, 0), (2, 0, 0, 0), 185636),
    ((0, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), 143592),
    ((0, 0, 0, 0), (3, 0, 0, 0), (3, 0, 0, 1), 449402),
    ((3, 0, 0, -1), (4, 1, 0, 0), (7, 0, 0, 0), 562740)]
theorem checked : ∀ r ∈ rows, Holds c0 r :=
  DegSlow.any_sound (Tammes.Grid.Cov.grid T16x16.cov (by norm_num)) (by decide +kernel)
theorem face_gap : (1223228 : ℝ) / 65536 < 6 * Real.pi := by
  linarith [Real.pi_gt_d6]
theorem chain_gap : (2024284 : ℝ) / 65536 < 10 * Real.pi := by
  linarith [Real.pi_gt_d6]
end Matching21

namespace Second21
open L21 Tammes Hull27 CertK
set_option maxRecDepth 100000

-- Canonical side permutations. five indices [0, 1, 2, 3, 2, 4, 2, 4, 2, 3], six indices [5, 6, 7, 8, 7, 8, 5, 6, 7, 8, 7, 8].
def rows : List Row := [((6, 0, 0, -1), (7, 0, 0, 0), (7, 0, 0, 0), 725536),
    ((3, 0, 0, -1), (3, 0, 0, -1), (6, 0, 0, 1), 430579),
    ((3, 0, 0, -1), (4, 1, 0, 0), (7, 0, 0, 0), 562740),
    ((0, 0, 0, 0), (3, 0, 0, 1), (3, 0, 0, 1), 468028),
    ((0, 0, 0, 0), (3, 0, 0, 0), (3, 0, 0, 1), 449402),
    ((8, 0, 0, 0), (8, 0, 0, 0), (8, 0, 0, 0), 942176),
    ((4, 0, 0, -1), (4, 0, 0, -1), (8, 0, 0, 0), 593266),
    ((4, 0, 0, -1), (4, 1, 0, 0), (8, 0, 0, 0), 659275),
    ((0, 0, 0, 0), (4, 0, 0, 1), (4, 0, 0, 1), 574538)]
theorem checked : ∀ r ∈ rows, Holds c0 r :=
  DegSlow.any_sound (Tammes.Grid.Cov.grid T16x16.cov (by norm_num)) (by decide +kernel)
theorem five_gap : (5241935 : ℝ) / 65536 < 26 * Real.pi := by
  linarith [Real.pi_gt_d6]
theorem six_gap : (8006136 : ℝ) / 65536 < 40 * Real.pi := by
  linarith [Real.pi_gt_d6]
end Second21

namespace L21.Fours
open Tammes Hull27 Lines Lines.Fours

private def faceData : Data :=
  bind faceShape Matching21.rows
    [(0, 0), (1, 1), (1, 2), (2, 0), (2, 2), (1, 0), (2, 1)] [1, 1, 1] []

private def faceCert : Certificate c0 faceShape where
  data := faceData
  balance := by decide +kernel
  fits := by decide +kernel
  rows := faceData.rows_of Matching21.checked (by decide +kernel)
  gap := faceData.gap_of (by decide +kernel)

private def chainData : Data :=
  bind chainShape Matching21.rows
    [(4, 2), (3, 5), (4, 4), (3, 1), (4, 2), (3, 5), (4, 4), (3, 1)] [4, 3, 3] [((2, 0), 1, 0), ((4, 0), 1, 0)]

private def chainCert : Certificate c0 chainShape where
  data := chainData
  balance := by decide +kernel
  fits := by decide +kernel
  rows := chainData.rows_of Matching21.checked (by decide +kernel)
  gap := chainData.gap_of (by decide +kernel)

private def fiveData : Data :=
  bind fiveShape Second21.rows
    [(0, 2), (1, 1), (2, 2), (3, 0), (2, 4), (4, 1), (2, 2), (4, 5), (2, 4), (3, 1)] [4, 3, 3, 3] [((3, 0), 1, 0), ((5, 0), 1, 0)]

private def fiveCert : Certificate c0 fiveShape where
  data := fiveData
  balance := by decide +kernel
  fits := by decide +kernel
  rows := fiveData.rows_of Second21.checked (by decide +kernel)
  gap := fiveData.gap_of (by decide +kernel)

private def sixData : Data :=
  bind sixShape Second21.rows
    [(5, 0), (6, 1), (7, 2), (8, 0), (7, 4), (8, 1), (5, 0), (6, 1), (7, 2), (8, 0), (7, 4), (8, 1)] [4, 4, 4, 4, 4] [((3, 0), 1, 0), ((6, 0), 1, 0)]

private def sixCert : Certificate c0 sixShape where
  data := sixData
  balance := by decide +kernel
  fits := by decide +kernel
  rows := sixData.rows_of Second21.checked (by decide +kernel)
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

end L21.Fours
#print axioms L21.Fours.caps
