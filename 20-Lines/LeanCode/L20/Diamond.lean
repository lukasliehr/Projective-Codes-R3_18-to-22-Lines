import Lines.Diamond
import Lines.FourRows
import L20.Fours

/-! # 20 lines: the four degrees at two faces with a common edge add up to at least 19 -/

namespace L20.Diamond
open Tammes Hull27 CertK Lines Lines.Fours
set_option maxRecDepth 100000

private def fresh : List Row := [((14, 0, 0, -1), (14, 0, 0, -1), (16, 0, 0, 0), 1580717),
  ((6, 0, 0, -2), (8, 1, 0, 0), (14, 0, 0, 1), 1123596),
  ((0, 0, 0, 0), (6, 0, 0, 0), (6, 0, 0, 2), 899570)]
private def rows : List Row := Matching20.rows ++ Second20.rows ++ fresh
private theorem fresh_ok : ∀ r ∈ fresh, Holds c0 r :=
  DegSlow.any_sound (Tammes.Grid.Cov.grid T16x16.cov (by norm_num)) (by decide +kernel)
private theorem checked : ∀ r ∈ rows, Holds c0 r := by
  intro r h; simp only [rows,List.mem_append] at h
  rcases h with (h | h) | h
  exacts [Matching20.checked r h,Second20.checked r h,fresh_ok r h]

private def D4550 : Data := bind shape4550 rows
  [(5, 2), (6, 1), (5, 2), (6, 1), (8, 2), (4, 2), (3, 5), (3, 2), (4, 4), (8, 1)] [4, 3, 3, 3] [((4, 0), 1, 0)]
private def C4550 : Certificate c0 shape4550 :=
  ⟨D4550,by decide +kernel,by decide +kernel,D4550.rows_of checked (by decide +kernel),
   D4550.gap_of (by decide +kernel)⟩

private def D5540 : Data := bind shape5540 rows
  [(5, 2), (6, 1), (3, 4), (5, 2), (6, 1), (8, 2), (4, 2), (8, 0), (4, 4), (3, 1)] [4, 3, 3, 3] [((4, 0), 1, 0)]
private def C5540 : Certificate c0 shape5540 :=
  ⟨D5540,by decide +kernel,by decide +kernel,D5540.rows_of checked (by decide +kernel),
   D5540.gap_of (by decide +kernel)⟩

private def D5450 : Data := bind shape5450 rows
  [(14, 0), (15, 1), (16, 4), (14, 2), (15, 5), (15, 2), (16, 5), (16, 2), (15, 4), (16, 1)] [8, 6, 8, 6] [((5, 2), 1, 0), ((4, 0), 1, 0)]
private def C5450 : Certificate c0 shape5450 :=
  ⟨D5450,by decide +kernel,by decide +kernel,D5450.rows_of checked (by decide +kernel),
   D5450.gap_of (by decide +kernel)⟩

private def D45400 : Data := bind shape45400 rows
  [(10, 0), (11, 1), (10, 0), (11, 1), (13, 2), (11, 2), (13, 0), (13, 2), (11, 0), (13, 1)] [4, 4, 4, 4] []
private def C45400 : Certificate c0 shape45400 :=
  ⟨D45400,by decide +kernel,by decide +kernel,D45400.rows_of checked (by decide +kernel),
   D45400.gap_of (by decide +kernel)⟩

def cert : Diamonds c0 := ⟨C4550,C5540,C5450,C45400⟩

theorem sum19 {N : Nat} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {Y : Fin N → V}
    {R g : Fin N → Fin N → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {v a b c : Fin N}
    (t : T.Tri v a b) (u : T.Tri v b c) (hv : 4 ≤ (T.nbr v).card) (ha : 4 ≤ (T.nbr a).card)
    (hb : 4 ≤ (T.nbr b).card) (hc : 4 ≤ (T.nbr c).card) :
    19 ≤ (T.nbr v).card + (T.nbr a).card + (T.nbr b).card + (T.nbr c).card :=
  cert.sum19 L20.Fours.cert c0_lt_one H s t u hv ha hb hc

theorem edge19 {N : Nat} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {Y : Fin N → V}
    {R g : Fin N → Fin N → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {v b : Fin N}
    (e : T.edge v b) (dv : 4 ≤ (T.nbr v).card) (db : 4 ≤ (T.nbr b).card)
    (dl : 4 ≤ (T.nbr (T.turn v b)).card) (dr : 4 ≤ (T.nbr (T.turn b v)).card) :
    19 ≤ (T.nbr v).card + (T.nbr b).card + (T.nbr (T.turn v b)).card + (T.nbr (T.turn b v)).card := by
  have h := sum19 H s (H.reg.corner (H.reg.rev e)).rot (H.reg.corner e) dv dr db dl
  omega

end L20.Diamond
#print axioms L20.Diamond.edge19
