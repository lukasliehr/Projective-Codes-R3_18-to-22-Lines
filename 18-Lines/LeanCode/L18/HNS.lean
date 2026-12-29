import L18.HNSK
import L18.Base
import Lines.Cert18None
import Lines.CertPair

/-! # 18 lines, map 337 of the register: facts about labels, checked once -/

noncomputable section
namespace L18.HNS
open Tammes Lines Tammes.Loc.K Lines.LocK Lines.Pair L18.HNSK

/-- the triangulation in the labels of the register -/
def num : ℕ := 9349672260944372966048338236669011910025486093788153769622181008496103993335393394714724291798239410613196599649569304456626881194090200052797546915254023715661769506556078766942081088
def fac : List (Triple 36) := Lines.full hN (triQ 36 18 num)
def edg : List (Fin 36 × Fin 36) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (1, 6), (1, 7), (2, 3), (2, 7), (2, 8), (2, 9), (3, 4), (3, 9), (3, 10), (4, 5), (4, 10), (4, 11), (4, 12), (5, 6), (5, 12), (5, 13), (5, 14), (6, 7), (6, 14), (6, 15), (6, 16), (7, 8), (7, 16), (7, 17), (7, 29), (8, 9), (8, 17), (8, 31), (9, 10), (9, 31), (9, 32), (9, 33), (10, 11), (10, 33), (10, 34), (11, 12), (11, 34), (11, 35), (12, 13), (12, 35), (13, 14), (13, 35), (14, 15), (15, 16), (18, 19), (18, 20), (18, 21), (18, 22), (18, 23), (19, 20), (19, 23), (19, 24), (19, 25), (20, 21), (20, 25), (20, 26), (20, 27), (21, 22), (21, 27), (21, 28), (22, 23), (22, 28), (22, 29), (22, 30), (23, 24), (23, 30), (23, 31), (23, 32), (24, 25), (24, 32), (24, 33), (24, 34), (25, 26), (25, 34), (25, 35), (25, 11), (26, 27), (26, 35), (26, 13), (27, 28), (27, 13), (27, 14), (27, 15), (28, 29), (28, 15), (28, 16), (29, 30), (29, 16), (29, 17), (30, 31), (30, 17), (31, 32), (31, 17), (32, 33), (33, 34)]
theorem cl : ((825026957000000 : ℕ) : ℝ) / 10 ^ 15 ≤ c0 := by unfold c0; norm_num
theorem ch : c0 ≤ ((825026957000000 : ℕ) : ℝ) / 10 ^ 15 := by unfold c0; norm_num
@[reducible] def inst0 : Inst := { base with T := tab0, corners := edgesT 0 es0 }
theorem fg : flagsQ 18 acute (shp es0) flags = true := by decide +kernel
theorem o3 : ok3 18 inst0 acute = true := by decide +kernel
theorem sq : shapeQ 18 base.E (shp es0) = true := by decide +kernel
theorem pl : placesOk 18 es0 base.E = true := by decide +kernel
theorem hE : (edg.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = base.E := by decide +kernel
theorem hM : (fac.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = base.M := by decide +kernel
end L18.HNS
