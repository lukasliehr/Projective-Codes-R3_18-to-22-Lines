import L21.Map

/-! # 21 lines: flipped hull 6

The hull of the best configuration (`L21/Map.lean`) has 4 flat edges (6, 19), (3, 8), (35, 0), (25, 7) here that are replaced by the other diagonal of their quadrilateral. The coordinates and the labels are the same. -/

namespace L21.VF6
open Tammes Lines

/-- one of each antipodal pair of faces, counterclockwise -/
def half : List (Triple 42) :=
  [(0, 5, 27), (0, 23, 37), (0, 27, 23), (0, 34, 5), (0, 37, 34), (1, 11, 17), (1, 12, 11), (1, 17, 34), (1, 34, 37), (1, 37, 12), (2, 10, 14), (2, 14, 6), (2, 16, 29),
  (2, 29, 10), (3, 7, 30), (3, 25, 26), (3, 26, 7), (3, 30, 31), (3, 31, 36), (3, 36, 25), (4, 5, 34), (4, 17, 15), (4, 34, 17), (5, 28, 27), (6, 14, 41), (6, 41, 7),
  (7, 19, 30), (7, 41, 19), (8, 12, 37), (8, 30, 12), (8, 31, 30), (9, 33, 40), (10, 15, 39), (10, 39, 14), (11, 12, 19), (11, 19, 41), (11, 39, 17), (11, 41, 39),
  (14, 39, 41), (15, 17, 39)]

/-- all 80 faces -/
def faces : List (Triple 42) := half ++ half.map fun f => (tau h42 f.2.1, tau h42 f.1, tau h42 f.2.2)

/-- one of each antipodal pair of edges, in the order of the certificate; 40 of them are contacts -/
def edgesHalf : List (Fin 42 × Fin 42) :=
  [(0, 5), (0, 23), (0, 27), (0, 34), (0, 37), (1, 11), (1, 12), (1, 17), (1, 34), (1, 37), (2, 6), (2, 10), (2, 14), (2, 16), (2, 29), (3, 7), (3, 25), (3, 26), (3, 30),
  (3, 31), (3, 36), (4, 5), (4, 15), (4, 17), (4, 34), (5, 27), (5, 28), (5, 34), (6, 7), (6, 14), (6, 41), (7, 19), (7, 30), (7, 41), (8, 12), (8, 30), (8, 31), (8, 37),
  (9, 10), (9, 33), (9, 40), (10, 14), (10, 15), (10, 39), (11, 12), (11, 17), (11, 19), (11, 39), (11, 41), (12, 19), (12, 37), (13, 16), (13, 38), (14, 39), (14, 41),
  (15, 17), (15, 39), (17, 39), (18, 20), (19, 41)]

/-- all 120 edges -/
def edges : List (Fin 42 × Fin 42) := edgesHalf ++ edgesHalf.map fun e => (tau h42 e.1, tau h42 e.2)

end L21.VF6
