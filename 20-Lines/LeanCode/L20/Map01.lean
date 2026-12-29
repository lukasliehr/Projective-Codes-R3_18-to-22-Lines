import Lines.Model

/-! # 20 lines: a triangulation of the hull of the best configuration and its antipodes (01)

Label `k + 20` is the antipode of `k`. The hull has two pairs of flat quadrilaterals, so there are four triangulations; the digits of the name choose the diagonals. -/

namespace L20.V01
open Tammes Lines

theorem h40 : 40 = 20 + 20 := rfl

/-- one of each antipodal pair of faces, counterclockwise -/
def half : List (Triple 40) :=
  [(0, 2, 13), (0, 7, 12), (0, 8, 7), (0, 12, 2), (0, 13, 30), (0, 30, 8), (1, 6, 27), (1, 23, 37), (1, 27, 35), (1, 35, 23), (1, 37, 6), (2, 12, 18), (2, 18, 34),
  (2, 34, 13), (3, 11, 15), (3, 17, 29), (3, 29, 11), (4, 8, 30), (4, 9, 31), (4, 25, 8), (4, 30, 9), (4, 31, 36), (4, 36, 25), (5, 6, 18), (5, 18, 16), (5, 27, 6),
  (5, 28, 27), (6, 34, 18), (6, 37, 34), (7, 15, 12), (9, 13, 37), (9, 30, 13), (11, 16, 39), (11, 39, 15), (12, 15, 39), (12, 39, 18), (13, 34, 37), (16, 18, 39)]

/-- all 76 faces -/
def faces : List (Triple 40) := half ++ half.map fun f => (tau h40 f.2.1, tau h40 f.1, tau h40 f.2.2)

/-- one of each antipodal pair of edges, in the order of the certificate; 39 of them are contacts -/
def edgesHalf : List (Fin 40 × Fin 40) :=
  [(0, 2), (0, 7), (0, 8), (0, 12), (0, 13), (0, 30), (1, 6), (1, 23), (1, 27), (1, 35), (1, 37), (2, 12), (2, 13), (2, 18), (2, 34), (3, 11), (3, 15), (3, 17), (3, 29),
  (4, 8), (4, 9), (4, 25), (4, 30), (4, 31), (4, 36), (5, 6), (5, 16), (5, 18), (5, 27), (5, 28), (6, 18), (6, 27), (6, 34), (6, 37), (7, 8), (7, 12), (7, 15), (8, 30),
  (9, 13), (9, 30), (9, 31), (9, 37), (10, 33), (11, 15), (11, 16), (11, 39), (12, 15), (12, 18), (12, 39), (13, 34), (13, 37), (14, 17), (14, 38), (15, 39), (16, 18),
  (16, 39), (18, 39)]

/-- all 114 edges -/
def edges : List (Fin 40 × Fin 40) := edgesHalf ++ edgesHalf.map fun e => (tau h40 e.1, tau h40 e.2)

end L20.V01
