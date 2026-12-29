import Lines.Model

/-! # 22 lines: a triangulation of the hull of the best configuration and its antipodes

Label `k + 22` is the antipode of `k`. All facets of the hull are triangles. -/

namespace L22
open Tammes Lines

theorem h44 : 44 = 22 + 22 := rfl

/-- one of each antipodal pair of faces, counterclockwise -/
def half : List (Triple 44) :=
  [(0, 2, 21), (0, 5, 13), (0, 13, 39), (0, 21, 5), (0, 39, 2), (1, 7, 9), (1, 9, 37), (1, 11, 14), (1, 14, 40), (1, 37, 11), (1, 40, 7), (2, 7, 40), (2, 16, 21),
  (2, 39, 7), (2, 40, 16), (3, 8, 10), (3, 10, 34), (3, 19, 20), (3, 20, 8), (3, 34, 19), (4, 8, 43), (4, 9, 10), (4, 10, 8), (4, 27, 37), (4, 37, 9), (4, 43, 27),
  (5, 15, 33), (5, 33, 13), (6, 12, 17), (6, 17, 29), (6, 29, 31), (6, 31, 32), (6, 32, 12), (8, 20, 38), (8, 38, 43), (11, 35, 41), (11, 41, 14), (12, 35, 17),
  (12, 41, 35), (14, 41, 42), (14, 42, 40), (16, 40, 42)]

/-- all 84 faces -/
def faces : List (Triple 44) := half ++ half.map fun f => (tau h44 f.2.1, tau h44 f.1, tau h44 f.2.2)

/-- one of each antipodal pair of edges, in the order of the certificate; 42 of them are contacts -/
def edgesHalf : List (Fin 44 × Fin 44) :=
  [(0, 2), (0, 5), (0, 13), (0, 21), (0, 39), (1, 7), (1, 9), (1, 11), (1, 14), (1, 37), (1, 40), (2, 7), (2, 16), (2, 21), (2, 39), (2, 40), (3, 8), (3, 10), (3, 19),
  (3, 20), (3, 34), (4, 8), (4, 9), (4, 10), (4, 27), (4, 37), (4, 43), (5, 13), (5, 15), (5, 21), (5, 33), (6, 12), (6, 17), (6, 29), (6, 31), (6, 32), (7, 9), (7, 39),
  (7, 40), (8, 10), (8, 20), (8, 38), (8, 43), (9, 10), (9, 37), (10, 34), (11, 14), (11, 35), (11, 37), (11, 41), (12, 17), (12, 35), (12, 41), (13, 19), (13, 39),
  (14, 40), (14, 41), (14, 42), (16, 21), (16, 40), (16, 42), (18, 20), (19, 20)]

/-- all 126 edges -/
def edges : List (Fin 44 × Fin 44) := edgesHalf ++ edgesHalf.map fun e => (tau h44 e.1, tau h44 e.2)

end L22
