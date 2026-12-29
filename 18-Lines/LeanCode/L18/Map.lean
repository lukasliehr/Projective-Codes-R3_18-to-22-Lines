import Lines.Model

/-! # 18 lines: a triangulation of the hull of the best configuration and its antipodes

Label `k + 18` is the antipode of `k`. All facets of the hull are triangles. -/

namespace L18
open Tammes Lines

theorem h36 : 36 = 18 + 18 := rfl

/-- one of each antipodal pair of faces, counterclockwise -/
def half : List (Triple 36) :=
  [(0, 2, 8), (0, 8, 11), (0, 11, 23), (0, 23, 25), (0, 25, 2), (1, 10, 29), (1, 12, 17), (1, 17, 21), (1, 21, 10), (1, 29, 12), (2, 17, 22), (2, 22, 33), (2, 25, 17),
  (2, 33, 8), (3, 14, 35), (3, 24, 14), (3, 28, 24), (4, 13, 30), (4, 15, 13), (4, 30, 35), (5, 7, 14), (5, 14, 34), (5, 27, 29), (5, 34, 27), (6, 13, 15), (6, 15, 26),
  (6, 16, 13), (6, 26, 10), (6, 32, 16), (7, 35, 14), (8, 28, 11), (9, 11, 30), (9, 13, 16), (9, 30, 13)]

/-- all 68 faces -/
def faces : List (Triple 36) := half ++ half.map fun f => (tau h36 f.2.1, tau h36 f.1, tau h36 f.2.2)

/-- one of each antipodal pair of edges, in the order of the certificate; 36 of them are contacts -/
def edgesHalf : List (Fin 36 × Fin 36) :=
  [(0, 2), (0, 8), (0, 11), (0, 23), (0, 25), (1, 10), (1, 12), (1, 17), (1, 21), (1, 29), (2, 8), (2, 17), (2, 22), (2, 25), (2, 33), (3, 14), (3, 24), (3, 28), (3, 35),
  (4, 13), (4, 15), (4, 30), (4, 35), (5, 7), (5, 14), (5, 27), (5, 29), (5, 34), (6, 10), (6, 13), (6, 15), (6, 16), (6, 26), (6, 32), (7, 14), (7, 35), (8, 11),
  (8, 28), (8, 33), (9, 11), (9, 13), (9, 16), (9, 30), (10, 29), (11, 30), (12, 17), (12, 31), (13, 15), (13, 16), (14, 34), (14, 35)]

/-- all 102 edges -/
def edges : List (Fin 36 × Fin 36) := edgesHalf ++ edgesHalf.map fun e => (tau h36 e.1, tau h36 e.2)

end L18
