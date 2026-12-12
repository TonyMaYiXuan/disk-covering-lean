module

public import DiskCovering.N16.Lower.Classification.FaceSlots
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace DiskCovering.N16.Lower.Candidate
open DiskCovering.N16.Lower.Classification (Face)
namespace IntegerTopologyInput

/-! The non-arithmetic part of the fourth-route input.

This is deliberately separate from `Candidate.Input`: the latter also stores
large rational tables, while the runtime integer checker only needs the fixed
graph and face data.  `Candidate.IntegerTopologyBinding` binds these literals
back to the source input.
-/

def centerOrder : Fin 16 → Fin 16 :=
  fun i => (#v[12,13,9,5,6,10,14,15,11,7,4,8,2,1,3,0] : Vector (Fin 16) 16)[i]

def activeFaces : Fin 10 → Face :=
  ![(0,1,12),(2,12,13),(3,4,13),(5,13,14),(6,7,14),
    (8,14,15),(9,10,15),(11,12,15),(12,13,15),(13,14,15)]

def edges : Fin 54 → Fin 38 × Fin 38 :=
  fun i => (#v[
    (0,12),(1,13),(2,14),(3,15),(4,16),(5,17),(6,18),(7,19),
    (8,20),(9,21),(10,22),(11,23),(0,13),(1,14),(2,15),(3,16),
    (4,17),(5,18),(6,19),(7,20),(8,21),(9,22),(10,23),(11,12),
    (28,12),(28,13),(28,24),(29,14),(29,24),(29,25),(30,15),(30,16),
    (30,25),(31,17),(31,25),(31,26),(32,18),(32,19),(32,26),(33,20),
    (33,26),(33,27),(34,21),(34,22),(34,27),(35,23),(35,24),(35,27),
    (36,24),(36,25),(36,27),(37,25),(37,26),(37,27)] : Vector (Fin 38 × Fin 38) 54)[i]

def fullFaces : List Face :=
  [(0,1,12),(0,11,12),(1,2,12),(2,3,13),(2,12,13),(3,4,13),
   (4,5,13),(5,6,14),(5,13,14),(6,7,14),(7,8,14),(8,9,15),
   (8,14,15),(9,10,15),(10,11,15),(11,12,15),(12,13,15),
   (13,14,15)]

def caseBoundary : Nat := 12

def caseFaces : List Face := fullFaces

end IntegerTopologyInput
end DiskCovering.N16.Lower.Candidate
