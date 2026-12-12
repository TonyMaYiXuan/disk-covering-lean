module

public import DiskCovering.N27.Upper.Data

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace DiskCovering.N27.Upper
open Geometry.Basic (cross)
open Geometry.Rod (orient)
noncomputable section
open DiskCovering.N27.Upper.Configuration Root.Chart Geometry.Rod.MeshCertificate

def centerFace (k : Fin 37) : Face :=
  ⟨(centerIndices k 0).val,(centerIndices k 1).val,(centerIndices k 2).val⟩

def switchFace (i : Fin 15) : Face :=
  (Geometry.Rod.MeshCertificate.Face.mk i.val (27+i.val) (next i).val).normalize

def capFace (i : Fin 15) : Face :=
  (Geometry.Rod.MeshCertificate.Face.mk i.val (27+(prev i).val) (27+i.val)).normalize

def allFaces : List Face :=
  List.ofFn centerFace ++ List.ofFn switchFace ++ List.ofFn capFace

theorem final_faces : final.toFinset = allFaces.toFinset := by decide +kernel

def fanA (i : Fin 13) : Fin 15 := ⟨i.val+1,by omega⟩
def fanB (i : Fin 13) : Fin 15 := ⟨i.val+2,by omega⟩
def initialFace (i : Fin 13) : Face := ⟨27,28+i.val,29+i.val⟩

theorem initialFace_mem (i : Fin 13) : initialFace i ∈ initial := by
  fin_cases i <;> decide +kernel

structure CoverFacts (z : Root.Vector) : Prop where
  mesh_valid : ∀ s ∈ steps, s.Valid (vertices z)
  fan_positive : ∀ i : Fin 13,
    0 < orient (anchorsAt z 0) (anchorsAt z (fanA i)) (anchorsAt z (fanB i))
  arc_positive : ∀ i : Fin 15,
    0 < cross (anchorsAt z i) (anchorsAt z (next i))
  center_contacts : ∀ (k : Fin 37) (j : Fin 3),
    sqDist (witnessesAt z k) (centersAt z (centerIndices k j)) ≤ (z 4)^2

end
end DiskCovering.N27.Upper
