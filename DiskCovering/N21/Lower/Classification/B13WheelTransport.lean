module

public import DiskCovering.N21.Lower.Classification.OwnerFaceNetwork
meta import DiskCovering.N21.Lower.Classification.OwnerFaceNetwork
public import DiskCovering.N21.Lower.Residual.B13WheelActual
meta import DiskCovering.N21.Lower.Residual.B13WheelActual

@[expose] public section

/-! Literal owner/face transportation for the 396 marked bigfans and the
three outer-ear orbits.  All thirteen physical boundary owners are kept,
including those absent from the IIO guard list.  The whole source uses one
actual face per three-rod block and one actual deficit vector.  The separate
geometric classification must still extract these incidences from a cover. -/

namespace DiskCovering.N21.Classification.B13WheelTransport

open Residual
open B13WheelData
open scoped BigOperators

def vertex {f : ℕ} (v : Fin (34 + f)) : OwnerFaceNetwork.Vertex 13 8 f :=
  if hv : v.val < 13 then .anchor ⟨v.val, hv⟩
  else if hw : v.val < 34 then .center ⟨v.val - 13, by omega⟩
  else .face ⟨v.val - 34, by omega⟩

set_option maxHeartbeats 0 in
theorem bigfan_face_range : ∀ (j : Fin 396) (f : Fin 17) (h : Fin 3),
    PhysicalGraphs.wheelFace (B13WheelActual.bigSteps j) none f.val h.val < 21 := by
  native_decide

set_option maxHeartbeats 0 in
theorem outerear_face_range : ∀ (j : Fin 3) (f : Fin 16) (h : Fin 3),
    PhysicalGraphs.wheelFace (B13WheelActual.earSteps j)
      (some (OuterEar.positions.getD j.val 0)) f.val h.val < 21 := by
  native_decide

def bigfanLayout (j : Fin 396) : OwnerFaceNetwork.Data 13 8 17 51 77 where
  vertex := vertex (f := 17)
  faceSite := fun f h => ⟨PhysicalGraphs.wheelFace (B13WheelActual.bigSteps j)
    none f.val h.val, bigfan_face_range j f h⟩
  rods := Bigfan.rods j
  anchor := (Bigfan.actual j).anchor

def outerearLayout (j : Fin 3) : OwnerFaceNetwork.Data 13 8 16 50 74 where
  vertex := vertex (f := 16)
  faceSite := fun f h => ⟨PhysicalGraphs.wheelFace (B13WheelActual.earSteps j)
    (some (OuterEar.positions.getD j.val 0)) f.val h.val,
      outerear_face_range j f h⟩
  rods := OuterEar.rods j
  anchor := (OuterEar.actual j).anchor

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bigfan_layout_check : ∀ j : Fin 396,
    OwnerFaceNetwork.check (bigfanLayout j) = true := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem outerear_layout_check : ∀ j : Fin 3,
    OwnerFaceNetwork.check (outerearLayout j) = true := by
  native_decide

end DiskCovering.N21.Classification.B13WheelTransport
