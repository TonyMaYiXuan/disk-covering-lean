module

public import DiskCovering.N21.Lower.Classification.OwnerFaceNetwork
meta import DiskCovering.N21.Lower.Classification.OwnerFaceNetwork
public import DiskCovering.N21.Lower.Residual.B13WheelExclusion
meta import DiskCovering.N21.Lower.Residual.B13WheelExclusion

@[expose] public section

/-! Literal owner/face transportation for the 396 marked bigfans and the
three outer-ear orbits.  All thirteen physical boundary owners are kept,
including those absent from the IIO guard list.  The whole source uses one
actual face per three-rod block and one actual deficit vector.  The separate
geometric classification must still extract these incidences from a cover. -/

namespace DiskCovering.N21.Lower.Classification.B13WheelTransport

open DiskCovering.N21.Lower.Residual
open Residual.B13WheelData Residual.B13WheelExclusion.B13WheelData
open scoped BigOperators

def vertex {f : ℕ} (v : Fin (34 + f)) : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.Vertex 13 8 f :=
  if hv : v.val < 13 then .anchor ⟨v.val, hv⟩
  else if hw : v.val < 34 then .center ⟨v.val - 13, by omega⟩
  else .face ⟨v.val - 34, by omega⟩

set_option maxHeartbeats 0 in
theorem bigfan_face_range : ∀ (j : Fin 396) (f : Fin 17) (h : Fin 3),
    Residual.PhysicalGraphs.wheelFace (Residual.B13WheelExclusion.bigSteps j) none f.val h.val < 21 := by
  native_decide

set_option maxHeartbeats 0 in
theorem outerear_face_range : ∀ (j : Fin 3) (f : Fin 16) (h : Fin 3),
    Residual.PhysicalGraphs.wheelFace (Residual.B13WheelExclusion.earSteps j)
      (some (Residual.B13WheelData.OuterEar.positions.getD j.val 0)) f.val h.val < 21 := by
  native_decide

def bigfanLayout (j : Fin 396) : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.Data 13 8 17 51 77 where
  vertex := vertex (f := 17)
  faceSite := fun f h => ⟨Residual.PhysicalGraphs.wheelFace (Residual.B13WheelExclusion.bigSteps j)
    none f.val h.val, bigfan_face_range j f h⟩
  rods := Residual.B13WheelData.Bigfan.rods j
  anchor := (Residual.B13WheelData.Bigfan.actual j).anchor

def outerearLayout (j : Fin 3) : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.Data 13 8 16 50 74 where
  vertex := vertex (f := 16)
  faceSite := fun f h => ⟨Residual.PhysicalGraphs.wheelFace (Residual.B13WheelExclusion.earSteps j)
    (some (Residual.B13WheelData.OuterEar.positions.getD j.val 0)) f.val h.val,
      outerear_face_range j f h⟩
  rods := Residual.B13WheelData.OuterEar.rods j
  anchor := (Residual.B13WheelData.OuterEar.actual j).anchor

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bigfan_layout_check : ∀ j : Fin 396,
    DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.check (bigfanLayout j) = true := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem outerear_layout_check : ∀ j : Fin 3,
    DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.check (outerearLayout j) = true := by
  native_decide

end DiskCovering.N21.Lower.Classification.B13WheelTransport
