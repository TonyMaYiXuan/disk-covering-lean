module

public import DiskCovering.N21.Lower.Classification.OwnerFaceNetwork
meta import DiskCovering.N21.Lower.Classification.OwnerFaceNetwork
public import DiskCovering.N21.Lower.Residual.B13SeparatorExclusion
meta import DiskCovering.N21.Lower.Residual.B13SeparatorExclusion
public import DiskCovering.N21.Lower.Residual.B13EarExclusion
meta import DiskCovering.N21.Lower.Residual.B13EarExclusion

@[expose] public section

/-! Actual owner/face transportation for all three centroid-face sources and
all true-ear sources.  A zero word step reuses the identical physical owner
label.  Extraction of the true faces and the admissible word from an
arbitrary B13 cover is supplied by PureInnerPrototypes, MixedAnnulusActual
and ResidualBranches. It is not an assumption of either finite checker. -/

namespace DiskCovering.N21.Lower.Classification.B13Transport

open DiskCovering.N21.Lower.Residual
open scoped BigOperators

namespace Separator

open Residual.B13SeparatorData

def vertex (v : Fin 43) : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.Vertex 13 8 9 :=
  if hv : v.val < 13 then .anchor ⟨v.val, hv⟩
  else if hw : v.val < 34 then .center ⟨v.val - 13, by omega⟩
  else .face ⟨v.val - 34, by omega⟩

def faceSite (j : Fin 20664) (f : Fin 9) (h : Fin 3) : Fin 21 :=
  if hf : f.val < 8 then
    if h.val = 0 then ⟨8 + (mark (word j) ⟨f.val, hf⟩).val, by omega⟩
    else if h.val = 1 then ⟨f.val, by omega⟩
    else ⟨(f.val + 1) % 8, by omega⟩
  else ⟨selectedFace (group j) h.val, by unfold selectedFace; split_ifs <;> omega⟩

def layout (j : Fin 20664) : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.Data 13 8 9 43 43 where
  vertex := vertex
  faceSite := faceSite j
  rods := rods j
  anchor := anchor

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The literal data, rather than a guessed graph with the same dimensions,
passes the physical incidence check for all 20664 source/word pairs. -/
theorem layout_check_all : ∀ j : Fin 20664,
    DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.check (layout j) = true := by
  native_decide

end Separator

namespace Ear

open Residual.B13EarData
open Residual.B13SeparatorData (U cap slack pairs)

def vertex (v : Fin 41) : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.Vertex 13 7 8 :=
  if hv : v.val < 13 then .anchor ⟨v.val, hv⟩
  else if hw : v.val < 33 then .center ⟨v.val - 13, by omega⟩
  else .face ⟨v.val - 33, by omega⟩

def faceSite (j : Fin 1113) (f : Fin 8) (h : Fin 3) : Fin 20 :=
  if hf : f.val < 7 then
    if h.val = 0 then ⟨7 + (mark j ⟨f.val, hf⟩).val, by omega⟩
    else if h.val = 1 then ⟨f.val, by omega⟩
    else ⟨(f.val + 1) % 7, by omega⟩
  else if h.val = 0 then 6 else if h.val = 1 then 0 else 1

def layout (j : Fin 1113) : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.Data 13 7 8 41 38 where
  vertex := vertex
  faceSite := faceSite j
  rods := rods j
  anchor := anchor

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout_check_all : ∀ j : Fin 1113,
    DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.check (layout j) = true := by
  native_decide

end Ear
end DiskCovering.N21.Lower.Classification.B13Transport
