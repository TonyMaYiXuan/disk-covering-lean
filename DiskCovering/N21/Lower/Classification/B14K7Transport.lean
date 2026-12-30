module

public import DiskCovering.N21.Lower.Classification.OwnerFaceNetwork
meta import DiskCovering.N21.Lower.Classification.OwnerFaceNetwork
public import DiskCovering.N21.Lower.Residual.B14K7Exclusion
meta import DiskCovering.N21.Lower.Residual.B14K7Exclusion

@[expose] public section

/-! The 4 × 4950 B14 seven-ring tables retain all physical owners and twelve
actual common face witnesses.  The capped simplex follows from positivity
of the actual responsibility arcs.  Existence of the four inner-face types
and the admissible guard word is a separate geometric classification task. -/

namespace DiskCovering.N21.Lower.Classification.B14K7Transport

open DiskCovering.N21.Lower.Residual Residual.B14K7Data Residual.B14RoleChecks.B14K7Data
open Residual.B14Common (U cap slack pairs)
open scoped BigOperators

def vertex (v : Fin 47) : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.Vertex 14 7 12 :=
  if hv : v.val < 14 then .anchor ⟨v.val, hv⟩
  else if hw : v.val < 35 then .center ⟨v.val - 14, by omega⟩
  else .face ⟨v.val - 35, by omega⟩

def faceSite (j : Fin 19800) (f : Fin 12) (h : Fin 3) : Fin 21 :=
  if hf : f.val < 7 then
    if h.val = 0 then ⟨7 + (mark (word j) ⟨f.val, hf⟩).val, by omega⟩
    else if h.val = 1 then ⟨f.val, by omega⟩
    else ⟨(f.val + 1) % 7, by omega⟩
  else ⟨(innerVertex (kernel j) (f.val - 7) h.val).val, by omega⟩

def layout (j : Fin 19800) : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.Data 14 7 12 47 50 where
  vertex := vertex
  faceSite := faceSite j
  rods := rods j
  anchor := anchor

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout_check_all : ∀ j : Fin 19800,
    DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.check (layout j) = true := by
  native_decide

end DiskCovering.N21.Lower.Classification.B14K7Transport
