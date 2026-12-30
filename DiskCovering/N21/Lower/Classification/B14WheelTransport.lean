module

public import DiskCovering.N21.Lower.Classification.OwnerFaceNetwork
meta import DiskCovering.N21.Lower.Classification.OwnerFaceNetwork
public import DiskCovering.N21.Lower.Residual.B14WheelExclusion
meta import DiskCovering.N21.Lower.Residual.B14WheelExclusion

@[expose] public section

/-!
Transport of all twelve original six-wheel networks. The source retains
only owners that appear in its face list; an absent owner is not merged
with any retained point. Every retained owner is looked up in the original
14-arc identity array and is mapped to that same physical boundary owner.
One actual Voronoi witness supplies each three-rod face block.
-/

namespace DiskCovering.N21.Lower.Classification.B14WheelTransport

open DiskCovering.N21.Lower.Residual Residual.B14WheelData
open scoped BigOperators

def ownerIndex (j : Fin 12) (s : ℕ) : Fin 14 :=
  ((List.finRange 14).find? fun h =>
    decide ((source j).arcs.getD h.val none = some s)).getD 0

def centerIndex (j : Fin 12) (s : ℕ) : Fin 21 :=
  if hs : s < 7 then ⟨s,by omega⟩
  else ⟨7 + (ownerIndex j s).val,by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_shape : ∀ j : Fin 12,
    (source j).nodes = 14 + (source j).centers + (source j).faces.size ∧
    (∀ (q : Fin (source j).faces.size) (h : Fin 3),
      ((source j).faces.getD q.val #[]).getD h.val 0 < (source j).centers) ∧
    (∀ s : Fin (source j).centers, 7 ≤ s.val →
      (source j).arcs.getD (ownerIndex j s.val).val none = some s.val) := by
  native_decide

def vertex (j : Fin 12) (v : Fin (source j).nodes) :
    DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.Vertex 14 7 (source j).faces.size :=
  if hv : v.val < 14 then .anchor ⟨v.val,hv⟩
  else if hw : v.val < 14 + (source j).centers then
    .center (centerIndex j (v.val - 14))
  else .face ⟨v.val - (14 + (source j).centers),by
    have hs := (source_shape j).1
    have hh := v.isLt
    omega⟩

def faceSite (j : Fin 12) (q : Fin (source j).faces.size) (h : Fin 3) : Fin 21 :=
  centerIndex j (((source j).faces.getD q.val #[]).getD h.val 0)

abbrev layout (j : Fin 12) :
    DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.Data 14 7 (source j).faces.size (source j).nodes (source j).rodCount where
  vertex := vertex j
  faceSite := faceSite j
  rods := (source j).rods
  anchor := (source j).anchor

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layout_check_all : ∀ j : Fin 12,
    DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.check (layout j) = true := by
  native_decide

end DiskCovering.N21.Lower.Classification.B14WheelTransport
