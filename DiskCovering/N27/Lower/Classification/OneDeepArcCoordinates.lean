module

public import DiskCovering.N27.Lower.Classification.ShellArcData
meta import DiskCovering.N27.Lower.Classification.ShellArcData
public import DiskCovering.N27.Lower.Classification.OneDeepPolygon
meta import DiskCovering.N27.Lower.Classification.OneDeepPolygon

@[expose] public section


/-! Exact coordinate identity between a nonwrapping piece of the real
cyclic shell and the finite linear polygon generator. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepArcCoordinates
open DiskCovering.N27.Lower.Classification.ShellArcData DiskCovering.N27.Lower.Classification.OneDeepPolygon

def height {n : ℕ} (hn : n≤12) (length : Fin n) : Vertex :=
  ⟨length.val,by have := length.isLt; omega⟩

def CoefficientIdentity : Prop := ∀ n : Fin 13, 3≤n.val → ∀ start length : Fin n.val,
    ∀ i j : Vertex, i.val≤length.val → j.val≤length.val → i<j →
      DiskCovering.N27.Lower.Classification.ShellArcData.coefficient start length.val (point start i.val) (point start j.val)=
        polygonBoundary 0 (height (by omega : n.val≤12) length) (i,j)

opaque CoefficientIdentity.decision : Decidable CoefficientIdentity := by
  unfold CoefficientIdentity
  infer_instance

def coefficientCheck : Bool := @decide CoefficientIdentity CoefficientIdentity.decision

theorem coefficient_check : coefficientCheck=true := by native_decide

private theorem coefficient_decided : CoefficientIdentity :=
  @of_decide_eq_true CoefficientIdentity CoefficientIdentity.decision coefficient_check

theorem coefficient_identity {n : ℕ} (hn : n≤12) (hn3 : 3≤n)
    (start length : Fin n) (i j : Vertex)
    (hi : i.val≤length.val) (hj : j.val≤length.val) (hij : i<j) :
    DiskCovering.N27.Lower.Classification.ShellArcData.coefficient start length.val (point start i.val) (point start j.val)=
      polygonBoundary 0 (height hn length) (i,j) :=
  coefficient_decided ⟨n,by omega⟩ hn3 start length i j hi hj hij

def BoundaryEdgeCases : Prop := ∀ h : Vertex, ∀ e : Edge, polygonBoundary 0 h e≠0 →
    e.2.val=e.1.val+1 ∨ (e.1=0 ∧ e.2=h)

opaque BoundaryEdgeCases.decision : Decidable BoundaryEdgeCases := by
  unfold BoundaryEdgeCases
  infer_instance

def boundaryEdgeCheck : Bool := @decide BoundaryEdgeCases BoundaryEdgeCases.decision

theorem boundaryEdge_check : boundaryEdgeCheck=true := by native_decide

private theorem boundaryEdge_decided : BoundaryEdgeCases :=
  @of_decide_eq_true BoundaryEdgeCases BoundaryEdgeCases.decision boundaryEdge_check

theorem boundary_edge_cases (h : Vertex) (e : Edge) (he : polygonBoundary 0 h e≠0) :
    e.2.val=e.1.val+1 ∨ (e.1=0 ∧ e.2=h) :=
  boundaryEdge_decided h e he

end DiskCovering.N27.Lower.Classification.OneDeepArcCoordinates
