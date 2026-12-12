module

public import DiskCovering.N20.Lower.Classification.NormalForms.ForwardWord

@[expose] public section

/-! Reverse traversal of the same actual mixed-face cycle.  The face
shift makes its BI letter at index i exactly the old BI letter at rev i.
No face, site, or witness is replaced. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.N20.Lower.Classification.NormalForms.ForwardWord
noncomputable section

variable {R : ℝ} {D : DiskCovering.N20.Lower.Classification.Data R} (W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D))

def reversed : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D) where
  count := W.count
  lower := W.lower
  face := ((reversal W.count).trans W.next).trans W.face
  adjacent := by
    intro i
    change (DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.graph D.prepared.center).Adj
      (W.face (W.next (reversal W.count i)))
      (W.face (W.next (reversal W.count (W.next i))))
    rw [reversal_step]
    exact (W.adjacent (reversal W.count i)).symm

@[simp] theorem reversed_face (i : Fin W.count) :
    W.reversed.face i=W.face (W.next (reversal W.count i)) := rfl

theorem reversed_edge (i : Fin W.count) : W.reversed.edge i=W.edge (reversal W.count i) := by
  classical
  by_contra hne
  let f := (W.reversed.face i).val
  let g := (W.reversed.face (W.reversed.next i)).val
  have hfg : f ≠ g := by
    intro he
    exact (W.reversed.adjacent i).1 (Subtype.ext he)
  have h₁f : W.reversed.edge i ∈ f.linkTriangle.edges :=
    (W.reversed.edge_spec i).2.1
  have h₁g : W.reversed.edge i ∈ g.linkTriangle.edges :=
    (W.reversed.edge_spec i).2.2
  have h₂f : W.edge (reversal W.count i) ∈ f.linkTriangle.edges :=
    (W.edge_spec (reversal W.count i)).2.2
  have h₂g : W.edge (reversal W.count i) ∈ g.linkTriangle.edges := by
    change W.edge (reversal W.count i) ∈
      (W.face (W.next (reversal W.count (W.next i)))).val.linkTriangle.edges
    rw [reversal_step]
    exact (W.edge_spec (reversal W.count i)).2.1
  exact Geometry.UnitDiskVoronoi.actualLink_unique_face_of_two_edges D.prepared.general_position.no_three
    f g (W.reversed.edge i) (W.edge (reversal W.count i)) hfg hne
    h₁f h₁g h₂f h₂g

theorem reversed_endpoints (i : Fin W.count) :
    W.reversed.outer i=W.outer (reversal W.count i) ∧
      W.reversed.inner i=W.inner (reversal W.count i) := by
  have hpair : s(W.reversed.outer i,W.reversed.inner i)=
      s(W.outer (reversal W.count i),W.inner (reversal W.count i)) := by
    rw [←(W.reversed.endpoints i).1,←(W.endpoints (reversal W.count i)).1,W.reversed_edge]
  rcases Sym2.eq_iff.mp hpair with h | h
  · exact h
  · exact False.elim ((W.endpoints (reversal W.count i)).2.2
      (h.1 ▸ (W.reversed.endpoints i).2.1))

@[simp] theorem reversed_outer (i : Fin W.count) :
    W.reversed.outer i=W.outer (reversal W.count i) := (W.reversed_endpoints i).1

@[simp] theorem reversed_inner (i : Fin W.count) :
    W.reversed.inner i=W.inner (reversal W.count i) := (W.reversed_endpoints i).2

@[simp] theorem reversed_outerIndex (i : Fin W.count) :
    W.reversed.outerIndex i=W.outerIndex (reversal W.count i) := by
  apply D.cycle.owner_injective
  exact (W.reversed.outerIndex_owner i).trans
    ((W.reversed_outer i).trans (W.outerIndex_owner _).symm)

@[simp] theorem reversed_innerIndex (E : GuardedCycle D) (hRU : R ≤ radiusUpper)
    (i : Fin W.count) :
    W.reversed.innerIndex E hRU i=W.innerIndex E hRU (reversal W.count i) := by
  apply E.cycle.vertex_injective
  exact (W.reversed.innerIndex_vertex E hRU i).trans
    ((W.reversed_inner i).trans (W.innerIndex_vertex E hRU _).symm)

theorem reversal_previous (i : Fin W.count) :
    reversal W.count (W.next.symm i)=W.next (reversal W.count i) := by
  have h := reversal_cycle (W.next.symm i)
  rw [Equiv.apply_symm_apply] at h
  have hn := congrArg W.next h
  rw [Equiv.apply_symm_apply] at hn
  exact hn.symm

@[simp] theorem reversed_outerIndex_previous (i : Fin W.count) :
    W.reversed.outerIndex (W.reversed.next.symm i)=
      W.outerIndex (W.next (reversal W.count i)) := by
  exact (W.reversed_outerIndex (W.next.symm i)).trans
    (congrArg W.outerIndex (W.reversal_previous i))

@[simp] theorem reversed_inner_previous (i : Fin W.count) :
    W.reversed.inner (W.reversed.next.symm i)=W.inner (W.next (reversal W.count i)) := by
  exact (W.reversed_inner (W.next.symm i)).trans
    (congrArg W.inner (W.reversal_previous i))

end
end DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order
