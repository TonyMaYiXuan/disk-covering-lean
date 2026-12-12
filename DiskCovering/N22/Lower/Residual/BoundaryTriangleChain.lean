module

public import DiskCovering.N22.Lower.Residual.BoundaryEarFilling

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.Classification
open DiskCovering.N22.Lower.Classification (StrictVoronoiCover actualEdgeUnit)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical
noncomputable section

namespace StrictVoronoiCover
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover (actualCycle_existsUnique_filling)

variable (D : StrictVoronoiCover)

/-- Three original site labels and three actual Voronoi edges. -/
structure ActualTriangleLoop where
  a : Fin D.m
  b : Fin D.m
  c : Fin D.m
  ab : voronoiDualGraph D.center a b
  bc : voronoiDualGraph D.center b c
  ca : voronoiDualGraph D.center c a

namespace ActualTriangleLoop

variable {D : StrictVoronoiCover} (T : (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.ActualTriangleLoop D))

def chain : DiskCovering.N22.Lower.Classification.ActualEdge D.center→ZMod 2 :=
  actualEdgeUnit (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.BoundaryEarFilling.edge D T.ab)+
    actualEdgeUnit (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.BoundaryEarFilling.edge D T.bc)+
    actualEdgeUnit (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.BoundaryEarFilling.edge D T.ca)

theorem chain_closed :
    (incidence DiskCovering.N22.Lower.Classification.actualEdgeSrc DiskCovering.N22.Lower.Classification.actualEdgeDst).mulVecLin T.chain=0 := by
  funext v
  simp only [chain,map_add,Pi.add_apply,Pi.zero_apply,DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.BoundaryEarFilling.edgeUnit_incidence]
  split_ifs <;> decide +kernel

theorem ab_ne_bc : DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.BoundaryEarFilling.edge D T.ab≠DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.BoundaryEarFilling.edge D T.bc := by
  intro he
  have hh := congrArg Subtype.val he
  change s(T.a,T.b)=s(T.b,T.c) at hh
  rcases Sym2.eq_iff.mp hh with h | h
  · exact T.ab.1 h.1
  · exact T.ca.1 h.1.symm

theorem ab_ne_ca : DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.BoundaryEarFilling.edge D T.ab≠DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.BoundaryEarFilling.edge D T.ca := by
  intro he
  have hh := congrArg Subtype.val he
  change s(T.a,T.b)=s(T.c,T.a) at hh
  rcases Sym2.eq_iff.mp hh with h | h
  · exact T.ca.1 h.1.symm
  · exact T.bc.1 h.2

theorem chain_at_ab : T.chain (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.BoundaryEarFilling.edge D T.ab)=1 := by
  simp only [chain,Pi.add_apply,actualEdgeUnit,ite_true,
    ite_eq_right T.ab_ne_bc,ite_eq_right T.ab_ne_ca,add_zero]

theorem chain_nonzero : T.chain≠0 := by
  intro hz
  have hh := T.chain_at_ab
  rw [hz] at hh
  norm_num at hh

theorem chain_zero_at_vertex (v : Fin D.m) (ha : v≠T.a) (hb : v≠T.b) (hc : v≠T.c)
    (e : DiskCovering.N22.Lower.Classification.ActualEdge D.center) (hv : v∈e.val) : T.chain e=0 := by
  have hne (x y : Fin D.m) (hxy : voronoiDualGraph D.center x y)
      (hx : v≠x) (hy : v≠y) : e≠DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.BoundaryEarFilling.edge D hxy := by
    intro he
    rw [he] at hv
    change v∈s(x,y) at hv
    rcases Sym2.mem_iff.mp hv with h | h
    · exact hx h
    · exact hy h
  simp only [chain,Pi.add_apply,actualEdgeUnit,
    ite_eq_right (hne T.a T.b T.ab ha hb),ite_eq_right (hne T.b T.c T.bc hb hc),
    ite_eq_right (hne T.c T.a T.ca hc ha),zero_add]

theorem exists_nonzero_filling : ∃ coeff : D.Face→ZMod 2,
    (∑ f,coeff f • DiskCovering.N22.Lower.Classification.actualEdgeFaceBoundary f)=T.chain ∧ ∃ f,coeff f≠0 := by
  obtain ⟨coeff,hcoeff,hunique⟩ := D.actualCycle_existsUnique_filling T.chain T.chain_closed
  refine ⟨coeff,hcoeff,?_⟩
  by_contra! hz
  have hzero : (∑ f,coeff f • DiskCovering.N22.Lower.Classification.actualEdgeFaceBoundary f)=0 := by simp [hz]
  exact T.chain_nonzero (hcoeff.symm.trans hzero)

end ActualTriangleLoop
end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Residual.Classification
