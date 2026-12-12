module

public import DiskCovering.N22.Lower.Classification.OwnerFreeFilling

@[expose] public section

/-!
The unique actual filling contains only III faces.

The boundary of the selected chain has no boundary-owner endpoint.  Its
F₂ coefficient is therefore zero at every edge incident to an owner.
At most two real faces meet such a pair, so a selected face forces every
face at the pair to be selected.  A pair touching the unit circle has only
one face, so no selected pair can touch the circle.  The connected frontier
of the owner's actual convex Voronoi cell now rules out a selected face at
that owner: selected and unselected shared facets would give a separation
of this real frontier.  This argument does not assume a triangulated disk
or a connected abstract link.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open Geometry.UnitDiskVoronoi Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped BigOperators Classical Topology
noncomputable section

namespace StrictVoronoiCover

namespace ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem edgeChain_zero_of_owner_endpoint (e : ActualEdge D.center)
    (x : Fin D.m) (hx : x∈D.boundaryOwners) (hxe : x∈e.val) :
    C.edgeChain e=0 := by
  simp only [edgeChain,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply ite_eq_right
  intro he
  have hxpair : x=C.cycle.vertex i ∨
      x=C.cycle.vertex (finRotate C.cycle.length i) := by
    rw [he] at hxe
    exact Sym2.mem_iff.mp hxe
  rcases hxpair with rfl | rfl
  · exact C.vertex_is_interior i hx
  · exact C.vertex_is_interior (finRotate C.cycle.length i) hx

theorem owner_pair_coeff_sum_zero (x j : Fin D.m) (hx : x∈D.boundaryOwners)
    (hxj : x≠j) (hex : ∃ f : D.Face, x∈f.val ∧ j∈f.val) :
    (∑ f∈D.pairFaces x j,C.fillingCoeff f)=0 :=
  DiskCovering.N22.Lower.Classification.StrictVoronoiCover.OwnerFreeFilling.owner_pair_coeff_sum_zero D C.fillingCoeff C.edgeChain
    C.fillingCoeff_boundary C.edgeChain_zero_of_owner_endpoint x j hx hxj hex

theorem owner_pair_selected_propagates (x j : Fin D.m) (hx : x∈D.boundaryOwners)
    (hxj : x≠j) (f g : D.Face) (hf : C.fillingCoeff f=1)
    (hxf : x∈f.val) (hjf : j∈f.val) (hxg : x∈g.val) (hjg : j∈g.val) :
    C.fillingCoeff g=1 :=
  DiskCovering.N22.Lower.Classification.StrictVoronoiCover.OwnerFreeFilling.owner_pair_selected_propagates D C.fillingCoeff C.edgeChain
    C.fillingCoeff_boundary C.edgeChain_zero_of_owner_endpoint x j hx hxj f g hf hxf hjf hxg hjg

theorem selected_owner_pair_avoids_unit (x j : Fin D.m) (hx : x∈D.boundaryOwners)
    (hxj : x≠j) (f : D.Face) (hf : C.fillingCoeff f=1)
    (hxf : x∈f.val) (hjf : j∈f.val) :
    ∀ p : Point, sqNorm p=1 → VoronoiCell D.center x p →
      VoronoiCell D.center j p → False :=
  DiskCovering.N22.Lower.Classification.StrictVoronoiCover.OwnerFreeFilling.selected_owner_pair_avoids_unit D C.fillingCoeff C.edgeChain
    C.fillingCoeff_boundary C.edgeChain_zero_of_owner_endpoint x j hx hxj f hf hxf hjf

theorem fillingCoeff_one_has_no_owner (f : D.Face) (hf : C.fillingCoeff f=1)
    (x : Fin D.m) (hxf : x∈f.val) : x∉D.boundaryOwners :=
  DiskCovering.N22.Lower.Classification.StrictVoronoiCover.OwnerFreeFilling.coefficient_one_has_no_owner D C.fillingCoeff C.edgeChain
    C.fillingCoeff_boundary C.edgeChain_zero_of_owner_endpoint f hf x hxf

theorem fillingFaces_subset_III : C.fillingFaces ⊆ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) := by
  intro f hf
  apply ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) f).mpr
  intro x hx
  exact C.fillingCoeff_one_has_no_owner f (Finset.mem_filter.mp hf).2 x hx

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification
