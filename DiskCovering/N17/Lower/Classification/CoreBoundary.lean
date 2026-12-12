module

public import DiskCovering.N17.Lower.Classification.CoreBoundaryCriterion
public import DiskCovering.N17.Lower.Classification.Kernel6

@[expose] public section

/-! The complete actual inner-face boundary is the supported Hamiltonian
cycle.  This instantiates the audited geometric criterion with the checked
finite six-site classification; the support faces retain their witnesses. -/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N17.Lower.Geometry.FiniteTriangleFan DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
open scoped Classical

noncomputable section
namespace SupportedCycle
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

theorem inner_pair_one_iff (u v : Fin S.cycle.length) (hne : u ≠ v) :
    (((innerVoronoiFaces G.centers).filter
      (fun f => S.cycle.vertex u ∈ f.val ∧ S.cycle.vertex v ∈ f.val)).card = 1 ↔
      u = finRotate S.cycle.length v ∨ v = finRotate S.cycle.length u) :=
  S.inner_pair_one_iff_of_check DiskCovering.N17.Lower.Classification.Kernel6Certificate.checked u v hne

theorem inner_boundary_on_ring {u v : Fin 17} (he : (u,v) ∈ G.innerBoundary) :
    ∃ i : Fin S.cycle.length,
      s(u,v) = s(S.cycle.vertex i,S.cycle.vertex (finRotate S.cycle.length i)) :=
  S.inner_boundary_on_ring_of_check DiskCovering.N17.Lower.Classification.Kernel6Certificate.checked he

theorem inner_boundary_eq_cycle :
    G.innerBoundary = Finset.univ.image (fun i : Fin S.cycle.length =>
      (S.cycle.vertex i,S.cycle.vertex (finRotate S.cycle.length i))) :=
  S.inner_boundary_eq_cycle_of_check DiskCovering.N17.Lower.Classification.Kernel6Certificate.checked

theorem outer_face_inner_edge_is_support (g : G.Face)
    (hg : g ∉ innerVoronoiFaces G.centers) (u v : Fin 17)
    (hu : G.InnerSite u) (hv : G.InnerSite v) (hne : u ≠ v)
    (hug : u ∈ g.val) (hvg : v ∈ g.val) :
    ∃ i : Fin S.cycle.length, g = S.supportFace i ∧
      s(u,v) = s(S.cycle.vertex i,S.cycle.vertex (finRotate S.cycle.length i)) :=
  S.outer_face_inner_edge_is_support_of_check DiskCovering.N17.Lower.Classification.Kernel6Certificate.checked
    g hg u v hu hv hne hug hvg

end SupportedCycle
end
end DiskCovering.N17.Lower.Classification
