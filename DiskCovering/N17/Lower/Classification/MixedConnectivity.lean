module

public import DiskCovering.N17.Lower.Classification.CoreBoundary
public import DiskCovering.N17.Lower.Classification.MixedConnectivityCriterion

@[expose] public section

/-! The complete actual mixed-face graph is connected and admits a cyclic
listing, with all original faces and incidences retained.  This instantiates
the audited geometric criterion with the six-site finite check. -/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N17.Lower.Geometry.FiniteTriangleFan DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
open DiskCovering.Geometry.FiniteComplex.FiniteLinkIncidence
open scoped Classical

noncomputable section
namespace SupportedCycle
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

theorem mixed_inner_pair_at_vertex (i : Fin S.cycle.length) (a : Fin 17)
    (ha : G.InnerSite a) (hne : S.cycle.vertex i ≠ a)
    (f : G.MixedFace) (hif : S.cycle.vertex i ∈ f.val.val) (haf : a ∈ f.val.val) :
    f.val = S.supportFace ((finRotate S.cycle.length).symm i) ∨
      f.val = S.supportFace i :=
  S.mixed_inner_pair_at_vertex_of_check DiskCovering.N17.Lower.Classification.Kernel6Certificate.checked i a ha hne f hif haf

theorem mixed_boundary_edges_at_inner (i : Fin S.cycle.length)
    (e : Sym2 (Fin 17)) (he : S.cycle.vertex i ∈ e) :
    ((G.mixedEdgeFaces e).card = 1 ↔
      e = s(S.cycle.vertex ((finRotate S.cycle.length).symm i),S.cycle.vertex i) ∨
      e = s(S.cycle.vertex i,S.cycle.vertex (finRotate S.cycle.length i))) :=
  S.mixed_boundary_edges_at_inner_of_check DiskCovering.N17.Lower.Classification.Kernel6Certificate.checked i e he

theorem support_ends_reachable (i : Fin S.cycle.length) :
    G.mixedGraph.Reachable (S.supportMixed ((finRotate S.cycle.length).symm i))
      (S.supportMixed i) :=
  S.support_ends_reachable_of_check DiskCovering.N17.Lower.Classification.Kernel6Certificate.checked i

/-- The path joins the two support faces through the actual inner site. -/
theorem support_ends_local_reachable (i : Fin S.cycle.length) :
    (localFaceGraph (fun e : Sym2 (Fin 17) => S.cycle.vertex i ∈ e) G.mixedFaceEdge).Reachable
      (S.supportMixed ((finRotate S.cycle.length).symm i)) (S.supportMixed i) :=
  S.support_ends_local_reachable_of_check DiskCovering.N17.Lower.Classification.Kernel6Certificate.checked i

theorem mixed_at_inner_reachable (i : Fin S.cycle.length) (f : G.MixedFace)
    (hif : S.cycle.vertex i ∈ f.val.val) :
    G.mixedGraph.Reachable (S.supportMixed i) f :=
  S.mixed_at_inner_reachable_of_check DiskCovering.N17.Lower.Classification.Kernel6Certificate.checked i f hif

include S in
theorem mixedGraph_connected : G.mixedGraph.Connected :=
  S.mixedGraph_connected_of_check DiskCovering.N17.Lower.Classification.Kernel6Certificate.checked

end SupportedCycle
namespace PreparedCover
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem mixedGraph_connected : G.mixedGraph.Connected :=
  G.mixedGraph_connected_of_check DiskCovering.N17.Lower.Classification.Kernel6Certificate.checked

theorem mixed_cycle_exists :
    ∃ xs : List G.MixedFace, xs.Nodup ∧ xs.length = Fintype.card G.MixedFace ∧
      3 ≤ xs.length ∧ (∀ f, f ∈ xs) ∧
      ∀ f g, G.mixedGraph.Adj f g ↔
        s(f,g) ∈ (DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map
          (fun fg => s(fg.1,fg.2)) :=
  G.mixed_cycle_exists_of_check DiskCovering.N17.Lower.Classification.Kernel6Certificate.checked

end PreparedCover
end
end DiskCovering.N17.Lower.Classification
