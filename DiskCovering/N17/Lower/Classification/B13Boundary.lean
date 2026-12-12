module

public import DiskCovering.N17.Lower.Classification.BareActualTable
public import DiskCovering.N17.Lower.Classification.B13EarBridge

@[expose] public section

/-! The actual B13 entrance to the complete bare-collar table.

Every outer Voronoi edge is an original boundary edge.  The proof uses
the actual supported core, the complete mixed-face cycle and all thirteen
responsibility arcs; it imposes no symmetry on the covering centers.
-/

namespace DiskCovering.N17.Lower.Classification

noncomputable section

namespace PreparedCover

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem outerEdgesAreBoundary_thirteen (_S : SupportedCycle G)
    (hB : G.boundary.count = 13) : G.OuterEdgesAreBoundary :=
  G.thirteen_outer_edges_boundary hB

end PreparedCover
end
end DiskCovering.N17.Lower.Classification
