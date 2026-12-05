module

public import DiskCovering.N27.Lower.B16.Classification.B16EightOuterFan

@[expose] public section

/-!
The entire B16 eight-shell parent, from its actual partition counts.

The complete short-walk census, forty new folded-support sources and five
original rescue sources force the balanced support. Genuine shell chords
and shared-deep pairs force three deep sites and no attachment. The whole
actual face atlas supplies the complete 32-case central classification;
the 24 paths and all possible owner ears are excluded by physical source
maps. Actual edge incidences then recover all sixteen outer fan faces.
The same labels realize the full balanced triangle moment source, on its
complete continuous deficit domain. No ordering, graph, transport or
continuous-energy premise is supplied to this theorem.
-/
namespace DiskCovering.N27.Classification
open Residual B16EightLayerData B16EightSourceRealization
open scoped Classical
noncomputable section

namespace TriangularEightDiagram
variable {R : ℝ} {C : ActualCompetitor R} (T : TriangularEightDiagram C)

theorem excluded (T : TriangularEightDiagram C) : False := by
  apply B16EightSourceRealization.excluded C T.base.base.count (fullSource T.triangle)
    T.base.base.relabel T.base.vertex
  · intro j
    rw [T.base.vertex_owner]
    exact T.base.base.owner_binding j
  · change BoundarySourceRealization.FacesRealized C T.base.vertex
      (B16EightSourceFaces.source (fullSource T.triangle))
    rw [B16EightSourceFaces.full_binding]
    intro f hf
    rcases Finset.mem_union.mp hf with hf | hc
    · rcases Finset.mem_union.mp hf with hs | hfan
      · exact T.base.support_realized f hs
      · exact T.fan_realized f hfan
    · exact T.core_realized f hc

end TriangularEightDiagram

theorem b16_eight_excluded {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=16) (hk : C.interfaceShell.card=8) : False := by
  obtain ⟨D⟩ := BalancedEightDiagram.exists_actual C hB hk
  obtain ⟨E,_hE⟩ := D.exists_colored
  obtain ⟨T,_hT⟩ := E.exists_triangular
  exact T.excluded

end
end DiskCovering.N27.Classification
