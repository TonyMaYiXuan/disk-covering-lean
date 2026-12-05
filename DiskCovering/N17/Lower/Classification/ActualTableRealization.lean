module

public import DiskCovering.N17.Lower.Classification.ActualTable
public import DiskCovering.N17.Lower.Classification.BareNetworkTransport
public import DiskCovering.N17.Lower.Classification.RodSemantics

@[expose] public section

/-! Consume one actual face table at the same competitor radius.

These constructors do not create abstract Gram vectors.  Anchor nodes,
all seventeen center nodes and every face-witness node are precisely the
ones supplied by `ActualTable.node`; the single real angle lift is
`ActualTable.turn`.  In particular the norm bounds needed by the accepted
Gram certificates are consequences of the original cover.
-/

namespace DiskCovering.N17.Classification

open DiskCovering.UnitDiskVoronoi
open DirectCertificate

noncomputable section

namespace PreparedCover.ActualTable

variable {ρ : ℝ} {G : PreparedCover ρ}

def toDirect {faces : List DirectCertificate.Face}
    (T : G.ActualTable (faces.map faceVertices))
    (hB : G.boundary.count = 12) : DirectCertificate.LiftedRealization faces ρ where
  node := T.node
  turn := T.turn
  anchor := by
    intro i hi
    exact T.anchor i (by omega)
  rod := by
    intro e he
    apply T.rod e
    have hf : e ∈ (DirectCertificate.rods faces).toFinset := List.mem_toFinset.mpr he
    rw [direct_rods_table] at hf
    have hg := List.mem_toFinset.mp hf
    simpa only [hB] using hg
  period := by simpa only [hB] using T.period
  ordered := by
    intro i j hij hj
    exact T.ordered i j hij (by omega)
  arc_upper := by
    intro i hi
    exact T.arc_upper i (by omega)

theorem toDirect_norm {faces : List DirectCertificate.Face}
    (T : G.ActualTable (faces.map faceVertices))
    (hB : G.boundary.count = 12) (i : ℕ) :
    sqNorm ((T.toDirect hB).node i) ≤ 1 := T.node_norm i

def toBare {p : BareRoles.Parameter}
    (T : G.ActualTable (BareRoles.faces p))
    (hB : G.boundary.count = p.b) : BareRoles.LiftedRealization p ρ where
  node := T.node
  turn := T.turn
  anchor := by
    intro i hi
    exact T.anchor i (by omega)
  rod := by
    intro e he
    apply T.rod e
    simpa only [BareRoles.graph,hB] using he
  period := by simpa only [hB] using T.period
  ordered := by
    intro i j hij hj
    exact T.ordered i j hij (by omega)
  arc_upper := by
    intro i hi
    exact T.arc_upper i (by omega)

theorem toBare_norm {p : BareRoles.Parameter}
    (T : G.ActualTable (BareRoles.faces p))
    (hB : G.boundary.count = p.b) (i : ℕ) :
    sqNorm ((T.toBare hB).node i) ≤ 1 := T.node_norm i

end PreparedCover.ActualTable

end
end DiskCovering.N17.Classification
