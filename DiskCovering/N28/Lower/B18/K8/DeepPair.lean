module

public import DiskCovering.Geometry.CentralPatch.EightShellCore
public import DiskCovering.N28.Lower.Classification.ActualCentral
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalShellSpan

@[expose] public section

namespace DiskCovering.N28.Lower.B18.K8.EightDeepPair
open Root (upperRadius)

open Classification.ActualCentral
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralPatchIncidence Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.CentralPatch.EightShellCore
open scoped Classical
noncomputable section

variable {c : Fin 28 → Point} {r : ℝ} {C : BoundaryCycle c} (A : Frame c r C)

private theorem ten (h18 : C.count = 18) : (originalBlock A.root).card = 10 := by
  rw [(A.saturated (by omega)).1]
  have h := Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card c
  rw [← C.count_eq_boundary_card, h18] at h
  omega

private theorem short (hr : r ≤ upperRadius) (h8 : A.rim.size = 8)
    {i j : Fin A.rim.size} (edge : VoronoiAdjacent c (A.rim.vertex i) (A.rim.vertex j)) :
    j = finRotate A.rim.size i ∨ i = finRotate A.rim.size j :=
  B16.LowDegree.ElevenShell.OriginalShellSpan.adjacent_of_eight A.rim A.diagram.normalized
    hr C h8 A.deep edge

/-- The eight actual rim faces have one deep label each. The two other
central faces both contain the two deep labels. -/
theorem central_partition (h18 : C.count = 18) (hr : r ≤ upperRadius) (h8 : A.rim.size = 8) :
    (rimFaces A.rim).card = 8 ∧ (faces c (originalBlock A.root) \ rimFaces A.rim).card = 2 ∧
    (∀ f ∈ rimFaces A.rim, (f.val ∩ deepSites c).card = 1) ∧
    ∀ f ∈ faces c (originalBlock A.root) \ rimFaces A.rim, deepSites c ⊆ f.val :=
  Geometry.CentralPatch.EightShellCore.central_partition A.rim A.diagram.normalized
    (short A hr h8) A.rootDeep A.deep (ten A h18) h8

/-- The two original deep sites share the edge between the off-rim faces. -/
theorem deep_edge (h18 : C.count = 18) (hr : r ≤ upperRadius) (h8 : A.rim.size = 8) :
    ∃ a b, a ≠ b ∧ deepSites c = {a, b} ∧ VoronoiAdjacent c a b ∧
      pairFaces c (originalBlock A.root) a b = faces c (originalBlock A.root) \ rimFaces A.rim :=
  Geometry.CentralPatch.EightShellCore.deep_edge A.rim A.diagram.normalized
    (short A hr h8) A.rootDeep A.deep (ten A h18) h8

/-- The actual deep degrees sum to twelve. This holds for either possible
number of original outer ears. -/
theorem degree_sum (h18 : C.count = 18) (hr : r ≤ upperRadius) (h8 : A.rim.size = 8)
    {a b : Fin 28} (hab : a ≠ b) (hd : deepSites c = {a, b}) :
    (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c a).card + (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c b).card = 12 :=
  Geometry.CentralPatch.EightShellCore.degree_sum A.rim A.diagram.normalized
    (short A hr h8) A.rootDeep A.deep (ten A h18) h8 hab hd

/-- A six-degree deep site supports four consecutive original rim edges. -/
theorem six_rim_arc (h18 : C.count = 18) (hr : r ≤ upperRadius) (h8 : A.rim.size = 8)
    {a b : Fin 28} (hab : a ≠ b) (hd : deepSites c = {a, b})
    (ha6 : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c a).card = 6) :
    ∃ start : Fin 8, ∀ k : Fin 8,
      a ∈ (A.rim.insideFace (Fin.cast h8.symm (start + k))).val ↔ k.val < 4 :=
  Geometry.CentralPatch.EightShellCore.six_rim_arc A.rim A.diagram.normalized
    (short A hr h8) A.rootDeep A.deep (ten A h18) h8 hab hd ha6

end
end DiskCovering.N28.Lower.B18.K8.EightDeepPair
