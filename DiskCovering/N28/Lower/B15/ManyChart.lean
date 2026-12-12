module

public import DiskCovering.N28.Lower.B15.ManyNodes
public import DiskCovering.N28.Lower.Classification.ManyPatch

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ManyChart
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification Classification.ActualCentral B16.Classification.ActualCentral Classification.AnnularReading Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
abbrev Node := Classification.ManyPatch.Node 12
abbrev Tile := Classification.ManyPatch.Tile 12
abbrev sh {k : Nat} (i : Fin k) := Classification.ManyPatch.sh 12 i
abbrev shortSide := @Classification.ManyPatch.shortSide 12
abbrev shortFace := @Classification.ManyPatch.shortFace 12
abbrev ringEdge (k : Nat) [NeZero k] := @Classification.ManyPatch.ringEdge 12 k _
abbrev admissible := @Classification.ManyPatch.admissible 12
abbrev space (k : Nat) [NeZero k] := Classification.ManyPatch.space 12 k

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {k : Nat} [NeZero k] {rev : Bool} (S : Reading k A.rim.size rev)
abbrev FrameSites := Classification.ManyPatch.FrameSites 12 S

def chart (h15 : C.count=15) (hk : A.rim.size=k) (Q : originalBlock A.root=interiorSites d) : FrameSites S := by
  apply Classification.ManyPatch.chart S hk Q
  have hi := boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h15,←Q] at hi
  omega

variable (L : FrameSites S)
abbrev original_spans := Classification.ManyPatch.original_spans S L
abbrev represents := Classification.ManyPatch.represents S L
abbrev deepDegrees := Classification.ManyPatch.deepDegrees S L
omit [NeZero k] in
theorem count (_h15 : C.count=15) (hk : A.rim.size=k) (_Q : originalBlock A.root=interiorSites d) :
    L.T.patch.card=24-k := Classification.ManyPatch.count S L hk
end
end DiskCovering.N28.Lower.B15.ManyChart
