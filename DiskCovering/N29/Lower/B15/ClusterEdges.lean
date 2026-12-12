module

public import DiskCovering.N29.Lower.B15.ClusterCharges
public import DiskCovering.N29.Lower.B15.ClusterProbe
public import DiskCovering.N29.Lower.B15.ClusterFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.FifteenOuter DiskCovering.N29.Lower.B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

variable (P : ShellPatch (positiveOwners d) Q D.labels.1)

theorem row_one (A : Autonomous d mark r D.labels Q) (i : Fin P.size) : outerFace P i∈row D 1 :=
  Finset.mem_filter.mpr ⟨P.outside i,by rw [(outer_clip P A i).2,Finset.card_singleton]⟩
end
end DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster
