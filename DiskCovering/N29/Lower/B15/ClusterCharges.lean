module

public import DiskCovering.N29.Lower.Classification.OriginalScaledFaceArea
public import DiskCovering.N29.Lower.Classification.AnnularPriceData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.Classification.AnnularPrice (clusterRate)
open DiskCovering.N29.Lower.Classification (Orientation PhysicalDiagram Rim ShellPatch positiveOwners)

open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def pay (a : Orientation D.labels) (f : Finset (Fin n)) := area a d f-(clusterRate:ℝ)*ownerAngle d f

variable (P : ShellPatch (positiveOwners d) Q D.labels.1)

def outerFace (i : Fin P.size) : Finset (Fin n) :=
  {P.vertices i,P.vertices (finRotate P.size i),P.supporter i}

def slots (f : Finset (Fin n)) := Finset.univ.filter (fun i : Fin P.size => P.inside i=f)

end
end DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster
