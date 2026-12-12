module

public import DiskCovering.N29.Lower.B16.Whole
public import DiskCovering.N29.Lower.B16.Whole3205R97Data
meta import DiskCovering.N29.Lower.B16.Whole
meta import DiskCovering.N29.Lower.B16.Whole3205R97Data

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.S3205R97
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide Leaf.Classification.SixteenLeaf.Trace.RunBook
def model : Catalog:=⟨runs.get,central,full,fees.get⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem covers : Covers model:=by native_decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem paid : Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.checked (net model)=true:=by native_decide
theorem original {n k:ℕ} [NeZero k] {r:ℝ} {d:Fin n→Point} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
    {v o:Fin k→Fin n} {hb:(positiveOwners d).card=16} {Q:Finset (Fin n)}
    (M:CappedMinimum 29 n r d) (hu:r≤(Root.cap:ℝ)) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (sz:k=10) : ¬Joint model W sz Q:=
  exclude_joint model covers (Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.exclude (net model) paid) M hu W sz
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.S3205R97
