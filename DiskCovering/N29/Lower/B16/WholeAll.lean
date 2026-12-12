module

public import DiskCovering.N29.Lower.B16.WholeCubicPrice
public import DiskCovering.N29.Lower.B16.WholeQuadratic

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.OwnerAnnulus OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide
theorem excludes_all_six {n k:ℕ} [NeZero k] {d:Fin n→Point} {mark:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d mark r}
    {Q:Finset (Fin n)} {hb:(positiveOwners d).card=16} {v o:Fin k→Fin n} (P:ShellPatch (positiveOwners d) Q D.labels.1)
    (A:Autonomous d mark r D.labels Q) (M:CappedMinimum 29 n r d) (hu:r≤(Root.cap:ℝ)) (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    (ten:P.size=10) (q:Q.card=13) (D3:Three D Q) (R:Full D Q v o) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (size:k=10)
    (six:∀ i∈Q,(neighbors D.labels.1 i).card=6) (force:∀ j,W.g j+centralStar D Q (v (W.perm j))=4) : False :=
  exclude_of_price (Rows.model 2) (Rows.divided_all 2) (Cubic.sound Cubic.row3208) M hu W size force
    (Rows.last P A M hu B ten q D3 R W size six force)
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole
