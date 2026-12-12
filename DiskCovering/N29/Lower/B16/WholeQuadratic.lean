module

public import DiskCovering.N29.Lower.B16.WholeSource
public import DiskCovering.N29.Lower.B16.WholeShapes
meta import DiskCovering.N29.Lower.B16.WholeSource
meta import DiskCovering.N29.Lower.B16.WholeShapes

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.Rows
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.OwnerAnnulus OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide Leaf.Classification.SixteenLeaf.Trace.RunBook
theorem equivalent (i:Fin 4) : core (model i)=shapeSet i:=rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem quadratic : ∀ i:Fin 4,i≠2→Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.checked (net (model i))=true:=by native_decide
theorem last {n k:ℕ} [NeZero k] {d:Fin n→Point} {mark:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d mark r}
    {Q:Finset (Fin n)} {hb:(positiveOwners d).card=16} {v o:Fin k→Fin n} (P:ShellPatch (positiveOwners d) Q D.labels.1)
    (A:Autonomous d mark r D.labels Q) (M:CappedMinimum 29 n r d) (hu:r≤(Root.cap:ℝ)) (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    (ten:P.size=10) (q:Q.card=13) (D3:Three D Q) (R:Full D Q v o) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (size:k=10)
    (six:∀ i∈Q,(neighbors D.labels.1 i).card=6) (force:∀ j,W.g j+centralStar D Q (v (W.perm j))=4) :
    Realizes (model 2) W size Q := by
  obtain ⟨i,f,a,L,sh,cover⟩:=templates_original P A B ten q D3 R W size six
  rw [←equivalent] at cover
  have live:Realizes (model i) W size Q:=⟨f,a,L,sh,cover⟩
  by_cases id:i=2
  · exact id ▸ live
  · exact (exclude (model i) (divided_all i) (quadratic i id) M hu W size force live).elim
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.Rows
