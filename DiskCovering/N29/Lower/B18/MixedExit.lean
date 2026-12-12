module

public import DiskCovering.N29.Lower.B18.MixedNetwork
public import DiskCovering.N29.Lower.B18.MixedRoute

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow FaceSet PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open scoped BigOperators Classical
noncomputable section

def OrderedNetwork {n : ℕ} (d : Fin n→Point) (F : FaceSet n) (v o : Fin 9→Fin n) (x y : Fin n) : Prop :=
  let B := earStarts F v
  let k := (starOnly F x y).card
  ∃ sep : ∀ i∈duplicates o,slot i 1∉duplicates o,
    ∃ j∈live B,Selected B (duplicates o) j k ∧ Network ⟨duplicates o,sep⟩ d o (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.physicalLabels B j k)

theorem original_network {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a)
    (ear : EarPositions (onBlock D.labels.1 Q) (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) v)
    {x y : Fin n} (ord : DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.Addressed (onBlock D.labels.1 Q) v x y) (fans : FanCounts D Q x y) :
    OrderedNetwork d (onBlock D.labels.1 Q) v o x y := by
  have shape := actual_groups D L W hu P G
  obtain ⟨j,hj,faces,_,_,_⟩ := DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.placement D P ear ord fans
  refine ⟨shape.1,j,hj,select _ _ _ _ hj shape.2.1 shape.1,realize D L hu (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.labels v x y) o _ faces shape.1 ?_⟩
  have eq : (fun i => DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.labels v x y (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell i))=v := by
    funext i; simp [DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.labels,DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell,i.isLt]
  rw [eq]
  exact original D L W hu hb P G


end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed
