module

public import DiskCovering.N29.Lower.B16.Leaf.PriceFirst
public import DiskCovering.N29.Lower.B16.Leaf.Port
meta import DiskCovering.N29.Lower.B16.Leaf.PriceFirst
meta import DiskCovering.N29.Lower.B16.Leaf.Port

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim diskEdges ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open scoped Classical
noncomputable section

set_option maxRecDepth 100000 in
private theorem ordinary_rest : ∀ i : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.Id,i≠0 → 0≤DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i → ordinaryCheck i=true := by native_decide
set_option maxRecDepth 100000 in
private theorem marked_rest : ∀ (a : Fin 16) (p : Fin 3),¬(a=0 ∧ p=0) → markedCheck a p=true := by native_decide
private theorem find_mark : ∀ i : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.Id,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i<0 → ∃ a : Fin 16,markedSources.get a=i := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {x y : Fin n} {v o : Fin 9→Fin n}

/-- Every original bridge-leaf address is paid on the physical diagram.
The sixteen core prices have their source ordering reconstructed for the
actual one of three possible marked sectors. -/
theorem no_leaf (S : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.Sourced D x y v) (T : DiskCovering.N29.Lower.B16.Classification.SixteenCore.Runs D Q v)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : False := by
  by_cases ordinary : 0≤DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag S.idx
  · apply plain_exclude S.idx S.geometry _ hc.1 hu
    by_cases head : S.idx=0
    · simpa only [head] using first_plain
    · exact ordinary_rest S.idx head ordinary
  · obtain ⟨a,eq⟩ := find_mark S.idx (lt_of_not_ge ordinary)
    obtain ⟨p,U,tri⟩ := original_port S T L
    apply marked_exclude S a eq U p tri hc hu
    by_cases first : a=0 ∧ p=0
    · simpa only [first.1,first.2] using first_marked.2
    · exact marked_rest a p first
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee
