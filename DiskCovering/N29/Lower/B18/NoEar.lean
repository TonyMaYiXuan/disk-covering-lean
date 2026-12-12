module

public import DiskCovering.N29.Lower.B18.BlendFull
public import DiskCovering.N29.Lower.B18.ThreeExit

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open scoped Classical
noncomputable section

/-- Any original earless nine-shell diagram surviving with two deep sites
has an actual adjacent repeated outer owner. The three possible unordered
fan splits use their own physical sources on this same diagram. -/
theorem repeat_of_no_ear {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (inside : Marked.InnerThirds D.labels.1 Q v)
    {x y : Fin n} (xy : x≠y) (pair : Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1={x,y})
    (dd : y∈neighbors D.labels.1 x) (fans : FanCounts D Q x y)
    (dds : ((onBlock D.labels.1 Q).filter (fun f => x∈f ∧ y∈f)).card=2)
    (noEar : ((onBlock D.labels.1 Q).filter (fun f => f⊆DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)).card=0) :
    ∃ i,o i=o (finRotate 9 i) := by
  by_contra! distinct
  let F := onBlock D.labels.1 Q
  let S := DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1
  have small {x y : Fin n} (xy : x≠y) (pair : Q \ S={x,y}) (dd : y∈neighbors D.labels.1 x)
      (fans : FanCounts D Q x y) (dds : (F.filter (fun f => x∈f ∧ y∈f)).card=2)
      (upper : (starOnly F x y).card≤4) : False := by
    have choices : (starOnly F x y).card=2 ∨ (starOnly F x y).card=3 ∨ (starOnly F x y).card=4 := by
      have base : 2≤(starOnly F x y).card := fans.1
      omega
    rcases choices with two|three|four
    · exact exclude_two_fan_distinct D L W hu hb P G inside xy pair dd fans dds noEar two distinct
    · exact Three.exclude D L W hu hb P G inside xy pair dd fans dds noEar three distinct
    · exact Blend.Bank.exclude D L W hu hb P G (Blend.First.original_cut D L W hu hb P G inside xy pair dd fans dds)
        noEar four distinct
  have total : (starOnly F x y).card+(starOnly F y x).card=9 := by
    have all := fans.2.2.2.2
    change (starOnly F x y).card+(starOnly F y x).card+(F.filter (fun f => f⊆S)).card=9 at all
    rw [noEar,add_zero] at all
    exact all
  by_cases low : (starOnly F x y).card≤4
  · exact small xy pair dd fans dds low
  · exact small xy.symm (pair.trans (Finset.pair_comm x y)) (neighbor_symm dd) (swapped_fan fans)
      (by simpa only [and_comm] using dds) (by omega)

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen
