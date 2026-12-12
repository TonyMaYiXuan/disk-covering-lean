module

public import DiskCovering.N29.Lower.Classification.FiveLinkPairs
public import DiskCovering.N29.Lower.B16.Block

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.FiveLink
open DiskCovering.N29.Lower.Classification.FiveLink (Opposite Ordered different_opposites opposite_exists ordered starFace two_internal)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- All seven faces are on the same filled disk. The two marked opposite
faces are outside the entire star and different from one another. -/
structure Patch (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (z : Fin n) where
  order : Ordered D.labels.1 z
  first : Fin 5
  second : Fin 5
  distinct : first≠second
  left : Finset (Fin n)
  right : Finset (Fin n)
  left_face : Opposite (Q:=Q) order first left
  right_face : Opposite (Q:=Q) order second right
  unequal : left≠right
  star : ∀ i,starFace order i∈onBlock D.labels.1 Q

theorem original_patch (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card≤18)
    {P : ShellPatch (positiveOwners d) Q D.labels.1} (block : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    {v o : Fin 9→Fin n} {α : Lifts 9}
    (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v α) (inc : B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v)
    {z : Fin n} (hz : z∈B15.Classification.FifteenOuter.deep D Q) (deg : (neighbors D.labels.1 z).card=5) :
    Nonempty (Patch D Q z) := by
  have whole (f) (hf : f∈D.labels.1) (zm : z∈f) : f⊆Q := block.incident_in A hz hf zm
  obtain ⟨J⟩ := ordered D (Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp hz).1) deg
  obtain ⟨i,j,ne,ei,ej⟩ := two_internal J M W hu hb L G
  obtain ⟨g,hg⟩ := opposite_exists J inc whole i ei
  obtain ⟨h,hh⟩ := opposite_exists J inc whole j ej
  exact ⟨⟨J,i,j,ne,g,h,hg,hh,different_opposites J ne hg hh,fun k =>
    Finset.mem_filter.mpr ⟨J.face k,whole _ (J.face k) (Finset.mem_insert_self _ _)⟩⟩⟩

end
end DiskCovering.N29.Lower.B16.Classification.FiveLink
