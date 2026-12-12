module

public import DiskCovering.N29.Lower.B15.Four.PhysicalDirectory

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (AreaBounds Reading area)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index route)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def Selected (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : S→Fin n) :=
  ∃ E : Source D Q v,
    (∃ i∈old,Tariff.Mask.Book.originalId i=E.id ∧ ∃ B : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Reading i D Q,
      B.site=E.physical ∧ ∀ j,B.price (B.site (deepId j))=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.weight i j) ∨
    (∃ i∈additional,Tariff.Mask.Book.supplementaryId i=E.id ∧
      ∃ B : Index.Domain.Witness.Supplemental i D Q,B.site=E.physical)

/-- Construct a single selected row from the original ten-shell geometry.
The bound on the central area and the shell cone sums refer to the same
positive covering. The source recipe and directory row are both outputs. -/
theorem from_disk (M : CappedMinimum 29 n r d) (W : CountWindow d r) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (hb : (positiveOwners d).card=15) (q14 : Q.card=14) (lo : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (P : ShellPatch (positiveOwners d) Q D.labels.1) {v o : Fin P.size→Fin n} {a : Lifts P.size}
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (turns : DiskCovering.N29.Lower.B15.Classification.FifteenTurns.Forward a) (cone : P.size=10 → ∀ y∈positiveOwners d,
      (∑ i∈Finset.univ.filter (fun i=>o i=y),(a i).val/2)≤DiskCovering.N29.Lower.B15.Classification.FifteenTurns.cone d y)
    (area : AreaBounds D Q v) (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (size : P.size=10) : Selected D Q (fun i:S=>v (finCongr size.symm i)):=by
  have chord:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord.original M W cap hb L G turns cone
  have trim:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.original A P rfl L chord
  have linked:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.original_deep A hn hb q14 L chord trim
  have shape:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.original A P rfl q14 L chord trim linked
  have drawn:=original_drawing A P rfl q14 L trim shape
  have paths:=original_paths A P rfl q14 L trim drawn (by omega)
  have closed:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.original paths
  obtain ⟨Z⟩:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.named_original q14 L (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.original_recipe closed) size
  have ears:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.ThreeEars.original M L trim area
  have ok:=Index.Domain.of_original_disk A hn hb q14 P rfl trim ears size Z
  have feasible:=Tariff.Mask.survivors P A M lo cap hn hb q14 size noOOO
  obtain ⟨E⟩:=route Z ok (Tariff.Mask.Book.survivors feasible)
  exact ⟨E,E.chosen⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory
