module

public import DiskCovering.N29.Lower.B16.DeepNeighborTax

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped Classical BigOperators
noncomputable section
variable {n:ℕ} {r:ℝ} {d:Fin n→Point} {mark:Fin n→Rim} {D:PhysicalDiagram d mark r} {Q:Finset (Fin n)}
def StarFees (D:PhysicalDiagram d mark r) (Q:Finset (Fin n)):Prop:=
  ∀ x∈deep D Q,((neighbors D.labels.1 x).card=5 → Four.Loss D D.labels.1 (333/1000)) ∧
    ∀ y∈deep D Q,y∈neighbors D.labels.1 x →
      ((neighbors D.labels.1 x).card=4 → Four.Loss D (onBlock D.labels.1 Q) (149/100)) ∧
      ((neighbors D.labels.1 x).card=5 → Four.Loss D (onBlock D.labels.1 Q) (333/1000))
theorem star_fees (P:ShellPatch (positiveOwners d) Q D.labels.1) (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    (M:CappedMinimum 29 n r d) (A:Autonomous d mark r D.labels Q) (hc:7≤(onBlock D.labels.1 Q).card) : StarFees D Q:=by
  intro x mx
  have whole:=hc.trans (Finset.card_le_card (Finset.filter_subset _ _) : (onBlock D.labels.1 Q).card≤D.labels.1.card)
  exact ⟨fun eq=>Five.full M A mx eq whole,fun _ my adj=>⟨fun eq=>Four.central P B M A mx eq my adj,
    fun eq=>Five.central P B M A mx eq hc my adj⟩⟩
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore
