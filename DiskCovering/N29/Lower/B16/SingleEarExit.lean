module

public import DiskCovering.N29.Lower.B16.SingleEarMatrixExit

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OwnerAnnulus OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1}

theorem at_most_eleven (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (B : Account D hb P) {i : Slot} (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) : (row D 1).card≤11 := by
  by_contra! many
  obtain ⟨R,h⟩:=B.single_ear i one
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  exact (Matrix.lower M coarse cap one R T pos).not_ge (h T pos (by omega))

inductive Boundary (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) [NeZero P.size] : Prop where
  | leaf (hn : n=29) (hq : Q.card=12) (k : P.size=10 ∨ P.size=11) (x y : Fin n) (shape : OwnerAnnulus.Sixteen.Cut.Attached D Q x y)
      (clear : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Clear D) (rows : ∃ Z : Leaf.Classification.SixteenLeaf.OuterRows D Q hb P x,Z.y=y)
  | ear (full : Q=Finset.univ \ positiveOwners d) (hq : Q.card=13) (k : P.size=10 ∨ P.size=11)
      (i : Slot) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (tally : (row D 1).card≤11)
  | ring (full : Q=Finset.univ \ positiveOwners d) (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
      (counts : n=29 ∧ Q.card=13) {v o : Fin P.size→Fin n}
      (stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
      (A : Full D Q v o) (paid : Measured A) (W : OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (first : OwnerAnnulus.Sixteen.Wide.Shift.Misses W) (angles : OwnerAnnulus.Sixteen.Wide.Arcs.Observed W)

theorem at_boundary [NeZero P.size] (M : CappedMinimum 29 n r d) (hn : n=29) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (lo : 10≤P.size) (O : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Boundary D hb P) (B : Account D hb P) : Boundary D hb P := by
  cases O with
  | leaf n29 q12 k x y leaf extra =>
    rcases extra with ⟨clear,rows⟩|⟨i,one⟩
    · exact .leaf n29 q12 k x y leaf clear rows
    · have need:=B.bridge_count x y leaf k
      have paid:=at_most_eleven M coarse cap B one
      omega
  | ear full count i one =>
    have paid:=at_most_eleven M coarse cap B one
    have lower:=B.shell_count
    exact .ear full (by omega) (by omega) i one paid
  | ring f none n st a b w pay angles => exact .ring f none n st a b w pay angles
end
end DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar
