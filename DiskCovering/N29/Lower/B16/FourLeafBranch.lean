module

public import DiskCovering.N29.Lower.B16.FourLeafSmall
public import DiskCovering.N29.Lower.B16.SingleEarExit

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OwnerAnnulus OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open Leaf.Classification.SixteenLeaf (OuterRows ownerSlots window finish innerPairs)
open Residual.Bridge.Receiver.BridgeLeaf (rest sideFaces)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1}

theorem from_rows (M : CappedMinimum 29 n r d) (A : Autonomous d m r D.labels Q) (hn : n≤29)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) {x y : Fin n} (shape : OwnerAnnulus.Sixteen.Cut.Attached D Q x y)
    (clear : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Clear D) (Z : OuterRows D Q hb P x) (parent : Z.y=y) : Nonempty (SmallFan D Q hb P x y) :=
  from_chordless M A hn coarse cap shape clear.1 Z parent

inductive Boundary (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) [NeZero P.size] : Prop where
  | leaf (hn : n=29) (hq : Q.card=12) (k : P.size=10 ∨ P.size=11) (x y : Fin n) (shape : OwnerAnnulus.Sixteen.Cut.Attached D Q x y)
      (clear : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Clear D) (fan : Nonempty (SmallFan D Q hb P x y))
  | ear (full : Q=Finset.univ \ positiveOwners d) (hq : Q.card=13) (k : P.size=10 ∨ P.size=11)
      (i : Slot) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (tally : (B15.Classification.FifteenOuter.row D 1).card≤11)
  | ring (full : Q=Finset.univ \ positiveOwners d) (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
      (counts : n=29 ∧ Q.card=13) {v o : Fin P.size→Fin n}
      (stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
      (A : Full D Q v o) (paid : Measured A) (W : OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (first : OwnerAnnulus.Sixteen.Wide.Shift.Misses W) (angles : OwnerAnnulus.Sixteen.Wide.Arcs.Observed W)

theorem at_boundary [NeZero P.size] (M : CappedMinimum 29 n r d) (A : Autonomous d m r D.labels Q) (hn : n≤29)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (B : DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Boundary D hb P) : Boundary D hb P := by
  cases B with
  | leaf n29 q12 k x y shape clear rows =>
    obtain ⟨Z,matchY⟩:=rows
    exact .leaf n29 q12 k x y shape clear (from_rows M A hn coarse cap shape clear Z matchY)
  | ear full q13 k i one tally => exact .ear full q13 k i one tally
  | ring f none n st a b w pay angles => exact .ring f none n st a b w pay angles
end
end DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf
