module

public import DiskCovering.N29.Lower.B16.Leaf.SurgeryLedger
public import DiskCovering.N29.Lower.B16.FourLeafBranch

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf (SmallFan)
open Residual.Bridge.Receiver.BridgeLeaf (rest sideFaces)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1}

inductive Boundary (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) [NeZero P.size] : Prop where
  | leaf (hn : n=29) (hq : Q.card=12) (k : P.size=10 ∨ P.size=11) (x y : Fin n) (shape : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.Attached D Q x y)
      (clear : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Clear D) (fan : ∃ E : SmallFan D Q hb P x y,Ledger E)
  | ear (full : Q=Finset.univ \ positiveOwners d) (hq : Q.card=13) (k : P.size=10 ∨ P.size=11)
      (i : Slot) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (tally : (B15.Classification.FifteenOuter.row D 1).card≤11)
  | ring (full : Q=Finset.univ \ positiveOwners d) (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
      (counts : n=29 ∧ Q.card=13) {v o : Fin P.size→Fin n}
      (stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
      (A : Full D Q v o) (paid : Measured A) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (first : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.Misses W) (angles : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.Observed W)

theorem at_boundary [NeZero P.size] (M : CappedMinimum 29 n r d) (A : Autonomous d m r D.labels Q)
    (cap : r≤(Root.cap:ℝ)) (bound : DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf.Boundary D hb P) : Boundary D hb P := by
  cases bound with
  | leaf n29 q12 k x y sh clear fan =>
    obtain ⟨E⟩:=fan
    have w := (Finset.mem_sdiff.mp (sh.1.symm ▸ Finset.mem_singleton_self x : x∈rest (positiveOwners d) Q)).2
    have xo : x∉positiveOwners d := fun h=>w (Finset.mem_union_right _ h)
    have yo : y∉positiveOwners d := Finset.disjoint_left.mp A.nonowners sh.2.1
    have xy : x≠y := fun e=>w (Finset.mem_union_left _ (e.symm ▸ sh.2.1))
    exact .leaf n29 q12 k x y sh clear ⟨E,ledger M cap E xo yo xy⟩
  | ear full q13 k i one tally => exact .ear full q13 k i one tally
  | ring f none n st a b w pay angles => exact .ring f none n st a b w pay angles
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
