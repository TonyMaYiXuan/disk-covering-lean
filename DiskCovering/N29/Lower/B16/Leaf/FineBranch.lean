module

public import DiskCovering.N29.Lower.B16.Leaf.FineExit
public import DiskCovering.N29.Lower.B16.Leaf.MarketBranch

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf (SmallFan)
open Residual.Bridge.Receiver.BridgeLeaf (rest sideFaces)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1}

inductive FullBoundary (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) [NeZero P.size] : Prop where
  | ear (full : Q=Finset.univ \ positiveOwners d) (hq : Q.card=13) (k : P.size=10 ∨ P.size=11)
      (i : Slot) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (tally : (B15.Classification.FifteenOuter.row D 1).card≤11)
  | ring (full : Q=Finset.univ \ positiveOwners d) (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
      (counts : n=29 ∧ Q.card=13) {v o : Fin P.size→Fin n}
      (stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
      (A : Full D Q v o) (paid : Measured A) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (first : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.Misses W) (angles : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.Observed W)

theorem complete_block [NeZero P.size] (bound : FullBoundary D hb P) :
    Q=Finset.univ \ positiveOwners d ∧ Q.card=13 := by
  cases bound with
  | ear full q13 _ _ _ _=>exact ⟨full,q13⟩
  | ring full _ size _ _ _ _ _ _=>exact ⟨full,size.2⟩

theorem full_boundary [NeZero P.size] (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (bound : TwoTenBoundary D hb P) : FullBoundary D hb P := by
  cases bound with
  | leaf n29 q12 ten x y sh clear fan =>
    obtain ⟨E,two,G,S,C,bill⟩:=fan
    exact (Fine.exclude M coarse cap E G S bill two ten).elim
  | ear full q13 k i one tally => exact .ear full q13 k i one tally
  | ring f none n st a b w pay angles => exact .ring f none n st a b w pay angles
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
