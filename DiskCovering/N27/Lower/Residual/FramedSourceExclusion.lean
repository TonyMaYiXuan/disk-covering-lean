module

public import DiskCovering.N27.Lower.Residual.ActualAugmentation

@[expose] public section

/-! A single continuous consumer for all angular frames and all actual
clique augmentations. Source modules prove `CyclicAugmentedExclusion` from
their full-domain checker and original path rows. The actual geometric
consumer derives every supplied premise from one framed common-cell map. -/
namespace DiskCovering.N27.Residual

open Classification CompetitorGeometry SourcePathDomain PathDomain RelativeBoundaryAngle

def CyclicAugmentedExclusion (n : ℕ) (data augmentation : Data) : Prop :=
  ∀ {actualCount : ℕ} (centers : Fin actualCount → Point)
    (source aux : Placement actualCount) (radius : ℝ),
    0≤radius → radius≤upperRadius →
    source.Premises data centers radius → aux.Premises augmentation centers radius →
    ∀ x : PhaseLeaf.RVec n, Cyclic.Domain (SourcePhysical.turns x) →
      (∀ i : Fin (n+1), source.anchors i.val=
        unitPoint (2*Real.pi*SourcePhysical.turns x i)) →
      (∀ i : Fin (n+1), aux.anchors i.val=
        unitPoint (2*Real.pi*SourcePhysical.turns x i)) → False

noncomputable section

/-- No source-angle or augmented-path assumption remains: they follow from
the original cover, the checked finite source map, and the SAME finite frame
used to transport its actual anchor indices. -/
theorem excluded_of_framed_augmentation {n : ℕ} {data augmentation : Data}
    (transport : ActualAugmentation.Certificate data augmentation)
    (checkedTransport : transport.check=true)
    (exclude : CyclicAugmentedExclusion n data augmentation)
    {R : ℝ} (C : ActualCompetitor R) (hcount : C.ownerCycle.count=n+1)
    (frame : Exact.CyclicAngleTransport.Data (n+1)) (checkedFrame : frame.check=true)
    (I : FramedIncidence C hcount data frame) : False := by
  let originalAux := transport.placementCells I.toCellIncidence
  let aux := PhaseFrame.transformPlacement frame
    (FramedIncidence.base C hcount frame) originalAux
  have haux : aux.Premises augmentation (FramedIncidence.centers C hcount frame)
      C.coveringRadius :=
    PhaseFrame.premises frame (FramedIncidence.base C hcount frame) originalAux C.centers
      C.coveringRadius augmentation (transport.check_sound_cells checkedTransport I.toCellIncidence)
  have hanchors : ∀ i : Fin (n+1), aux.anchors i.val=
      unitPoint (2*Real.pi*SourcePhysical.turns (FramedIncidence.coordinates C hcount frame) i) := by
    intro i
    exact I.normalizedAnchor checkedFrame i
  exact exclude (FramedIncidence.centers C hcount frame) I.normalizedPlacement aux
    C.coveringRadius C.radius_nonneg C.below_upper.le I.normalizedPremises haux
    (FramedIncidence.coordinates C hcount frame)
    (FramedIncidence.normalizedDomain (C:=C) (hcount:=hcount) checkedFrame)
    (I.normalizedAnchor checkedFrame) hanchors

end
end DiskCovering.N27.Residual
