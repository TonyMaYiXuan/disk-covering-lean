module

public import DiskCovering.N26.Lower.B16.K9.Radial.SharedLedger
public import DiskCovering.N26.Lower.B16.K9.Radial.SharedData
public import DiskCovering.N26.Lower.B16.K9.Radial.Original

@[expose] public section

namespace DiskCovering.N26.Residual.B16NineRadial

open Classification Classification.ActualCentral _root_.DiskCovering.N26.Residual.Star
open CentralBarrier TwoLayerBoundaryCount InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section

theorem shared_original {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (cap : R≤workingUpper) (C : (atCap D cap).ActualAngularCycle)
    (hm : D.m=26) (hb : D.B=16) (s9 : A.rim.size=9) (five : (neighbors D.center A.root.val).card≤5)
    (eight : (used (ownerLabel C)).card=8) (mid : Fin C.cycle.length) (o : Fin D.B)
    (left : ownerLabel C ((finRotate _).symm mid)=o) (right : ownerLabel C mid=o)
    (farL : nearFlag C A.root.val ((finRotate _).symm mid)=false) (farR : nearFlag C A.root.val (finRotate _ mid)=false) : False := by
  obtain ⟨nine,single,wall⟩ := actual_sites D A cap C hm hb s9
  have upper := deep_radius D cap single
  have eq : (B16Ring.AttachmentCosts.edge:ℝ)=5-1/workingUpper := by
    norm_num [B16Ring.AttachmentCosts.edge,Star.Envelope.Q,workingUpper]
  rw [←eq] at upper
  obtain ⟨j,hx⟩ := SharedData.slice (length_nonneg _) upper
  exact shared_excludes C (SharedData.row j) (SharedData.accepted j) nine hb single wall five eight
    mid o left right farL farR hx

/-- The two outer-end flags and the repeated support are read from the same
nine-shell enumeration as the central faces, in the original orientation. -/
theorem shared_chart {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (cap : R≤workingUpper) (hm : D.m=26) (hb : D.B=16) (s9 : A.rim.size=9)
    (ten : (CentralRootBlock.originalBlock A.root).card=10)
    (full : CentralRootBlock.originalBlock A.root=interiorSites D.center)
    (mid : B16Nine.Shell)
    (five : (B16Nine.TwoEars.spokeIndices (B16Nine.neighborMask (B16Nine.actualFaces A s9))).card≤5)
    (eight : (Finset.univ.image (B16Nine.position A s9 hb)).card=8)
    (same : B16Nine.position A s9 hb mid=B16Nine.position A s9 hb (finRotate 9 mid))
    (left : (B16Nine.neighborMask (B16Nine.actualFaces A s9)).val.testBit ((finRotate 9).symm mid).val=false)
    (right : (B16Nine.neighborMask (B16Nine.actualFaces A s9)).val.testBit (finRotate 9 mid).val=false) : False := by
  obtain ⟨C⟩ := original_cycle D cap
  obtain ⟨e,corr⟩ := B16Ring.rim_equiv_labels D A hb cap hm C
  let B := (finCongr s9.symm).trans e.symm
  have atRim (j : B16Nine.Shell) : e (B j)=Fin.cast s9.symm j := by simp [B]
  have sites (j : B16Nine.Shell) : A.rim.vertex (Fin.cast s9.symm j)=C.cycle.vertex (B j) :=
    (atRim j) ▸ (corr (B j)).1
  have rotate (j : B16Nine.Shell) : Fin.cast s9.symm (finRotate 9 j)=
      finRotate A.rim.size (Fin.cast s9.symm j) := FiniteCyclicRecurrence.finCongr_rotate s9.symm j
  have next (j : B16Nine.Shell) : B (finRotate 9 j)=finRotate C.cycle.length (B j) := by
    apply C.cycle.vertex_injective
    rw [←sites,←(corr (B j)).2.1,atRim,rotate]
  have prev (j : B16Nine.Shell) : B ((finRotate 9).symm j)=(finRotate C.cycle.length).symm (B j) := by
    apply (finRotate _).injective
    rw [←next,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have owner (j : B16Nine.Shell) : B16Nine.pinMap A s9 hb (B16Nine.position A s9 hb (finRotate 9 j))=
      ownerLabel C (B j) := by
    rw [B16Nine.position,Equiv.apply_symm_apply]
    change A.supportOwner ((finRotate A.rim.size).symm (Fin.cast s9.symm (finRotate 9 j)))=_
    rw [rotate,Equiv.symm_apply_apply,←atRim]
    exact (corr (B j)).2.2
  have bound := congrArg (B16Nine.pinMap A s9 hb) same
  have before := owner ((finRotate 9).symm mid)
  rw [Equiv.apply_symm_apply] at before
  rw [before,owner mid,prev] at bound
  have far (j : B16Nine.Shell) (off : (B16Nine.neighborMask (B16Nine.actualFaces A s9)).val.testBit j.val=false) :
      nearFlag C A.root.val (B j)=false := by
    apply decide_eq_false
    intro h
    change C.cycle.vertex (B j)∈neighbors D.center A.root.val at h
    rw [←sites] at h
    have yes : (B16Nine.neighborMask (B16Nine.actualFaces A s9)).val.testBit j.val=true :=
      (B16Nine.physical_spoke A s9 ten j).mpr (mem_neighbors.mp h)
    exact Bool.noConfusion (off.symm.trans yes)
  rw [B16Nine.TwoEars.actual_degree A s9 ten full] at five
  rw [support_card D A cap C hm hb s9] at eight
  apply shared_original D A cap C hm hb s9 five eight (B mid) (ownerLabel C (B mid)) bound rfl
  · simpa only [prev] using far _ left
  · simpa only [next] using far _ right

end
end DiskCovering.N26.Residual.B16NineRadial
