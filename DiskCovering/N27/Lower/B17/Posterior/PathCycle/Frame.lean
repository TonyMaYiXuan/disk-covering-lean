module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Arc
meta import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Arc
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Bundle00
meta import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Bundle00

@[expose] public section

namespace DiskCovering.N27.Lower.B17.Posterior.PathCycle
open DiskCovering.N27.Root (upperRadius)

open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual Residual.CompetitorGeometry Residual.PhaseClosure.SourceGraphTransport
open Residual.PhaseClosure Residual.SourcePathDomain Residual.PathDomain DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance

private theorem sqDist_flip (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

def metricFacts (mask : Nat) (r : ℝ) (turn : Fin 17 → ℝ) (c : Fin 27 → Point) : Prop :=
  (0≤r ∧ r≤upperRadius) ∧ Residual.SourcePathDomain.Cyclic.Domain turn ∧
    (∀ a v, endpoint a v → xx (unitPoint (2*Real.pi*turn a)) (c v) ≤ r) ∧
    ∀ v w, Residual.PhaseClosure.GraphBitset.edge mask v w=true → xx (c v) (c w) ≤ 2*r

theorem frame_facts {R : ℝ} (C : ActualCompetitor R) (hcount : C.ownerCycle.count=17)
    {m : ℕ} (actual : Target 17 m) (outer : Fin 17) (ro : Bool) (mask : Nat)
    (rel : Residual.PhaseClosure.FrameGraphTransport.Relabel (Residual.PhaseClosure.FiniteExitBank.target 16 mask) actual outer ro)
    (I : Realization C hcount actual) :
    ∃ (turn : Fin 17 → ℝ) (c : Fin 27 → Point), metricFacts mask C.coveringRadius turn c := by
  let F := Residual.PhaseClosure.FrameGraphTransport.Relabel.composedFrame outer (0:Fin 17) ro false
  have fc : F.check=true := Residual.PhaseClosure.OwnerFrames.frame_checked (Or.inr rfl) _ _
  let base := Residual.CompetitorGeometry.FramedIncidence.base C hcount F
  let turn := Residual.SourcePhysical.turns (Residual.CompetitorGeometry.FramedIncidence.coordinates C hcount F)
  let c := fun v => Residual.PhaseFrame.transformPoint F base (C.centers (I.site (rel.label v)))
  refine ⟨turn,c,⟨C.radius_nonneg,C.below_upper.le⟩,Residual.CompetitorGeometry.FramedIncidence.normalizedDomain fc,?_,?_⟩
  · intro a v incident
    have identity : (Residual.PhaseClosure.OwnerFrames.frame (0:Fin 17) false).anchor a=a :=
      (by native_decide : ∀ i : Fin 17, (Residual.PhaseClosure.OwnerFrames.frame (0:Fin 17) false).anchor i=i) a
    have walk (j : Fin 17) (hj : j=a ∨ j=Residual.SourcePathDomain.Cyclic.next a) :
        rel.label (owner j)=actual.owner (F.anchor a) ∨ rel.label (owner j)=actual.owner (Residual.SourcePathDomain.Cyclic.next (F.anchor a)) :=
      rel.owner_endpoint (Or.inr rfl) 0 false a j (by simpa only [identity] using hj)
    have choice : rel.label v=actual.owner (F.anchor a) ∨ rel.label v=actual.owner (Residual.SourcePathDomain.Cyclic.next (F.anchor a)) := by
      rcases incident with rfl | rfl
      · exact walk _ (Or.inl rfl)
      · exact walk _ (Or.inr rfl)
    have hx : Residual.PhaseFrame.transformPoint F base (anchor C hcount (F.anchor a)) =
        unitPoint (2*Real.pi*turn a) := by
      rw [anchor_eq_turn]
      change Residual.PhaseFrame.transformPoint F base
        (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (Residual.CompetitorGeometry.FramedIncidence.actualTurn C hcount (F.anchor a))) = _
      rw [← Residual.PhaseFrame.unitPoint_turn]
      simpa only [turn,Residual.CompetitorGeometry.FramedIncidence.coordinates,Residual.PhaseFrame.turns_coordinates,base,Residual.CompetitorGeometry.FramedIncidence.base] using
        Residual.PhaseFrame.transform_anchor (Residual.CompetitorGeometry.FramedIncidence.dimension_pos C hcount) F fc (Residual.CompetitorGeometry.FramedIncidence.actualTurn C hcount) a
    apply xx_bound C.radius_nonneg
    rw [← hx]
    change sqDist (Residual.PhaseFrame.transformPoint F base _)
      (Residual.PhaseFrame.transformPoint F base (C.centers (I.site (rel.label v)))) ≤ _
    rw [Residual.PhaseFrame.transform_sqDist]
    rcases choice with h | h
    · rw [h,I.owner_eq]
      exact (anchor_rods C hcount _).1
    · rw [h,I.owner_eq]
      exact (anchor_rods C hcount _).2
  · intro a b hab
    have ab : a ≠ b := of_decide_eq_true (Bool.and_eq_true_iff.mp hab).1
    have hq : (Recipe.pair (rel.label a) (rel.label b)).Valid actual :=
      ⟨fun h => ab (rel.injective h),rel.edge a b hab⟩
    have ha := (Recipe.pair (rel.label a) (rel.label b)).physicalPoint_rods I hq (Or.inl rfl)
    have hb := (Recipe.pair (rel.label a) (rel.label b)).physicalPoint_rods I hq (Or.inr rfl)
    apply xx_bound (by linarith [C.radius_nonneg])
    change sqDist (Residual.PhaseFrame.transformPoint F base _) (Residual.PhaseFrame.transformPoint F base _) ≤ _
    rw [Residual.PhaseFrame.transform_sqDist]
    have hp : sqDist (C.centers (I.site (rel.label a))) (C.centers (I.site (rel.label b))) ≤ 4*C.coveringRadius^2 := by
      apply DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
      · rw [sqDist_flip]
        exact ha
      · rw [sqDist_flip]
        exact hb
    nlinarith

end DiskCovering.N27.Lower.B17.Posterior.PathCycle
