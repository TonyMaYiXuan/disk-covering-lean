module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Arc
meta import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Arc
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Core
meta import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Core

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle

open Classification Residual Residual.CompetitorGeometry Residual.SourceGraphTransport
open PhaseClosure SourcePathDomain PathDomain RelativeBoundaryAngle PolarChordDistance

private theorem sqDist_flip (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

def metricFacts (mask : Nat) (r : ℝ) (turn : Fin 17 → ℝ) (c : Fin 27 → Point) : Prop :=
  (0≤r ∧ r≤upperRadius) ∧ Cyclic.Domain turn ∧
    (∀ a v, endpoint a v → xx (unitPoint (2*Real.pi*turn a)) (c v) ≤ r) ∧
    ∀ v w, GraphBitset.edge mask v w=true → xx (c v) (c w) ≤ 2*r

theorem frame_facts {R : ℝ} (C : ActualCompetitor R) (hcount : C.ownerCycle.count=17)
    {m : ℕ} (actual : Target 17 m) (outer : Fin 17) (ro : Bool) (mask : Nat)
    (rel : FrameGraphTransport.Relabel (FiniteExitBank.target 16 mask) actual outer ro)
    (I : Realization C hcount actual) :
    ∃ (turn : Fin 17 → ℝ) (c : Fin 27 → Point), metricFacts mask C.coveringRadius turn c := by
  let F := FrameGraphTransport.Relabel.composedFrame outer (0:Fin 17) ro false
  have fc : F.check=true := OwnerFrames.frame_checked (Or.inr rfl) _ _
  let base := FramedIncidence.base C hcount F
  let turn := SourcePhysical.turns (FramedIncidence.coordinates C hcount F)
  let c := fun v => PhaseFrame.transformPoint F base (C.centers (I.site (rel.label v)))
  refine ⟨turn,c,⟨C.radius_nonneg,C.below_upper.le⟩,FramedIncidence.normalizedDomain fc,?_,?_⟩
  · intro a v incident
    have identity : (OwnerFrames.frame (0:Fin 17) false).anchor a=a :=
      (by native_decide : ∀ i : Fin 17, (OwnerFrames.frame (0:Fin 17) false).anchor i=i) a
    have walk (j : Fin 17) (hj : j=a ∨ j=Cyclic.next a) :
        rel.label (owner j)=actual.owner (F.anchor a) ∨ rel.label (owner j)=actual.owner (Cyclic.next (F.anchor a)) :=
      rel.owner_endpoint (Or.inr rfl) 0 false a j (by simpa only [identity] using hj)
    have choice : rel.label v=actual.owner (F.anchor a) ∨ rel.label v=actual.owner (Cyclic.next (F.anchor a)) := by
      rcases incident with rfl | rfl
      · exact walk _ (Or.inl rfl)
      · exact walk _ (Or.inr rfl)
    have hx : PhaseFrame.transformPoint F base (anchor C hcount (F.anchor a)) =
        unitPoint (2*Real.pi*turn a) := by
      rw [anchor_eq_turn]
      change PhaseFrame.transformPoint F base
        (UnitDiskVoronoi.boundaryPoint (FramedIncidence.actualTurn C hcount (F.anchor a))) = _
      rw [← PhaseFrame.unitPoint_turn]
      simpa only [turn,FramedIncidence.coordinates,PhaseFrame.turns_coordinates,base,FramedIncidence.base] using
        PhaseFrame.transform_anchor (FramedIncidence.dimension_pos C hcount) F fc (FramedIncidence.actualTurn C hcount) a
    apply xx_bound C.radius_nonneg
    rw [← hx]
    change sqDist (PhaseFrame.transformPoint F base _)
      (PhaseFrame.transformPoint F base (C.centers (I.site (rel.label v)))) ≤ _
    rw [PhaseFrame.transform_sqDist]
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
    change sqDist (PhaseFrame.transformPoint F base _) (PhaseFrame.transformPoint F base _) ≤ _
    rw [PhaseFrame.transform_sqDist]
    have hp : sqDist (C.centers (I.site (rel.label a))) (C.centers (I.site (rel.label b))) ≤ 4*C.coveringRadius^2 := by
      apply TwoDiskFiveCycle.same_disk_sqDist_le
      · rw [sqDist_flip]
        exact ha
      · rw [sqDist_flip]
        exact hb
    nlinarith

end DiskCovering.N27.Posterior.PathCycle
