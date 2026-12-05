module

public import DiskCovering.N27.Lower.B15.Residual.Ordinary.CatalogExtra
public import DiskCovering.N27.Lower.Residual.CellIncidence
public import DiskCovering.N27.Lower.Candidate.CompetitorAngles
public import DiskCovering.Certificate.Interval.CyclicAngleTransport
public import DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual

@[expose] public section

/-! Every ordinary source is consumed on the very same actual placement.
The actual responsibility gaps supply the full closed radian domain. A
checked common cyclic frame transports those gaps and their anchor phase;
no independent angle assignment or extra continuous premise is requested.
-/
namespace DiskCovering.N27.Residual.OrdinaryActual
open Classification OrdinaryPhysical OrdinaryEnergy
open Exact.CyclicAngleTransport
open scoped BigOperators
noncomputable section

abbrev deficits := @GeneralOrdinaryActual.deficits 15

theorem deficits_domain {g : Fin 15 → ℝ} (hg : Domain cap g) :
    Deficits (deficits g) :=
  GeneralOrdinaryActual.deficits_domain hg

theorem deficit_angles (g : Fin 15 → ℝ) (i : Fin 15) :
    OrdinaryPhysical.angles (deficits g) i=Exact.CyclicAngleTransport.anglePrefix g i :=
  GeneralOrdinaryActual.deficit_angles g i

theorem actual_domain {R : ℝ} (C : ActualCompetitor R)
    (hc : C.ownerCycle.count=15) : Domain cap (Candidate.actualGaps C hc) :=
  Candidate.actualGaps_full_domain C hc

theorem actual_anchor_framed {R : ℝ} (C : ActualCompetitor R)
    (hc : C.ownerCycle.count=15) (frame : Exact.CyclicAngleTransport.Data 15)
    (hf : frame.Valid) (i : Fin 15) :
    CompetitorGeometry.anchor C hc (frame.anchor i)=
      (Real.cos (framedAngle
        (Candidate.CompetitorAngles.phase C hc+
          Exact.CyclicAngleTransport.anglePrefix (Candidate.actualGaps C hc) frame.base)
        frame.reverse
        (OrdinaryPhysical.angles (deficits (fun j => Candidate.actualGaps C hc (frame.gap j))) i)),
       Real.sin (framedAngle
        (Candidate.CompetitorAngles.phase C hc+
          Exact.CyclicAngleTransport.anglePrefix (Candidate.actualGaps C hc) frame.base)
        frame.reverse
        (OrdinaryPhysical.angles (deficits (fun j => Candidate.actualGaps C hc (frame.gap j))) i))) :=
  GeneralOrdinaryActual.actual_anchor_framed_of (CompetitorGeometry.anchor C hc)
    (Candidate.actualGaps C hc) (Candidate.CompetitorAngles.phase C hc)
    (actual_domain C hc).2 (fun j => by
      simpa only [CompetitorGeometry.anchor,CompetitorGeometry.cycleIndex,
        Candidate.actualAnchor,Candidate.cycleIndex,Candidate.FullAngle.angles,
        Exact.CyclicAngleTransport.anglePrefix,circle] using
          Candidate.CompetitorAngles.actualAnchor_eq_circle C hc j) frame hf i

/-- The only extra input is the already constructed common-cell incidence
of this finite source on this competitor and this checked finite frame. -/
theorem excluded {R : ℝ} (C : ActualCompetitor R) (hc : C.ownerCycle.count=15)
    (i : Fin 574) (frame : Exact.CyclicAngleTransport.Data 15) (hf : frame.Valid)
    (I : CompetitorGeometry.FramedIncidence C hc (B15Ordinary.allData i) frame) : False := by
  let g := fun j => Candidate.actualGaps C hc (frame.gap j)
  let x := deficits g
  have hg : Domain cap g := frame.domain hf (actual_domain C hc)
  have hx : Deficits x := deficits_domain hg
  have hs : C.coveringRadius^2 ≤ ((upperRadiusQ^2 : ℚ) : ℝ) := by
    have h := mul_self_le_mul_self C.radius_nonneg C.below_upper.le
    simpa only [upperRadius,Rat.cast_pow,pow_two,Rat.cast_mul] using h
  apply B15Ordinary.all_excluded_framed i C.centers I.placement C.coveringRadius x
    (Candidate.CompetitorAngles.phase C hc+
      Exact.CyclicAngleTransport.anglePrefix (Candidate.actualGaps C hc) frame.base)
    frame.reverse I.toCellIncidence.premises _ hx hs
  intro j
  rw [I.anchors]
  exact actual_anchor_framed C hc frame hf j


end
end DiskCovering.N27.Residual.OrdinaryActual
