module

public import DiskCovering.N22.Lower.Classification.D3CoreFans

@[expose] public section

/-!
Construction of the D3 annulus from the original strict competitor.
Every label, face, and skipped owner is taken from that same actual
Voronoi decomposition.  The only removed owner is an actual outer-ear
tip; the two endpoints of its chord are actual supports and force that
chord to be an entire one-step fan.
-/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

namespace OwnerCoreCycle

variable {D : StrictVoronoiCover} (O : OwnerCoreCycle D) (C : D.ActualAngularCycle)

theorem ear_location (hB : D.B=14) (hk : C.cycle.length=7)
    (e : Fin D.B) (he : O.ear=some e) :
    ∃ i:Fin C.cycle.length,O.fanSteps C i=1 ∧
      C.previousOwner i=D.ownerPrevious e ∧ C.nextOwner i=D.boundary.next e := by
  have hEar := (O.ear_iff e).mp he
  have hends := C.fourteen_outerEar_endpoints_supported hB hk e hEar
  obtain ⟨j,hj⟩ := (C.mem_supportOwners _).mp hends.1
  obtain ⟨i,hi⟩ := (C.mem_supportOwners _).mp hends.2
  let u := O.supportIndex C j
  have hu : O.owner u=D.ownerPrevious e := (O.support_owner C j).trans hj
  have hskip : O.ear=some (D.boundary.next (O.owner u)) := by
    rw [hu,D.owner_next_previous]
    exact he
  have hunext : O.owner (finRotate O.count u)=D.boundary.next e := by
    rw [O.owner_successor,ite_eq_left hskip,hu,D.owner_next_previous]
  have hiIndex : O.supportIndex C i=finRotate O.count u :=
    O.owner_injective ((O.support_owner C i).trans (hi.trans hunext.symm))
  have hlast : O.advance (O.fanStart C i) (O.fanSteps C i-1)=u := by
    apply (finRotate O.count).injective
    rw [O.fan_last_step C hB hk,hiIndex]
  have hpos := O.fanSteps_pos C hB hk i
  have hsup : O.owner (O.advance (O.fanStart C i) (O.fanSteps C i-1))∈C.supportOwners := by
    rw [hlast,hu]
    exact hends.1
  have hz : O.fanSteps C i-1=0 := by
    rcases O.fan_support_endpoints C hB hk i (O.fanSteps C i-1) (by omega) hsup with h | h
    · exact h
    · omega
  have hstep : O.fanSteps C i=1 := by omega
  have hstart : O.fanStart C i=u := by simpa only [hz,O.advance_zero] using hlast
  exact ⟨i,hstep,(O.fanStart_owner C i).symm.trans ((congrArg O.owner hstart).trans hu),hi⟩

/-- The semantic annulus record is populated only after all of its
actual incidence and order fields have been derived. -/
def actualAnnulus (hB : D.B=14) (hk : C.cycle.length=7) : C.D3Annulus := by
  let gap : Fin C.cycle.length → ℕ := fun i => O.fanSteps C i-1
  have hgap (i : Fin C.cycle.length) : gap i+1=O.fanSteps C i := by
    have hp := O.fanSteps_pos C hB hk i
    dsimp only [gap]
    omega
  let face : (i:Fin C.cycle.length) → Fin (gap i+1) → D.Face := fun i t =>
    Classical.choose (O.fan_face C hB hk i t.val (by rw [← hgap i]; exact t.isLt))
  exact {
    count := O.count
    count_cases := O.count_cases
    owner := O.owner
    owner_injective := O.owner_injective
    ear := O.ear
    count_ear := O.count_ear
    ear_iff := O.ear_iff
    owner_range := O.owner_range
    owner_successor := O.owner_successor
    supportIndex := O.supportIndex C
    support_owner := O.support_owner C
    gap := gap
    gap_le_two := by
      intro i
      have hle := O.fanSteps_le_three C hB hk i
      dsimp only [gap]
      omega
    support_successor := by
      intro i
      change O.advance (O.fanStart C i) (gap i+1)=O.supportIndex C i
      rw [hgap]
      exact O.fan_end C i
    gap_sum := by
      simp_rw [hgap]
      exact O.fanSteps_sum C hB hk
    face := face
    face_eq := by
      intro i t
      exact Classical.choose_spec (O.fan_face C hB hk i t.val
        (by rw [← hgap i]; exact t.isLt))
    fan_support_only_endpoints := by
      intro i t ht hs
      rw [hgap] at ht ⊢
      exact O.fan_support_endpoints C hB hk i t ht hs
    ear_location := by
      intro e he
      obtain ⟨i,hi,hprev,hnext⟩ := O.ear_location C hB hk e he
      exact ⟨i,by simp only [gap,hi,Nat.sub_self],hprev,hnext⟩ }

end OwnerCoreCycle

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

/-- No extra normal-form premise: every actual D3 cycle has this annulus. -/
theorem fourteen_seven_actual_annulus (hB : D.B=14) (hk : C.cycle.length=7) :
    Nonempty C.D3Annulus := by
  obtain ⟨O⟩ := C.fourteen_owner_core_exists hB hk
  exact ⟨O.actualAnnulus C hB hk⟩

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
