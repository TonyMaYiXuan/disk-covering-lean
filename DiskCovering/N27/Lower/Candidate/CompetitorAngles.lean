module

public import DiskCovering.N27.Lower.Candidate.AngleTransport

@[expose] public section

/-! The actual responsibility gaps and the actual switch anchors share
one angle vector.  All equalities below are finite telescoping identities
in the very same `BoundaryCycle.turns` data; there is no new cyclic order
or independent choice of anchor angles. -/
namespace DiskCovering.N27.Candidate.CompetitorAngles
noncomputable section
open Classification UnitDiskVoronoi
open scoped BigOperators

/-- The original 16 consecutive turns, after transporting only their
finite index type along the already established owner count. -/
def turnsAt {R : ℝ} (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count = 15) (i : Fin 16) : ℝ :=
  C.ownerCycle.turns (Fin.cast (congrArg (fun n => n+1) hcount).symm i)

theorem switch_eq_turn {R : ℝ} (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count = 15) (i : Anchor) :
    actualAnchor C hcount i = boundaryPoint (turnsAt C hcount i.succ) := by
  change boundaryPoint (C.ownerCycle.turns (cycleIndex C hcount i).succ) = _
  unfold turnsAt
  apply congrArg boundaryPoint
  apply congrArg C.ownerCycle.turns
  apply Fin.ext
  rfl

theorem responsibility_eq_turns {R : ℝ} (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count = 15) (i : Anchor) :
    C.responsibilityAngle (cycleIndex C hcount i) =
      2*Real.pi*(turnsAt C hcount i.succ-turnsAt C hcount i.castSucc) := by
  have hs : (cycleIndex C hcount i).succ =
      Fin.cast (congrArg (fun n => n+1) hcount).symm i.succ := by
    apply Fin.ext
    rfl
  have hc : (cycleIndex C hcount i).castSucc =
      Fin.cast (congrArg (fun n => n+1) hcount).symm i.castSucc := by
    apply Fin.ext
    rfl
  simp only [ActualCompetitor.responsibilityAngle,
    RadialBoundaryCycle.BoundaryCycle.halfArc,hs,hc,turnsAt]
  ring

theorem gap_eq_turns {R : ℝ} (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count = 15) (i : Anchor) :
    actualGaps C hcount i =
      2*Real.pi*(turnsAt C hcount (nextOwner i).succ-
        turnsAt C hcount (nextOwner i).castSucc) :=
  responsibility_eq_turns C hcount (nextOwner i)

/-- Prefix gaps stop before the wraparound responsibility arc.  Anchor
i is the end of owner i's arc, so the first prefix starts at turn 1. -/
theorem prefix_eq_turn_difference {R : ℝ} (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count = 15) (i : Anchor) :
    FullAngle.angles (actualGaps C hcount) i =
      2*Real.pi*(turnsAt C hcount i.succ-turnsAt C hcount 1) := by
  change (∑ k : Anchor, if 0 ≤ k.val ∧ k.val < i.val then
    actualGaps C hcount k else 0) = _
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ,gap_eq_turns,nextOwner] <;> ring_nf

def phase {R : ℝ} (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count = 15) : ℝ :=
  2*Real.pi*turnsAt C hcount 1

/-- The physical switch points have precisely these gap angles after
one common rotation.  No general-position or symmetry premise is added. -/
theorem actualAnchor_eq_circle {R : ℝ} (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count = 15) (i : Anchor) :
    actualAnchor C hcount i =
      (Real.cos (phase C hcount+FullAngle.angles (actualGaps C hcount) i),
       Real.sin (phase C hcount+FullAngle.angles (actualGaps C hcount) i)) := by
  rw [switch_eq_turn,prefix_eq_turn_difference]
  have he : phase C hcount+
      2*Real.pi*(turnsAt C hcount i.succ-turnsAt C hcount 1) =
      2*Real.pi*turnsAt C hcount i.succ := by
    unfold phase
    ring
  rw [he]
  rfl

theorem exists_common_phase {R : ℝ} (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count = 15) :
    ∃ φ : ℝ, ∀ i : Anchor, actualAnchor C hcount i =
      (Real.cos (φ+FullAngle.angles (actualGaps C hcount) i),
       Real.sin (φ+FullAngle.angles (actualGaps C hcount) i)) :=
  ⟨phase C hcount,actualAnchor_eq_circle C hcount⟩

end
end DiskCovering.N27.Candidate.CompetitorAngles
