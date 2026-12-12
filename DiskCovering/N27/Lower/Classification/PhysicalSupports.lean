module

public import DiskCovering.N27.Lower.Classification.Bundle03
meta import DiskCovering.N27.Lower.Classification.Bundle03
public import DiskCovering.N27.Lower.Classification.Bundle01
meta import DiskCovering.N27.Lower.Classification.Bundle01
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section


/-!
# Physical owners, responsibility angles, and edge supports

The owner enumeration is the actual finset bijection, and its half angles
are transported through a proved bijection with the actual boundary cycle.
Each chosen block-cycle edge receives its actual second face and original
owner label.  Repeated supports are counted by equality of that physical
label, including nonconsecutive occurrences.
-/

namespace DiskCovering.N27.Lower.Classification
open DiskCovering.N27.Root (upperRadiusQ upperRadius_pos upperRadius_lt_one upperRadius)
open DiskCovering.Geometry.Basic (length)
namespace ActualCompetitor

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi
open scoped BigOperators

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

theorem ownerHalfAngle_pos (j : Fin C.owners.card) : 0 < C.ownerHalfAngle j :=
  C.ownerCycle.halfArc_pos _

theorem ownerHalfAngle_cap (j : Fin C.owners.card) :
    C.ownerHalfAngle j ≤ Real.arcsin C.coveringRadius :=
  C.ownerCycle.halfArc_le_arcsin C.prepared.normalizedCover C.radius_lt_half _

theorem scalar_owner_sine_gate :
    DiskCovering.Exact.Interval.RationalTrig.checkSinRadian (233 / 1000) upperRadiusQ (231 / 1000) = true := by
  native_decide

theorem arcsin_upper_le_scalar_owner_cap : Real.arcsin upperRadius ≤ 233 / 1000 := by
  have hs := (DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ scalar_owner_sine_gate).1
  have hdom : (233 / 1000 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_gt_three]
  apply (Real.arcsin_le_iff_le_sin
    (show upperRadius ∈ Set.Icc (-1 : ℝ) 1 from
      ⟨by linarith [upperRadius_pos], upperRadius_lt_one.le⟩) hdom).2
  simpa [upperRadius, upperRadiusQ] using hs

theorem ownerHalfAngle_scalar_cap (j : Fin C.owners.card) :
    C.ownerHalfAngle j ≤ 233 / 1000 :=
  (C.ownerHalfAngle_cap j).trans
    ((Real.arcsin_le_arcsin C.below_upper.le).trans arcsin_upper_le_scalar_owner_cap)

def cycleSupportFace (i : Fin C.boundaryCycleOfBlock.length) : C.Face :=
  (C.boundaryCycleOfBlock_owner_faces i).choose

def cycleSupportLabel (i : Fin C.boundaryCycleOfBlock.length) : Fin C.siteCount :=
  (C.boundaryCycleOfBlock_owner_faces i).choose_spec.choose

theorem cycleSupport_spec (i : Fin C.boundaryCycleOfBlock.length) :
    C.boundaryCycleOfBlock.vertex i ∈ (C.cycleSupportFace i).val ∧
      C.boundaryCycleOfBlock.vertex
          (finRotate C.boundaryCycleOfBlock.length i) ∈ (C.cycleSupportFace i).val ∧
      C.cycleSupportLabel i ∈ (C.cycleSupportFace i).val ∧
      C.cycleSupportLabel i ∉ C.block ∧ C.cycleSupportLabel i ∈ C.owners :=
  (C.boundaryCycleOfBlock_owner_faces i).choose_spec.choose_spec

def cycleSupportOwner (i : Fin C.boundaryCycleOfBlock.length) : Fin C.owners.card :=
  C.owners.equivFin ⟨C.cycleSupportLabel i, (C.cycleSupport_spec i).2.2.2.2⟩

theorem cycleSupportOwner_label (i : Fin C.boundaryCycleOfBlock.length) :
    C.ownerEnumeration (C.cycleSupportOwner i) = C.cycleSupportLabel i := by
  simp [ownerEnumeration, cycleSupportOwner]

def cycleSupportWitness (i : Fin C.boundaryCycleOfBlock.length) : Point :=
  C.faceWitness (C.cycleSupportFace i)

theorem cycleSupport_three_rods (i : Fin C.boundaryCycleOfBlock.length) :
    sqDist (C.cycleSupportWitness i) (C.centers (C.boundaryCycleOfBlock.vertex i)) ≤
        C.coveringRadius ^ 2 ∧
      sqDist (C.cycleSupportWitness i)
          (C.centers (C.boundaryCycleOfBlock.vertex
            (finRotate C.boundaryCycleOfBlock.length i))) ≤ C.coveringRadius ^ 2 ∧
      sqDist (C.cycleSupportWitness i)
          (C.centers (C.ownerEnumeration (C.cycleSupportOwner i))) ≤ C.coveringRadius ^ 2 := by
  have h := C.cycleSupport_spec i
  refine ⟨C.faceWitness_rods _ h.1, C.faceWitness_rods _ h.2.1, ?_⟩
  rw [C.cycleSupportOwner_label]
  exact C.faceWitness_rods _ h.2.2.1

theorem cycleSupport_physical_count :
    (DiskCovering.N27.Lower.Classification.SupportAccounting.used C.cycleSupportOwner).card +
      (DiskCovering.N27.Lower.Classification.SupportAccounting.repeated C.cycleSupportOwner).card ≤ C.boundaryCycleOfBlock.length :=
  DiskCovering.N27.Lower.Classification.SupportAccounting.used_add_repeated_le C.cycleSupportOwner

theorem cycleSupport_owner_budget :
    (DiskCovering.N27.Lower.Classification.SupportAccounting.used C.cycleSupportOwner).card ≤ C.owners.card :=
  DiskCovering.N27.Lower.Classification.SupportAccounting.used_le_owners C.cycleSupportOwner

/-- Downstream scalar prices are consumed against the ACTUAL half-angle
of each physical owner.  The only remaining geometry is the direction
coverage bound for `charge` and the two displayed pointwise price bounds. -/
theorem interfaceShell_ge_nine_of_direction_prices (hB : C.owners.card ≤ 15)
    (charge : Fin C.owners.card → ℝ)
    (hcover : Real.pi ≤ ∑ o ∈ DiskCovering.N27.Lower.Classification.SupportAccounting.used C.cycleSupportOwner, charge o)
    (hsingle : ∀ o ∈ DiskCovering.N27.Lower.Classification.SupportAccounting.used C.cycleSupportOwner,
      DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner o = 1 →
      charge o + (4 / 5) * C.ownerHalfAngle o < 107 / 200)
    (hmultiple : ∀ o ∈ DiskCovering.N27.Lower.Classification.SupportAccounting.used C.cycleSupportOwner,
      2 ≤ DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity C.cycleSupportOwner o →
      charge o + (4 / 5) * C.ownerHalfAngle o < 73 / 100) :
    9 ≤ C.interfaceShell.card := by
  have hpaid := DiskCovering.N27.Lower.Classification.SupportAccounting.paid_bound_of_pointwise C.cycleSupportOwner
    charge C.ownerHalfAngle hcover C.ownerHalfAngle_sum.ge C.ownerHalfAngle_scalar_cap
    hsingle hmultiple
  have hcycle := DiskCovering.N27.Lower.Classification.SupportAccounting.nine_edges_of_paid_bound C.cycleSupportOwner hB hpaid
  exact hcycle.trans C.boundaryCycleOfBlock_length.2

end
end ActualCompetitor




end DiskCovering.N27.Lower.Classification
