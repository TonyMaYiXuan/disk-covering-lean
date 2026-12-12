module

public import DiskCovering.N27.Lower.Classification.Bundle04
public import DiskCovering.N27.Lower.Classification.Bundle06
public import DiskCovering.Geometry.Rod.AngularSegment
public import DiskCovering.N27.Lower.Geometry.Bundle00

@[expose] public section

open DiskCovering.N27.Root (upperRadius_pos upperRadius_lt_quarter upperRadius)

/-! Actual half-incidence direction prices.

Each shell edge retains its one original common face witness.  Its two
endpoint angles give one segment cap.  All edges with the same original
owner are simultaneously intersected with that owner's common cap.  This
proves the mixed bound even for repeated nonadjacent supports or negative
local angular traversal. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepEndpoints
open DiskCovering.Geometry.Basic (dot length length_nonneg length_sq sqDist_eq sqNorm sqNorm_nonneg)
open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance
noncomputable section

theorem lift_angle_eq {w p : Point} {φ : ℝ}
    (hw : 0 < length w) (hwrep : w = polarPoint (length w) φ)
    (hp : 0 < dot (unitPoint φ) p) :
    |angleLift p φ - φ| = DiskCovering.Geometry.Basic.VectorAngle.angle w p := by
  have hplen := length_pos_of_projection hp
  have hpRep := angleLift_represents hp
  have hdot : dot w p = length w * length p * Real.cos (angleLift p φ - φ) := by
    conv_lhs => rw [hwrep, hpRep, dot_polarPoint]
  have hgram := DiskCovering.Geometry.Basic.VectorAngle.gram w p
  have hcos : Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle w p) = Real.cos (angleLift p φ - φ) :=
    mul_left_cancel₀ (ne_of_gt (mul_pos hw hplen)) (hgram.symm.trans hdot)
  have hwindow := angleLift_mem p φ
  have habs : |angleLift p φ - φ| ≤ Real.pi := by
    exact (abs_le.mpr hwindow).trans (by linarith [Real.pi_pos])
  have ha := congrArg Real.arccos hcos
  rw [Real.arccos_cos (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc w p).1
    (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc w p).2, ← Real.cos_abs,
    Real.arccos_cos (abs_nonneg _) habs] at ha
  exact ha.symm

theorem projection_pos_of_witness {w p : Point} {φ : ℝ}
    (hw : upperRadius < length w)
    (hwrep : w = polarPoint (length w) φ)
    (hp : sqDist w p ≤ upperRadius ^ 2) :
    0 < dot (unitPoint φ) p := by
  have hidentity : sqDist w p = (length w) ^ 2 + sqNorm p - 2 * dot w p := by
    rw [sqDist_eq, length_sq]
  have hdot : dot w p = length w * dot (unitPoint φ) p := by
    conv_lhs => rw [hwrep]
    dsimp [dot, unitPoint, polarPoint]
    ring
  have hpositive : 0 < dot w p := by
    nlinarith [upperRadius_pos, sqNorm_nonneg p]
  rw [hdot] at hpositive
  have hpair := (mul_pos_iff.mp hpositive).resolve_right
    (by rintro ⟨hneg, _⟩; linarith [length_nonneg w])
  exact hpair.2

end
end DiskCovering.N27.Lower.Classification.OneDeepEndpoints

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (blend length vsmul)
open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.N27.Lower.Classification.OneDeepTail DiskCovering.N27.Lower.Classification.OneDeepEndpoints
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def supportWitnessPhase (i : Fin C.boundaryCycleOfBlock.length) : ℝ :=
  DiskCovering.Geometry.CentralPatch.DiskRayCone.phase (C.cycleSupportWitness i)

theorem supportWitness_far (i : Fin C.boundaryCycleOfBlock.length) :
    upperRadius < length (C.cycleSupportWitness i) := by
  have h := C.cycleSupportWitness_radial_lower i
  have ho := (C.ownerRadial_mem (C.cycleSupportOwner i)).1
  linarith [upperRadius_lt_quarter]

theorem supportWitnessPhase_rep (i : Fin C.boundaryCycleOfBlock.length) :
    C.cycleSupportWitness i = polarPoint (length (C.cycleSupportWitness i))
      (C.supportWitnessPhase i) :=
  DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep _ (upperRadius_pos.trans (C.supportWitness_far i))

def supportFirstAngle (i : Fin C.boundaryCycleOfBlock.length) : ℝ :=
  DiskCovering.Geometry.Basic.VectorAngle.angle (C.cycleSupportWitness i) (C.centers (C.boundaryCycleOfBlock.vertex i))
def supportSecondAngle (i : Fin C.boundaryCycleOfBlock.length) : ℝ :=
  DiskCovering.Geometry.Basic.VectorAngle.angle (C.cycleSupportWitness i)
    (C.centers (C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length i)))
def supportSegmentTurnCenter (i : Fin C.boundaryCycleOfBlock.length) : ℝ :=
  DiskCovering.Geometry.Rod.AngularSegment.segmentCapCenter
    (C.centers (C.boundaryCycleOfBlock.vertex i))
    (C.centers (C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length i)))
    (C.supportWitnessPhase i)
def supportSegmentTurnWidth (i : Fin C.boundaryCycleOfBlock.length) : ℝ :=
  (C.supportFirstAngle i + C.supportSecondAngle i) / (2 * Real.pi)
def supportOwnerTurnCenter (o : Fin C.owners.card) : ℝ := C.physicalCapPhase o / (2 * Real.pi)
def supportOwnerTurnWidth (o : Fin C.owners.card) : ℝ := C.physicalSupportCharge o / Real.pi

theorem supportSegmentTurnWidth_mem (i : Fin C.boundaryCycleOfBlock.length) :
    C.supportSegmentTurnWidth i ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc (C.cycleSupportWitness i)
    (C.centers (C.boundaryCycleOfBlock.vertex i))
  have hq := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc (C.cycleSupportWitness i)
    (C.centers (C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length i)))
  dsimp only [supportSegmentTurnWidth, supportFirstAngle, supportSecondAngle]
  constructor
  · exact div_nonneg (add_nonneg hp.1 hq.1) (by positivity)
  · apply (div_le_one (show (0 : ℝ) < 2 * Real.pi by positivity)).2
    linarith [hp.2, hq.2]

theorem supportOwnerTurnCenter_mem (o : Fin C.owners.card) :
    C.supportOwnerTurnCenter o ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (C.physicalCapPhase_mem o).1 (by positivity),
    (div_le_one (show (0 : ℝ) < 2 * Real.pi by positivity)).2 (C.physicalCapPhase_mem o).2.le⟩

theorem supportOwnerTurnWidth_mem (o : Fin C.owners.card) :
    C.supportOwnerTurnWidth o ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (C.physicalSupportCharge_mem o).1 Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (C.physicalSupportCharge_mem o).2⟩

theorem supportSegment_both_caps (i : Fin C.boundaryCycleOfBlock.length)
    {t s u : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : 0 < s)
    (hray : blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
      (C.centers (C.boundaryCycleOfBlock.vertex (finRotate C.boundaryCycleOfBlock.length i))) =
        vsmul s (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u)) :
    DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (C.supportSegmentTurnCenter i) (C.supportSegmentTurnWidth i) u ∧
      DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (C.supportOwnerTurnCenter (C.cycleSupportOwner i))
        (C.supportOwnerTurnWidth (C.cycleSupportOwner i)) u := by
  have hrad : C.coveringRadius ^ 2 ≤ upperRadius ^ 2 := by
    nlinarith [C.radius_nonneg, C.below_upper, upperRadius_pos]
  have hp := projection_pos_of_witness (C.supportWitness_far i) (C.supportWitnessPhase_rep i)
    ((C.cycleSupport_three_rods i).1.trans hrad)
  have hq := projection_pos_of_witness (C.supportWitness_far i) (C.supportWitnessPhase_rep i)
    ((C.cycleSupport_three_rods i).2.1.trans hrad)
  constructor
  · apply DiskCovering.Geometry.Rod.AngularSegment.segment_cap hp hq ht.1 ht.2 hs hray
    · exact (lift_angle_eq (upperRadius_pos.trans (C.supportWitness_far i))
        (C.supportWitnessPhase_rep i) hp).le
    · exact (lift_angle_eq (upperRadius_pos.trans (C.supportWitness_far i))
        (C.supportWitnessPhase_rep i) hq).le
    · have he : 2 * Real.pi * C.supportSegmentTurnWidth i =
          C.supportFirstAngle i + C.supportSecondAngle i := by
        unfold supportSegmentTurnWidth
        field_simp [Real.pi_ne_zero]
      exact he.ge
  · have hpoint : blend t (C.centers (C.boundaryCycleOfBlock.vertex i))
        (C.centers (C.boundaryCycleOfBlock.vertex
          (finRotate C.boundaryCycleOfBlock.length i))) =
          vsmul s (unitPoint (2 * Real.pi * u)) := by
      simpa [DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint, unitPoint, polarPoint] using hray
    obtain ⟨z, hz⟩ := DiskCovering.N27.Lower.Classification.SupportPrices.integer_cap_of_ray
      (C.physicalCapCenter_pos (C.cycleSupportOwner i))
      (C.physicalCapPhase_represents (C.cycleSupportOwner i)) hs hpoint
      (C.supportSegment_physical_cap i ht.1 ht.2)
    refine ⟨z, ?_⟩
    have he : u - C.supportOwnerTurnCenter (C.cycleSupportOwner i) - (z : ℝ) =
        (2 * Real.pi * u - (C.physicalCapPhase (C.cycleSupportOwner i) +
          (z : ℝ) * (2 * Real.pi))) / (2 * Real.pi) := by
      unfold supportOwnerTurnCenter
      field_simp [Real.pi_ne_zero]
      ring
    rw [he, abs_div, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]
    calc
      _ ≤ C.physicalSupportCharge (C.cycleSupportOwner i) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hz (by positivity)
      _ = _ := by unfold supportOwnerTurnWidth; field_simp [Real.pi_ne_zero]

def endpointHalfCharge (i : Fin C.boundaryCycleOfBlock.length) : ℝ :=
  (endpointCapacity (C.ownerRadial (C.cycleSupportOwner i) - upperRadius)
      (length (C.centers (C.boundaryCycleOfBlock.vertex i))) +
    endpointCapacity (C.ownerRadial (C.cycleSupportOwner i) - upperRadius)
      (length (C.centers (C.boundaryCycleOfBlock.vertex
        (finRotate C.boundaryCycleOfBlock.length i))))) / 2

/-- The complete direction budget for the price table's exact mixed
half-incidence expression.  This theorem assumes no shell winding order. -/
theorem mixed_endpoint_budget (mix : Fin C.owners.card → ℝ)
    (hmix : ∀ o ∈ used C.cycleSupportOwner, mix o ∈ Set.Icc (0 : ℝ) 1) :
    Real.pi ≤ ∑ o ∈ used C.cycleSupportOwner,
      ((1 - mix o) * ∑ i ∈ Finset.univ.filter (fun i => C.cycleSupportOwner i = o),
        C.endpointHalfCharge i + mix o * C.physicalSupportCharge o) := by
  have h := DiskCovering.N27.Lower.Geometry.MixedCircularCaps.mixed_budget Finset.univ C.cycleSupportOwner
    C.supportSegmentTurnCenter C.supportSegmentTurnWidth C.supportOwnerTurnCenter
    C.supportOwnerTurnWidth mix
    (fun i _ => DiskCovering.Geometry.Rod.AngularSegment.segmentCapCenter_mem _ _ _)
    (fun i _ => C.supportSegmentTurnWidth_mem i)
    (fun o _ => C.supportOwnerTurnCenter_mem o)
    (fun o _ => C.supportOwnerTurnWidth_mem o) hmix
    (by
      intro u hu
      obtain ⟨i, t, ht0, ht1, s, hs, hray⟩ :=
        C.fullShell_ray_hit (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u)
          (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint_sqNorm u)
      exact ⟨i, Finset.mem_univ i, C.supportSegment_both_caps i ⟨ht0, ht1⟩ hs hray⟩)
  have hscaled := mul_le_mul_of_nonneg_left h Real.pi_pos.le
  rw [mul_one, Finset.mul_sum] at hscaled
  calc
    Real.pi ≤ _ := hscaled
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro o ho
      have hpoint (i : Fin C.boundaryCycleOfBlock.length) :
          Real.pi * C.supportSegmentTurnWidth i ≤ C.endpointHalfCharge i := by
        have hp := C.supportEndpoint_angle_le i
        have hq := C.supportEndpoint_second_angle_le i
        have he : Real.pi * C.supportSegmentTurnWidth i =
            (C.supportFirstAngle i + C.supportSecondAngle i) / 2 := by
          unfold supportSegmentTurnWidth
          field_simp [Real.pi_ne_zero]
        rw [he]
        dsimp [endpointHalfCharge, supportFirstAngle, supportSecondAngle] at *
        linarith
      have hs := Finset.sum_le_sum
        (s := Finset.univ.filter (fun i => C.cycleSupportOwner i = o)) (fun i hi => hpoint i)
      have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 - mix o by linarith [(hmix o ho).2])
      rw [← Finset.mul_sum] at hm
      have he : Real.pi * C.supportOwnerTurnWidth o = C.physicalSupportCharge o := by
        unfold supportOwnerTurnWidth
        field_simp [Real.pi_ne_zero]
      calc
        _ = (1 - mix o) * (Real.pi * ∑ i ∈ Finset.univ.filter
            (fun i => C.cycleSupportOwner i = o), C.supportSegmentTurnWidth i) +
              mix o * (Real.pi * C.supportOwnerTurnWidth o) := by ring
        _ ≤ (1 - mix o) * (∑ i ∈ Finset.univ.filter
            (fun i => C.cycleSupportOwner i = o), C.endpointHalfCharge i) +
              mix o * (Real.pi * C.supportOwnerTurnWidth o) := add_le_add hm le_rfl
        _ = _ := by rw [he]

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
