module

public import DiskCovering.N11.Root.Adapter
public import DiskCovering.N11.Root.JetBinding
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
Only one scalar trigonometric check is needed for all nine source gaps.
Every consecutive anchor pair shares a radius-r center; once its oriented
gap is in [0,pi], the chord bound and this cosine check imply gap<gapCap.

  the offline certificate generator independently accepts the
same 25-term rational cosine inequality, with margin greater than 10^-6.
-/

namespace DiskCovering.N11.Root.RootGap11
open Geometry.Basic (dot sqNorm)

open Lower.Candidate
noncomputable section

def upperRational : ℚ := (upperNumerator : ℚ)/(denominator : ℚ)

theorem actual_cos_gap_check :
    (Exact.Interval.RationalTrig.cosRadianBounds Lower.Candidate.CandidateInput.gapCap).2 + (1 : ℚ)/10^6 <
      1-2*upperRational^2 := by decide +kernel

theorem cos_gapCap_lt : Real.cos (Lower.Candidate.CandidateInput.gapCap : ℝ) < 1-2*radius^2 := by
  have ht := (Exact.Interval.RationalTrig.cosRadian_enclosed Lower.Candidate.CandidateInput.gapCap
    (by norm_num [Lower.Candidate.CandidateInput.gapCap])).2
  have hu : (upperRational : ℝ) = upper := by
    norm_num [upperRational,upper]
  have hf : ((Exact.Interval.RationalTrig.cosRadianBounds Lower.Candidate.CandidateInput.gapCap).2 : ℝ) +
      (1/10^6 : ℝ) < 1-2*(upperRational : ℝ)^2 := by
    have hcast := (Rat.cast_lt (K := ℝ)).2 actual_cos_gap_check
    push_cast at hcast
    exact hcast
  rw [hu] at hf
  have hu0 : 0 ≤ upper := radius_positive.le.trans radius_in_interval.2
  have hs : radius^2 ≤ upper^2 :=
    (sq_le_sq₀ radius_positive.le hu0).2 radius_in_interval.2
  linarith

/-- The entire nine-gap metric estimate reduces to this elementary chord
inequality.  It is independent of the detailed candidate coordinates. -/
theorem chord_bound (p q c : Point) (r : ℝ)
    (hp : sqDist p c ≤ r^2) (hq : sqDist q c ≤ r^2) :
    sqDist p q ≤ 4*r^2 := by
  have hx := sq_nonneg (p.1+q.1-2*c.1)
  have hy := sq_nonneg (p.2+q.2-2*c.2)
  dsimp [sqDist] at *
  nlinarith only [hp,hq,hx,hy]

theorem gap_lt_cap_of_common_center (p q c : Point) (gap : ℝ)
    (hp : sqNorm p = 1) (hq : sqNorm q = 1)
    (hpc : sqDist p c ≤ radius^2) (hqc : sqDist q c ≤ radius^2)
    (hcos : Real.cos gap = dot p q) (hgap : 0 ≤ gap ∧ gap ≤ Real.pi) :
    gap < (Lower.Candidate.CandidateInput.gapCap : ℝ) := by
  have hc := chord_bound p q c radius hpc hqc
  have hid : sqDist p q = 2-2*Real.cos gap := by
    dsimp [sqDist,sqNorm,dot] at *
    nlinarith only [hp,hq,hcos]
  have hstrict : Real.cos (Lower.Candidate.CandidateInput.gapCap : ℝ) < Real.cos gap := by
    rw [hid] at hc
    linarith [cos_gapCap_lt]
  by_contra hnot
  have hle : (Lower.Candidate.CandidateInput.gapCap : ℝ) ≤ gap := le_of_not_gt hnot
  have hcosle := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ (Lower.Candidate.CandidateInput.gapCap : ℝ) by norm_num [Lower.Candidate.CandidateInput.gapCap]) hgap.2 hle
  exact (not_lt_of_ge hcosle) hstrict

/-- Fixed source angles: four upper-semicircle anchors, the left axis anchor,
and their reflected partners.  No numerical angle table is introduced. -/
def upperAngle (k : Fin 4) : ℝ :=
  Real.arccos (DiskCovering.N11.Root.RootJet11.scalarSourceNodes ⟨k.val,by omega⟩).1

def sourceAngle : Angle :=
  ![upperAngle 0,upperAngle 1,upperAngle 2,upperAngle 3,Real.pi,
    2*Real.pi-upperAngle 3,2*Real.pi-upperAngle 2,
    2*Real.pi-upperAngle 1,2*Real.pi-upperAngle 0]

/-- Fixed source-angle interface, discharged by RootSourceAngles11.sourceAngleGeometry.
Cos/arccos and the checked positive fan give coordinates and order;
gap_lt_cap_of_common_center then supplies the upper bound for every gap. -/
def SourceAngleGeometryGoal : Prop :=
  (∀ i, DiskCovering.N11.Root.RootJet11.scalarSourceNodes (anchorNode i) = circlePoint sourceAngle i) ∧
  (∀ i, 0 ≤ DiskCovering.N11.Root.RootFacts11.cyclicGap sourceAngle i ∧
    DiskCovering.N11.Root.RootFacts11.cyclicGap sourceAngle i ≤ Real.pi)

end
end DiskCovering.N11.Root.RootGap11
