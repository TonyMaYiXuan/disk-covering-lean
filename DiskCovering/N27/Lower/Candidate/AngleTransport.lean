module

public import DiskCovering.N27.Lower.Candidate.Bundle00
meta import DiskCovering.N27.Lower.Candidate.Bundle00
public import DiskCovering.N27.Lower.Classification.Bundle01
meta import DiskCovering.N27.Lower.Classification.Bundle01
public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
meta import DiskCovering.Geometry.Radial.RadialCycleNeighbors

@[expose] public section


/-! The full candidate angle polytope is obtained from the actual boundary
owners of a strict cover.  Gap i is the responsibility arc of owner i+1,
because anchor i is the switch from owner i to owner i+1.  This cyclic shift
is retained explicitly to avoid attaching the right angle to the wrong rod.
-/
namespace DiskCovering.N27.Lower.Candidate
open DiskCovering.N27.Root (upperRadiusQ upperRadius_pos upperRadius_lt_one upperRadius)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open scoped BigOperators
open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi

theorem gap_sine_check :
    Exact.Interval.RationalTrig.checkSinRadian (465791/2000000) (2307956/10000000)
      (230796/1000000) = true := by native_decide

theorem arcsin_upperRadius_le_half_gapCap :
    Real.arcsin upperRadius ≤ (FullAngle.gapCap : ℝ)/2 := by
  have hs := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ gap_sine_check).1
  have hU : upperRadius ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · linarith [upperRadius_pos]
    · exact upperRadius_lt_one.le
  have hdom : (FullAngle.gapCap : ℝ)/2 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    norm_num [FullAngle.gapCap]
    constructor <;> linarith [Real.pi_gt_three]
  apply (Real.arcsin_le_iff_le_sin hU hdom).2
  norm_num [FullAngle.gapCap] at hs ⊢
  have : upperRadius ≤ (2307956/10000000 : ℝ) := by
    norm_num [upperRadius, upperRadiusQ]
  norm_num at this
  exact this.trans hs

theorem responsibility_cap {R : ℝ} (C : ActualCompetitor R)
    (i : Fin C.ownerCycle.count) :
    C.responsibilityAngle i ≤ (FullAngle.gapCap : ℝ) := by
  have h := (Real.arcsin_le_arcsin C.below_upper.le).trans
    arcsin_upperRadius_le_half_gapCap
  linarith [C.responsibilityAngle_le i]

theorem nextOwner_bijective : Function.Bijective nextOwner := by decide

noncomputable section

def cycleIndex {R : ℝ} (C : ActualCompetitor R) (hcount : C.ownerCycle.count = 15)
    (i : Fin 15) : Fin C.ownerCycle.count := Fin.cast hcount.symm i

theorem cycleIndex_next {R : ℝ} (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count = 15) (i : Fin 15) :
    C.ownerCycle.next (cycleIndex C hcount i) = cycleIndex C hcount (nextOwner i) := by
  apply Fin.ext
  simp [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next, cycleIndex, nextOwner, hcount]

def actualAnchor {R : ℝ} (C : ActualCompetitor R) (hcount : C.ownerCycle.count = 15)
    (i : Fin 15) : Point := C.ownerCycle.switch (cycleIndex C hcount i)

def actualOwner {R : ℝ} (C : ActualCompetitor R) (hcount : C.ownerCycle.count = 15)
    (i : Fin 15) : Fin C.siteCount := C.ownerCycle.owner (cycleIndex C hcount i)

def actualGaps {R : ℝ} (C : ActualCompetitor R) (hcount : C.ownerCycle.count = 15)
    (i : Fin 15) : ℝ := C.responsibilityAngle (cycleIndex C hcount (nextOwner i))

theorem actualAnchor_unit {R : ℝ} (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count = 15) (i : Fin 15) :
    sqNorm (actualAnchor C hcount i) = 1 :=
  C.ownerCycle.switch_unit (cycleIndex C hcount i)

theorem actualAnchor_rods {R : ℝ} (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count = 15) (i : Fin 15) :
    sqDist (actualAnchor C hcount i) (C.centers (actualOwner C hcount i)) ≤
      C.coveringRadius^2 ∧
    sqDist (actualAnchor C hcount i)
      (C.centers (actualOwner C hcount (nextOwner i))) ≤ C.coveringRadius^2 := by
  have hc := C.ownerCycle.switch_cells (cycleIndex C hcount i)
  constructor
  · exact cell_distance_le C.covers_actual hc.1
  · have hn := cell_distance_le C.covers_actual hc.2
    simpa only [cycleIndex_next, actualAnchor, actualOwner] using hn

theorem actualGaps_full_domain {R : ℝ} (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count = 15) :
    FullAngle.FullDomain (actualGaps C hcount) := by
  constructor
  · intro i
    exact ⟨(C.responsibilityAngle_pos _).le, responsibility_cap C _⟩
  · have hs1 := Equiv.sum_comp (Equiv.ofBijective nextOwner nextOwner_bijective)
        (fun i => C.responsibilityAngle (cycleIndex C hcount i))
    have hs2 := Equiv.sum_comp (finCongr hcount.symm) C.responsibilityAngle
    calc
      (∑ i, actualGaps C hcount i) =
          ∑ i, C.responsibilityAngle (cycleIndex C hcount i) := hs1
      _ = ∑ i, C.responsibilityAngle i := by
        simpa only [cycleIndex, finCongr_apply] using hs2
      _ = 2*Real.pi := C.responsibilityAngle_sum




end
end DiskCovering.N27.Lower.Candidate
