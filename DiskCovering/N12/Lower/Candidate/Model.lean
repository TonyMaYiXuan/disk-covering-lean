module

public import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N12.Lower.Candidate.AngularDomain
public import DiskCovering.N12.Lower.Candidate.IntervalReplay
public import DiskCovering.N12.Lower.Stress
public import DiskCovering.Exact.Interval.ScalarTrigInterval
meta import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N12.Lower.Candidate.AngularDomain
meta import DiskCovering.N12.Lower.Candidate.IntervalReplay
meta import DiskCovering.N12.Lower.Stress
meta import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section
namespace DiskCovering.N12.Candidate
open scoped BigOperators
open DiskCovering.CosinePolynomial

/-- Witnesses first, then centers, exactly as the candidate certificate. -/
def pivots : List (Fin 27) := [21,22,23,24,25,26,9,10,11,12,13,14,15,16,17,18,19,20]

def pairIndices : Fin 36 → Fin 9 × Fin 9 :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)]

def frequency (e : Fin 36) (k : Fin 9) : ℚ :=
  if (pairIndices e).1.val ≤ k.val ∧ k.val < (pairIndices e).2.val then 1 else 0

noncomputable def realKron (x : Params) : Fin 27 → Fin 27 → ℝ :=
  realReplay (DiskCovering.edgeNetwork stressEdges (stressWeight x)) pivots

noncomputable def conductance (x : Params) (e : Fin 36) : ℝ :=
  2*realKron x (Fin.castAdd 18 (pairIndices e).1) (Fin.castAdd 18 (pairIndices e).2)

noncomputable def reducedEnergy (x : Params) (g : Fin 9 → ℝ) : ℝ :=
  cosineEnergy (fun e k => (frequency e k : ℝ)) (conductance x) g

noncomputable def halfAngle (x : Params) : ℝ := Real.arcsin (x 5)

noncomputable def candidateGaps (x : Params) : Fin 9 → ℝ :=
  let h := halfAngle x
  ![2*h,2*h,2*Real.pi/3-4*h,2*h,2*h,2*Real.pi/3-4*h,2*h,2*h,2*Real.pi/3-4*h]

noncomputable def anchorAngles (x : Params) : Fin 9 → ℝ :=
  let h := halfAngle x
  ![-2*Real.pi/3-2*h,-2*Real.pi/3,-2*Real.pi/3+2*h,
    -2*h,0,2*h,2*Real.pi/3-2*h,2*Real.pi/3,2*Real.pi/3+2*h]

def halfAngleBounds : Interval.Bounds := ⟨341/1000,delta/2⟩

private theorem halfAngleLower_checked :
    RationalTrig.checkSinRadian (341/1000) (33/100) (34/100) = true := by
  native_decide

private theorem halfAngleUpper_checked :
    RationalTrig.checkSinRadian (delta/2) (36/100) (37/100) = true := by
  native_decide

private theorem halfAngleBox_checked :
    -1 ≤ (kktBounds 5).lo ∧ (kktBounds 5).hi ≤ 1 ∧
    0 ≤ halfAngleBounds.lo ∧ halfAngleBounds.lo ≤ halfAngleBounds.hi ∧
    halfAngleBounds.hi ≤ 3/2 ∧ (34/100 : ℚ) ≤ (kktBounds 5).lo ∧
    (kktBounds 5).hi ≤ (36/100 : ℚ) := by native_decide

theorem halfAngle_bounds (x : Params) (hx : RootBox x) :
    (341:ℝ)/1000 ≤ halfAngle x ∧ halfAngle x ≤ (delta:ℝ)/2 := by
  have h := ScalarTrigInterval.arcsin_contains (a:=kktBounds 5) (b:=halfAngleBounds) (x:=x 5)
    (33/100) (34/100) (36/100) (37/100)
    halfAngleLower_checked halfAngleUpper_checked halfAngleBox_checked (hx 5)
  simpa only [Interval.Contains, halfAngleBounds, halfAngle,
    Rat.cast_div, Rat.cast_ofNat] using h

theorem candidateGaps_admissible (x : Params) (hx : RootBox x) :
    Admissible (candidateGaps x) := by
  have hh := halfAngle_bounds x hx
  have hpiL := Real.pi_gt_three
  have hpiU := Real.pi_lt_d2
  constructor
  · intro i
    fin_cases i <;> dsimp [candidateGaps]
    all_goals constructor <;> norm_num [delta] at * <;> linarith
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [candidateGaps, Fin.succ,
      Exact.vecCons_eq_fastVecCons, Exact.fastVecCons]; ring

theorem candidate_phase_eq_angles (x : Params) (e : Fin 36) :
    phase (fun k => (frequency e k : ℝ)) (candidateGaps x) =
      anchorAngles x (pairIndices e).2-anchorAngles x (pairIndices e).1 := by
  fin_cases e <;>
    simp only [phase, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
    norm_num [frequency, pairIndices, candidateGaps, anchorAngles, Fin.succ,
      Exact.vecCons_eq_fastVecCons, Exact.fastVecCons] <;> ring

end DiskCovering.N12.Candidate
