module

public import DiskCovering.N18.Root.Data
public import DiskCovering.N18.Root.ThresholdBounds

@[expose] public section

/-! The executable root certificate uses only rational arithmetic.  Its
residual and derivative bounds are recomputed from the actual KKT system,
not imported from `root18_verified.json`. -/

namespace DiskCovering.N18.Root
open scoped BigOperators

def correctionQ (i : Dim) : ℚ := ∑ k : Dim, YQ i k * Fq x0Q k

def residualQ (i j : Dim) : ℚ :=
  (if i = j then 1 else 0) - ∑ k : Dim, YQ i k * jacobianQ x0Q k j

def residualRowQ (i : Dim) : ℚ := ∑ j : Dim, |residualQ i j|

def curvatureQ (i : Dim) : ℚ := (system i).curvature

def transformedCurvatureQ (i : Dim) : ℚ :=
  ∑ k : Dim, |YQ i k| * curvatureQ k

/-- A fixed rational Lipschitz bound avoids a noncomputable maximum when
passing the certificate to the complete-metric-space theorem. -/
def lipschitzBound : ℚ := 1 / 100

def boxCheckRows (residual curvature correction : Dim → ℚ) (r : ℚ) : Bool :=
  decide (0 < r) && decide (0 ≤ lipschitzBound ∧ lipschitzBound < 1) &&
  (List.finRange 174).all (fun i =>
    decide (residual i + r * curvature i ≤ lipschitzBound) &&
    decide (|correction i| + lipschitzBound * r < r))

def boxCheck (r : ℚ) : Bool :=
  boxCheckRows residualRowQ transformedCurvatureQ correctionQ r

/-- The squared-radius and multiplier inequalities use the smaller box. -/
def rangeCheck : Bool :=
  decide (0 < x0Q radiusIndex - innerRadius) &&
  decide (x0Q radiusIndex + innerRadius < thresholdU^2) &&
  decide (x0Q radiusIndex + innerRadius < 1) &&
  (List.finRange 72).all (fun i =>
    decide (0 < x0Q ⟨91+i.val,by omega⟩ - innerRadius)) &&
  (List.finRange 11).all (fun i =>
    decide (-(7/625 : ℚ) < x0Q ⟨163+i.val,by omega⟩ - innerRadius) &&
    decide (x0Q ⟨163+i.val,by omega⟩ + innerRadius < 0))

namespace Certificate

def correction (c : Certificate) (i : Dim) : ℚ :=
  ∑ k : Dim, c.matrixQ i k * Fq c.centerQ k

def residualRow (c : Certificate) (i : Dim) : ℚ :=
  ∑ j : Dim, |(if i=j then 1 else 0)-
    ∑ k : Dim, c.matrixQ i k*jacobianQ c.centerQ k j|

def transformedCurvature (c : Certificate) (i : Dim) : ℚ :=
  ∑ k : Dim, |c.matrixQ i k| * curvatureQ k

def boxCheck (c : Certificate) (r : ℚ) : Bool :=
  boxCheckRows c.residualRow c.transformedCurvature c.correction r

def rangeCheck (c : Certificate) : Bool :=
  decide (0 < c.centerQ radiusIndex-innerRadius) &&
  decide (c.centerQ radiusIndex+innerRadius < thresholdU^2) &&
  decide (c.centerQ radiusIndex+innerRadius < 1) &&
  (List.finRange 72).all (fun i =>
    decide (0 < c.centerQ ⟨91+i.val,by omega⟩-innerRadius)) &&
  (List.finRange 11).all (fun i =>
    decide (-(7/625 : ℚ) < c.centerQ ⟨163+i.val,by omega⟩-innerRadius) &&
    decide (c.centerQ ⟨163+i.val,by omega⟩+innerRadius < 0))

end Certificate

/-- A pure checker on arbitrary finite certificate data. Invalid lengths
are rejected, so total array lookup defaults cannot certify truncated data. -/
def check (c : Certificate) : Bool :=
  c.shapeCheck && c.boxCheck outerRadius && c.boxCheck innerRadius && c.rangeCheck

theorem actual_boxCheck_binding (r : ℚ) : actual.boxCheck r = boxCheck r := rfl
theorem actual_rangeCheck_binding : actual.rangeCheck = rangeCheck := rfl

theorem boxCheck_sound {r : ℚ} (h : boxCheck r = true) :
    0 < r ∧ 0 ≤ lipschitzBound ∧ lipschitzBound < 1 ∧
    (∀ i, residualRowQ i + r * transformedCurvatureQ i ≤ lipschitzBound) ∧
    (∀ i, |correctionQ i| + lipschitzBound * r < r) := by
  simp only [boxCheck, boxCheckRows, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, true_implies] at h
  rcases h with ⟨⟨hr,hq⟩,hrows⟩
  exact ⟨hr,hq.1,hq.2,fun i => (hrows i).1,fun i => (hrows i).2⟩

end DiskCovering.N18.Root
