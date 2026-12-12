module

public import DiskCovering.N27.Upper.ContactOrbits
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import DiskCovering.N27.Lower.Energy.ConormalLift

@[expose] public section

section
/-!
# A polynomial contact chart for the exact stress lift

The variables are nine fixed-axis center coordinates, seven coordinates
of the five witness orbits, four coordinates of the two non-fixed anchor
orbits, and the radius.  Keeping both anchor coordinates adds two unit
circle equations and avoids square-root branches or inverse angles.
There are seventeen rod orbits and two circle equations in 21 variables.
The source five-parameter chart satisfies sixteen structural equations;
the other three equations are exactly the source's f1, f2 and f3.
-/
namespace DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart
open DiskCovering.N27.Upper (c0 c0_norm c0_norm_ne_zero c2 c2_formula c2_norm_ne_zero closureCompact den_is_c0_norm direction_norm pWitness pWitness_contact19 q0_contact q14 q14_coordinates q2 reflectedQ reflection reflection_closure reflection_distance reflection_norm representative2_contact20 representative2_contact3 representative3_contact15 representative3_contact19 representative4_contact15 representative4_contact18 representativeWitness weightedDist)
open Geometry.Basic (vadd vsmul)
noncomputable section
open DiskCovering.N27.Upper.Configuration Root.Chart
open scoped BigOperators

abbrev Ambient := Fin 21 → ℝ
abbrev Equation := Fin 19

def center0 (x : Ambient) : Point := (x 0,x 1)
def center2 (x : Ambient) : Point := (x 2,x 3)
def center3 (x : Ambient) : Point := (-x 4/2,-x 4/2)
def center14 (x : Ambient) : Point := (x 2,-x 3)
def center15 (x : Ambient) : Point := (-x 5/2,x 5/2)
def center18 (x : Ambient) : Point := (x 6,x 7)
def center19 (x : Ambient) : Point := (x 8,0)
def center20 (x : Ambient) : Point := (x 6,-x 7)

def witness (x : Ambient) : Fin 5 → Point := ![
  (x 9,x 10), (x 11,x 12), (-x 13/2,-x 13/2),
  (x 14,0), (x 15/2,-x 15/2)]

def anchor14 (x : Ambient) : Point := (x 16,x 17)
def anchor2 (x : Ambient) : Point := (x 18,x 19)

def constraints (x : Ambient) : Equation → ℝ := (Matrix.vecCons (weightedDist (witness x 0) (center0 x) - (x 20)^2) (Matrix.vecCons (weightedDist (witness x 0) (center18 x) - (x 20)^2) (Matrix.vecCons (weightedDist (witness x 0) (center14 x) - (x 20)^2) (Matrix.vecCons (weightedDist (witness x 1) (center0 x) - (x 20)^2) (Matrix.vecCons (weightedDist (witness x 1) (center18 x) - (x 20)^2) (Matrix.vecCons (weightedDist (witness x 1) (center19 x) - (x 20)^2) (Matrix.vecCons (weightedDist (witness x 2) (center3 x) - (x 20)^2) (Matrix.vecCons (weightedDist (witness x 2) (center20 x) - (x 20)^2) (Matrix.vecCons (weightedDist (witness x 3) (center15 x) - (x 20)^2) (Matrix.vecCons (weightedDist (witness x 3) (center19 x) - (x 20)^2) (Matrix.vecCons (weightedDist (witness x 4) (center15 x) - (x 20)^2) (Matrix.vecCons (weightedDist (witness x 4) (center18 x) - (x 20)^2) (Matrix.vecCons (weightedDist (1,0) (center0 x) - (x 20)^2) (Matrix.vecCons (weightedDist (anchor14 x) (center0 x) - (x 20)^2) (Matrix.vecCons (weightedDist (anchor14 x) (center14 x) - (x 20)^2) (Matrix.vecCons (weightedDist (anchor2 x) (center2 x) - (x 20)^2) (Matrix.vecCons (weightedDist (anchor2 x) (center3 x) - (x 20)^2) (Matrix.vecCons (weightedNorm (anchor14 x) - 1) (Matrix.vecCons (weightedNorm (anchor2 x) - 1) Matrix.vecEmpty)))))))))))))))))))

def chartMap (z : Root.Vector) : Ambient := (Matrix.vecCons (a z) (Matrix.vecCons (b z) (Matrix.vecCons (c z) (Matrix.vecCons (d z) (Matrix.vecCons (e z) (Matrix.vecCons (f z) (Matrix.vecCons (g z) (Matrix.vecCons (h z) (Matrix.vecCons (j z) (Matrix.vecCons ((representativeWitness z 0).1) (Matrix.vecCons ((representativeWitness z 0).2) (Matrix.vecCons ((representativeWitness z 1).1) (Matrix.vecCons ((representativeWitness z 1).2) (Matrix.vecCons (e z+z 4) (Matrix.vecCons (j z-z 4) (Matrix.vecCons (z 4-f z) (Matrix.vecCons ((q14 z).1) (Matrix.vecCons ((q14 z).2) (Matrix.vecCons ((q2 z).1) (Matrix.vecCons ((q2 z).2) (Matrix.vecCons (z 4) Matrix.vecEmpty)))))))))))))))))))))

def actualResidual (z : Root.Vector) : Equation → ℝ := (Matrix.vecCons (weightedDist (representativeWitness z 0) (weightedCenters z 0) - (z 4)^2) (Matrix.vecCons (weightedDist (representativeWitness z 0) (weightedCenters z 18) - (z 4)^2) (Matrix.vecCons (weightedDist (representativeWitness z 0) (weightedCenters z 14) - (z 4)^2) (Matrix.vecCons (weightedDist (representativeWitness z 1) (weightedCenters z 0) - (z 4)^2) (Matrix.vecCons (weightedDist (representativeWitness z 1) (weightedCenters z 18) - (z 4)^2) (Matrix.vecCons (weightedDist (representativeWitness z 1) (weightedCenters z 19) - (z 4)^2) (Matrix.vecCons (weightedDist (representativeWitness z 2) (weightedCenters z 3) - (z 4)^2) (Matrix.vecCons (weightedDist (representativeWitness z 2) (weightedCenters z 20) - (z 4)^2) (Matrix.vecCons (weightedDist (representativeWitness z 3) (weightedCenters z 15) - (z 4)^2) (Matrix.vecCons (weightedDist (representativeWitness z 3) (weightedCenters z 19) - (z 4)^2) (Matrix.vecCons (weightedDist (representativeWitness z 4) (weightedCenters z 15) - (z 4)^2) (Matrix.vecCons (weightedDist (representativeWitness z 4) (weightedCenters z 18) - (z 4)^2) (Matrix.vecCons (weightedDist (1,0) (c0 z) - (z 4)^2) (Matrix.vecCons (weightedDist (q14 z) (c0 z) - (z 4)^2) (Matrix.vecCons (weightedDist (q14 z) (weightedCenters z 14) - (z 4)^2) (Matrix.vecCons (weightedDist (q2 z) (c2 z) - (z 4)^2) (Matrix.vecCons (weightedDist (q2 z) (weightedCenters z 3) - (z 4)^2) (Matrix.vecCons (weightedNorm (q14 z) - 1) (Matrix.vecCons (weightedNorm (q2 z) - 1) Matrix.vecEmpty)))))))))))))))))))

theorem constraints_chart (z : Root.Vector) :
    constraints (chartMap z) = actualResidual z := by
  ext k
  fin_cases k <;>
    simp [constraints,chartMap,actualResidual,center0,center2,center3,
      center14,center15,center18,center19,center20,witness,anchor14,anchor2,
      representativeWitness,weightedCenters,c0,c2,weightedDist,weightedNorm,
      weightedDot] <;> ring

def Regular (z : Root.Vector) : Prop :=
  weightedNorm (c0 z) ≠ 0 ∧ weightedNorm (c2 z) ≠ 0

theorem regular_of_root {z : Root.Vector} (hz : Root.IsRoot z) : Regular z :=
  ⟨c0_norm_ne_zero hz,c2_norm_ne_zero hz⟩

def n0 (z : Root.Vector) : ℝ := weightedNorm (c0 z)
def n2 (z : Root.Vector) : ℝ := weightedNorm (c2 z)
def scale (z : Root.Vector) : ℝ := n0 z*n2 z

def closureFactor (z : Root.Vector) : ℝ :=
  1+(z 4)^2*((outer z)^2-1)+
    2*z 4*weightedDot (K z) (reflectedQ z)

theorem actualResidual_zero (z : Root.Vector) :
    actualResidual z 0 = (z 4)^2*f1 z := by
  calc
    _ = weightedDist (pWitness z) (weightedCenters z 18)-(z 4)^2 := by
      simp only [actualResidual,representativeWitness,weightedCenters,pWitness,
        weightedDist,Matrix.cons_val]
      ring
    _ = (z 4)^2*(weightedNorm (unit (z 2))+f1 z-1) := by
      simp only [pWitness,weightedCenters,P,g,h,f1,weightedDist,weightedNorm,
        weightedDot]
      ring
    _ = _ := by rw [unit_norm]; ring

theorem actualResidual_one (z : Root.Vector) : actualResidual z 1 = f2 z := by
  calc
    _ = weightedDist (pWitness z) (weightedCenters z 0)-(z 4)^2 := by
      simp only [actualResidual,representativeWitness,weightedCenters,pWitness,
        weightedDist,Matrix.cons_val]
      ring
    _ = f2 z+(z 4)^2*(weightedNorm (unit (z 3))-1) := by
      simp only [pWitness,weightedCenters,a,b,f2,weightedDist,weightedNorm,
        weightedDot]
      ring
    _ = _ := by rw [unit_norm]; ring

theorem actualResidual_three (z : Root.Vector) :
    actualResidual z 3 = actualResidual z 1 := by
  simp only [actualResidual,representativeWitness,weightedCenters,weightedDist,
    Matrix.cons_val]
  ring

theorem actualResidual_four (z : Root.Vector) :
    actualResidual z 4 = actualResidual z 0 := by
  simp only [actualResidual,representativeWitness,weightedCenters,weightedDist,
    Matrix.cons_val]
  ring

theorem actualResidual_fourteen (z : Root.Vector) :
    actualResidual z 14 = actualResidual z 0 := by
  calc
    _ = weightedDist (pWitness z) (weightedCenters z 18)-(z 4)^2 := by
      rw [show actualResidual z 14 =
        weightedDist (q14 z) (weightedCenters z 14)-(z 4)^2 from rfl,
        q14_coordinates]
      simp only [weightedCenters,pWitness,c,d,g,h,P,weightedDist]
      ring
    _ = _ := by
      simp only [actualResidual,representativeWitness,weightedCenters,pWitness,
        weightedDist,Matrix.cons_val]
      ring

theorem q14_unit_regular {z : Root.Vector} (hz : Regular z) :
    weightedNorm (q14 z) = 1 := by
  rw [q14,reflection_norm _ _ hz.1]
  norm_num [weightedNorm,weightedDot]

theorem reflectedQ_unit_regular {z : Root.Vector} (hz : Regular z) :
    weightedNorm (reflectedQ z) = 1 := by
  have h : weightedNorm (reflectedQ z) = weightedNorm (q14 z) := by
    dsimp [reflectedQ,weightedNorm,weightedDot]
    ring
  rw [h,q14_unit_regular hz]

theorem actualResidual_fifteen {z : Root.Vector} (hz : Regular z) :
    actualResidual z 15 = actualResidual z 0 := by
  rw [actualResidual_zero]
  change weightedDist (reflection (c2 z) (reflectedQ z)) (c2 z)-(z 4)^2 = _
  rw [reflection_distance _ _ hz.2,c2_formula]
  calc
    _ = (z 4)^2*(weightedNorm (direction z)-1) := by
      dsimp [weightedDist,vadd,vsmul,weightedNorm,weightedDot]
      ring
    _ = _ := by rw [direction_norm]; ring

/-- Ten rod equations and the two unit-circle equations are identities
on the regular chart, before imposing any of f1, f2 or f3. -/
theorem actualResidual_structural_zero {z : Root.Vector} (hz : Regular z) :
    ∀ i : Fin 12, actualResidual z (![2,5,6,7,8,9,10,11,12,13,17,18] i) = 0 := by
  intro i
  fin_cases i
  · change weightedDist (representativeWitness z 0) (weightedCenters z 14)-(z 4)^2 = 0
    have he : weightedDist (representativeWitness z 0) (weightedCenters z 14) =
        weightedDist (q14 z) (c0 z) := by
      rw [q14_coordinates]
      simp only [representativeWitness,weightedCenters,c0,c,d,g,h,P,weightedDist,
        Matrix.cons_val]
      ring
    rw [he,q14,reflection_distance _ _ hz.1,q0_contact,sub_self]
  · change weightedDist (pWitness z) (weightedCenters z 19)-(z 4)^2 = 0
    rw [pWitness_contact19,sub_self]
  · exact sub_eq_zero.mpr (representative2_contact3 z)
  · exact sub_eq_zero.mpr (representative2_contact20 z)
  · exact sub_eq_zero.mpr (representative3_contact15 z)
  · exact sub_eq_zero.mpr (representative3_contact19 z)
  · exact sub_eq_zero.mpr (representative4_contact15 z)
  · exact sub_eq_zero.mpr (representative4_contact18 z)
  · exact sub_eq_zero.mpr (q0_contact z)
  · change weightedDist (q14 z) (c0 z)-(z 4)^2 = 0
    rw [q14,reflection_distance _ _ hz.1,q0_contact,sub_self]
  · exact sub_eq_zero.mpr (q14_unit_regular hz)
  · change weightedNorm (reflection (c2 z) (reflectedQ z))-1 = 0
    rw [reflection_norm _ _ hz.2,reflectedQ_unit_regular hz,sub_self]

theorem qnum_scaled_regular {z : Root.Vector} (hz : Regular z) :
    qnum z = vsmul (n0 z) (reflectedQ z) := by
  have hn : reflectionDen z ≠ 0 := by rw [← c0_norm]; exact hz.1
  rw [n0,c0_norm,reflectedQ,q14_coordinates]
  ext <;> simp only [qnum,vsmul,reflectedX,reflectedY]
  all_goals field_simp [hn]
  all_goals dsimp [reflectionDen,a,b]
  all_goals ring

theorem f3_compact_regular {z : Root.Vector} (hz : Regular z) :
    f3 z = n0 z*closureCompact (z 4) (outer z)
      (weightedDot (reflectedQ z) (direction z))
      (weightedDot (K z) (reflectedQ z)) (weightedDot (K z) (direction z)) := by
  simp only [f3,qd,kq,kd,den_is_c0_norm,qnum_scaled_regular hz]
  dsimp [n0,closureCompact,weightedDot,vsmul]
  ring

theorem actualResidual_sixteen {z : Root.Vector} (hz : Regular z) :
    scale z*actualResidual z 16 - n0 z*closureFactor z*actualResidual z 0 = f3 z := by
  have hK : weightedNorm (K z) = (outer z)^2 := by
    dsimp [K,weightedNorm,weightedDot]
    ring
  have he := reflection_closure (reflectedQ z) (direction z) (K z)
    (z 4) (outer z) (f1 z) (reflectedQ_unit_regular hz)
    (direction_norm z) hK (by rw [← c2_formula]; exact hz.2)
  rw [← c2_formula] at he
  have hc : weightedCenters z 3 = vsmul (z 4) (K z) := by
    ext <;> simp [weightedCenters,vsmul,K,e] <;> ring
  have hf := f3_compact_regular hz
  rw [actualResidual_zero]
  change n0 z*n2 z*(weightedDist (q2 z) (weightedCenters z 3)-(z 4)^2) -
    n0 z*closureFactor z*((z 4)^2*f1 z) = f3 z
  rw [hc]
  dsimp only [n2,closureFactor]
  calc
    _ = n0 z*(weightedNorm (c2 z)*
        (weightedDist (reflection (c2 z) (reflectedQ z)) (vsmul (z 4) (K z))-(z 4)^2) -
        (1+(z 4)^2*((outer z)^2-1)+2*z 4*weightedDot (K z) (reflectedQ z))*
          (z 4)^2*f1 z) := by rw [q2]; dsimp only [reflectedQ]; ring
    _ = n0 z*closureCompact (z 4) (outer z)
        (weightedDot (reflectedQ z) (direction z))
        (weightedDot (K z) (reflectedQ z))
        (weightedDot (K z) (direction z)) := by rw [he]; ring
    _ = _ := hf.symm

def structural (x : Ambient) : Fin 16 → ℝ := (Matrix.vecCons (constraints x 2) (Matrix.vecCons (constraints x 5) (Matrix.vecCons (constraints x 6) (Matrix.vecCons (constraints x 7) (Matrix.vecCons (constraints x 8) (Matrix.vecCons (constraints x 9) (Matrix.vecCons (constraints x 10) (Matrix.vecCons (constraints x 11) (Matrix.vecCons (constraints x 12) (Matrix.vecCons (constraints x 13) (Matrix.vecCons (constraints x 17) (Matrix.vecCons (constraints x 18) (Matrix.vecCons (constraints x 3-constraints x 1) (Matrix.vecCons (constraints x 4-constraints x 0) (Matrix.vecCons (constraints x 14-constraints x 0) (Matrix.vecCons (constraints x 15-constraints x 0) Matrix.vecEmpty))))))))))))))))

theorem structural_chart_regular {z : Root.Vector} (hz : Regular z) :
    structural (chartMap z) = 0 := by
  ext i
  simp only [structural,constraints_chart]
  fin_cases i
  all_goals first
    | exact actualResidual_structural_zero hz 0
    | exact actualResidual_structural_zero hz 1
    | exact actualResidual_structural_zero hz 2
    | exact actualResidual_structural_zero hz 3
    | exact actualResidual_structural_zero hz 4
    | exact actualResidual_structural_zero hz 5
    | exact actualResidual_structural_zero hz 6
    | exact actualResidual_structural_zero hz 7
    | exact actualResidual_structural_zero hz 8
    | exact actualResidual_structural_zero hz 9
    | exact actualResidual_structural_zero hz 10
    | exact actualResidual_structural_zero hz 11
    | exact sub_eq_zero.mpr (actualResidual_three z)
    | exact sub_eq_zero.mpr (actualResidual_four z)
    | exact sub_eq_zero.mpr (actualResidual_fourteen z)
    | exact sub_eq_zero.mpr (actualResidual_fifteen hz)

/-- A global identity is more convenient to differentiate than a branch
assertion: the multiplier makes both exceptional denominator cases zero. -/
theorem structural_chart_scaled (z : Root.Vector) (i : Fin 16) :
    scale z*structural (chartMap z) i = 0 := by
  by_cases h0 : n0 z = 0
  · simp [scale,h0]
  by_cases h2 : n2 z = 0
  · simp [scale,h2]
  have hz : Regular z := ⟨h0,h2⟩
  rw [structural_chart_regular hz]
  simp

theorem third_constraint_scaled (z : Root.Vector) :
    scale z*(scale z*constraints (chartMap z) 16 -
      n0 z*closureFactor z*constraints (chartMap z) 0 - f3 z) = 0 := by
  by_cases h0 : n0 z = 0
  · simp [scale,h0]
  by_cases h2 : n2 z = 0
  · simp [scale,h2]
  rw [constraints_chart,actualResidual_sixteen ⟨h0,h2⟩,sub_self,mul_zero]

theorem scale_ne_zero {z : Root.Vector} (hz : Root.IsRoot z) : scale z ≠ 0 :=
  mul_ne_zero (regular_of_root hz).1 (regular_of_root hz).2

theorem constraints_zero_of_root {z : Root.Vector} (hz : Root.IsRoot z) :
    constraints (chartMap z) = 0 := by
  rw [constraints_chart]
  ext i
  have hf1 : f1 z = 0 := hz.levels_zero 0
  have hf2 : f2 z = 0 := hz.levels_zero 1
  have hf3 : f3 z = 0 := hz.levels_zero 2
  have h0 : actualResidual z 0 = 0 := by rw [actualResidual_zero,hf1,mul_zero]
  have h1 : actualResidual z 1 = 0 := by rw [actualResidual_one,hf2]
  have h16 : actualResidual z 16 = 0 := by
    have he := actualResidual_sixteen (regular_of_root hz)
    rw [h0,hf3,mul_zero,sub_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (scale_ne_zero hz)
  fin_cases i
  all_goals first
    | exact h0 | exact h1 | exact h16
    | exact actualResidual_structural_zero (regular_of_root hz) 0
    | exact actualResidual_structural_zero (regular_of_root hz) 1
    | exact actualResidual_structural_zero (regular_of_root hz) 2
    | exact actualResidual_structural_zero (regular_of_root hz) 3
    | exact actualResidual_structural_zero (regular_of_root hz) 4
    | exact actualResidual_structural_zero (regular_of_root hz) 5
    | exact actualResidual_structural_zero (regular_of_root hz) 6
    | exact actualResidual_structural_zero (regular_of_root hz) 7
    | exact actualResidual_structural_zero (regular_of_root hz) 8
    | exact actualResidual_structural_zero (regular_of_root hz) 9
    | exact actualResidual_structural_zero (regular_of_root hz) 10
    | exact actualResidual_structural_zero (regular_of_root hz) 11
    | exact (actualResidual_three z).trans h1
    | exact (actualResidual_four z).trans h0
    | exact (actualResidual_fourteen z).trans h0
    | exact (actualResidual_fifteen (regular_of_root hz)).trans h0

end
end DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart
end

section
/-! The source-to-ambient stress lift has only finite-dimensional linear
algebra hypotheses. Keep the N27 compatibility entry point while reusing
that theorem from the common energy layer. The actual root, tangent,
structural matrices and their certified ranks are supplied in
`Upper.StressStationarity`. -/
namespace DiskCovering.N27.Lower.Candidate.Stress.Upper.StressLift

export DiskCovering.N27.Lower.Energy.ConormalLift (conormal_lift stationarity_lift)

end DiskCovering.N27.Lower.Candidate.Stress.Upper.StressLift
end
