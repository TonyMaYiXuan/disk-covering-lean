module

public import DiskCovering.N18.Root.KKT
public import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.N18.Root.KKT
meta import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

namespace DiskCovering.N18.Lower.Candidate.IsolationMatrix
open scoped BigOperators Matrix

abbrev Coordinate := Fin 90
abbrev Constraint := Fin 83

def geometricIndex (i : Coordinate) : Root.Dim := ⟨i.val,by omega⟩
def multiplierIndex (k : Constraint) : Root.Dim := ⟨91+k.val,by omega⟩

def rootInterval (i : Root.Dim) : Exact.Interval.Bounds :=
  ⟨Root.x0Q i-Root.innerRadius,Root.x0Q i+Root.innerRadius⟩

theorem rootInterval_contains (i : Root.Dim) :
    Exact.Interval.Contains (rootInterval i) (Root.vector i) := by
  simpa [rootInterval,Exact.Interval.Contains] using Root.coordinate_bounds i

def sumBounds {n : ℕ} (f : Fin n → Exact.Interval.Bounds) : Exact.Interval.Bounds :=
  ⟨∑ i, (f i).lo, ∑ i, (f i).hi⟩

theorem sumBounds_contains {n : ℕ} {f : Fin n → Exact.Interval.Bounds} {x : Fin n → ℝ}
    (h : ∀ i, Exact.Interval.Contains (f i) (x i)) :
    Exact.Interval.Contains (sumBounds f) (∑ i, x i) := by
  constructor
  · simpa only [sumBounds,Rat.cast_sum] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (h i).1)
  · simpa only [sumBounds,Rat.cast_sum] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (h i).2)

def listSumBounds : List Exact.Interval.Bounds → Exact.Interval.Bounds
  | [] => Exact.Interval.pointBounds 0
  | b :: bs => Exact.Interval.addBounds b (listSumBounds bs)

theorem listSumBounds_contains {α : Type*} (l : List α)
    (f : α → Exact.Interval.Bounds) (x : α → ℝ)
    (h : ∀ a ∈ l, Exact.Interval.Contains (f a) (x a)) :
    Exact.Interval.Contains (listSumBounds (l.map f)) (l.map x).sum := by
  induction l with
  | nil => simpa [listSumBounds] using Exact.Interval.pointBounds_contains 0
  | cons a l ih =>
      simpa only [List.map_cons,List.sum_cons,listSumBounds] using
        Exact.Interval.addBounds_contains (h a (by simp))
          (ih (fun b hb => h b (by simp [hb])))

/-- Literal coefficient of x_i x_j in the actual squared-distance or unit
anchor constraint, rather than a separately supplied Hessian. -/
def quadraticCoefficient (k : Constraint) (i j : Coordinate) : ℚ :=
  ((Root.constraint k).quadratic.map fun t =>
    if t.1 = geometricIndex i ∧ t.2.1 = geometricIndex j then t.2.2 else 0).sum

def derivativeBounds (p : Root.Polynomial) (j : Root.Dim) : Exact.Interval.Bounds :=
  Exact.Interval.addBounds
    (Exact.Interval.pointBounds ((p.linear.map fun t => if t.1=j then t.2 else 0).sum))
    (listSumBounds (p.quadratic.map fun t =>
      Exact.Interval.addBounds
        (if t.1=j then Exact.Interval.scaleBounds (rootInterval t.2.1) t.2.2
          else Exact.Interval.pointBounds 0)
        (if t.2.1=j then Exact.Interval.scaleBounds (rootInterval t.1) t.2.2
          else Exact.Interval.pointBounds 0)))

theorem derivativeBounds_contains (p : Root.Polynomial) (j : Root.Dim) :
    Exact.Interval.Contains (derivativeBounds p j) (p.derivative Root.vector j) := by
  apply Exact.Interval.addBounds_contains
  · simpa [Root.Polynomial.derivative,Rat.cast_list_sum,List.map_map,
      Function.comp_def,apply_ite] using
      Exact.Interval.pointBounds_contains ((p.linear.map fun t => if t.1=j then t.2 else 0).sum)
  · apply listSumBounds_contains
    intro t _
    apply Exact.Interval.addBounds_contains
    · by_cases h : t.1=j
      · simpa only [ite_eq_left h,mul_comm] using
          Exact.Interval.scaleBounds_contains (rootInterval_contains t.2.1) t.2.2
      · simpa only [ite_eq_right h, Rat.cast_zero] using Exact.Interval.pointBounds_contains (0 : ℚ)
    · by_cases h : t.2.1=j
      · simpa only [ite_eq_left h,mul_comm] using
          Exact.Interval.scaleBounds_contains (rootInterval_contains t.1) t.2.2
      · simpa only [ite_eq_right h, Rat.cast_zero] using Exact.Interval.pointBounds_contains (0 : ℚ)

noncomputable def A (k : Constraint) (i : Coordinate) : ℝ :=
  (Root.constraint k).derivative Root.vector (geometricIndex i)

def ABox (k : Constraint) (i : Coordinate) : Exact.Interval.Bounds :=
  derivativeBounds (Root.constraint k) (geometricIndex i)

theorem ABox_contains (k : Constraint) (i : Coordinate) : Exact.Interval.Contains (ABox k i) (A k i) :=
  derivativeBounds_contains _ _

noncomputable def weight (k : Constraint) : ℝ := Root.vector (multiplierIndex k)

def weightBox (k : Constraint) : Exact.Interval.Bounds := rootInterval (multiplierIndex k)

noncomputable def gramWeight (k : Constraint) : ℝ :=
  if k.val < 72 then (weight k)^2 else (7/625 : ℝ)^2

def gramWeightBox (k : Constraint) : Exact.Interval.Bounds :=
  if k.val < 72 then Exact.Interval.mulBounds (weightBox k) (weightBox k)
  else Exact.Interval.pointBounds ((7/625 : ℚ)^2)

theorem gramWeightBox_contains (k : Constraint) :
    Exact.Interval.Contains (gramWeightBox k) (gramWeight k) := by
  by_cases h : k.val < 72
  · simpa only [gramWeightBox,gramWeight,ite_eq_left h,pow_two,weightBox,weight] using
      Exact.Interval.mulBounds_contains (rootInterval_contains (multiplierIndex k))
        (rootInterval_contains (multiplierIndex k))
  · simp only [gramWeightBox,gramWeight,ite_eq_right h]
    convert Exact.Interval.pointBounds_contains ((7 / 625 : ℚ)^2) using 1
    norm_num

noncomputable def M : Matrix Coordinate Coordinate ℝ := fun i j =>
  ∑ k : Constraint, weight k * (quadraticCoefficient k i j : ℝ)

def MBox (i j : Coordinate) : Exact.Interval.Bounds := sumBounds fun k : Constraint =>
  Exact.Interval.scaleBounds (weightBox k) (quadraticCoefficient k i j)

theorem MBox_contains (i j : Coordinate) : Exact.Interval.Contains (MBox i j) (M i j) :=
  sumBounds_contains (fun k => Exact.Interval.scaleBounds_contains
    (rootInterval_contains (multiplierIndex k)) _)

def anchorPenalty (i j : Coordinate) : ℚ :=
  if i=j ∧ i.val<22 then 69/50000 else 0

noncomputable def H : Matrix Coordinate Coordinate ℝ := fun i j =>
  M i j + 400*(∑ k : Constraint, gramWeight k*A k i*A k j) - (anchorPenalty i j : ℝ)

def HFormula (i j : Coordinate) : Exact.Interval.Bounds :=
  Exact.Interval.subBounds
    (Exact.Interval.addBounds (MBox i j)
      (Exact.Interval.scaleBounds (sumBounds fun k : Constraint =>
        Exact.Interval.mulBounds (Exact.Interval.mulBounds (gramWeightBox k) (ABox k i)) (ABox k j)) 400))
    (Exact.Interval.pointBounds (anchorPenalty i j))

theorem HFormula_contains (i j : Coordinate) : Exact.Interval.Contains (HFormula i j) (H i j) := by
  apply Exact.Interval.subBounds_contains
  · apply Exact.Interval.addBounds_contains (MBox_contains i j)
    simpa only [Rat.cast_ofNat,mul_comm] using
      Exact.Interval.scaleBounds_contains
        (sumBounds_contains (fun k => Exact.Interval.mulBounds_contains
          (Exact.Interval.mulBounds_contains (gramWeightBox_contains k) (ABox_contains k i))
          (ABox_contains k j))) (400 : ℚ)
  · exact Exact.Interval.pointBounds_contains _

private def symmetryCheck (coeff : Constraint → Coordinate → Coordinate → ℚ) : Bool :=
  decide (∀ k i j, coeff k i j = coeff k j i)

private theorem symmetryCheck_sound (coeff : Constraint → Coordinate → Coordinate → ℚ)
    (h : symmetryCheck coeff = true) : ∀ k i j, coeff k i j = coeff k j i := by
  unfold symmetryCheck at h
  exact of_decide_eq_true h

@[no_expose] def polynomialSymmetryCheck : Bool := symmetryCheck quadraticCoefficient

set_option maxHeartbeats 0 in
theorem polynomialSymmetry_check : polynomialSymmetryCheck = true := by native_decide

theorem H_symmetric (i j : Coordinate) : H i j = H j i := by
  have hcheck := polynomialSymmetry_check
  unfold polynomialSymmetryCheck at hcheck
  have hs := symmetryCheck_sound quadraticCoefficient hcheck
  have hM : M i j = M j i := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hs k i j]
  have hG : (∑ k : Constraint, gramWeight k*A k i*A k j) =
      ∑ k : Constraint, gramWeight k*A k j*A k i := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hP : anchorPenalty i j = anchorPenalty j i := by
    by_cases h : i=j
    · subst j
      rfl
    · simp [anchorPenalty,h,Ne.symm h]
  simp only [H,hM,hG,hP]

end DiskCovering.N18.Lower.Candidate.IsolationMatrix
