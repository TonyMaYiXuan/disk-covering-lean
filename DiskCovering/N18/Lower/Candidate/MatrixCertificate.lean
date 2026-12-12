module

public import DiskCovering.N18.Lower.Candidate.DataMatrix
public import DiskCovering.N18.Lower.Candidate.DiagonalPositive
meta import DiskCovering.N18.Lower.Candidate.DataMatrix
meta import DiskCovering.N18.Lower.Candidate.DiagonalPositive

@[expose] public section

namespace DiskCovering.N18.Lower.Candidate.IsolationMatrix
open scoped BigOperators Matrix

def RQ : Matrix Coordinate Coordinate ℚ := fun i j =>
  (((DataMatrix.IsolationMatrix.Data.Rnum.getD i.val []).getD j.val 0 : ℤ) : ℚ)/10^12

def R : Matrix Coordinate Coordinate ℝ := fun i j => (RQ i j : ℝ)

def getBox (data : List (List Exact.Interval.Bounds)) (i j : Coordinate) : Exact.Interval.Bounds :=
  (data.getD i.val []).getD j.val (Exact.Interval.pointBounds 0)

def HBox := getBox DataMatrix.IsolationMatrix.Data.Hbounds
def HRBox := getBox DataMatrix.IsolationMatrix.Data.HRbounds
def CBox := getBox DataMatrix.IsolationMatrix.Data.Cbounds

def HRFormula (i j : Coordinate) : Exact.Interval.Bounds :=
  sumBounds fun k : Coordinate => Exact.Interval.scaleBounds (HBox i k) (RQ k j)

def CFormula (i j : Coordinate) : Exact.Interval.Bounds :=
  sumBounds fun k : Coordinate => Exact.Interval.scaleBounds (HRBox k j) (RQ k i)

def offUpper (i j : Coordinate) : ℚ := if i=j then 0 else Exact.Interval.absUpper (CBox i j)

def shapeCheck : Bool :=
  (List.finRange 90).all (fun i => (List.finRange 90).all (fun j =>
    decide (j < i → RQ i j = 0))) &&
  (List.finRange 90).all (fun i => decide (RQ i i ≠ 0))

private def rowsCheck (rows : List Coordinate)
    (computed advertised : Coordinate → Coordinate → Exact.Interval.Bounds) : Bool :=
  rows.all fun i => decide (∀ j, Exact.Interval.CheckSubset (computed i j) (advertised i j))

@[no_expose] def hCheck : Bool := rowsCheck (List.finRange 90) HFormula HBox
@[no_expose] def hrCheck : Bool := rowsCheck (List.finRange 90) HRFormula HRBox
@[no_expose] def cCheck : Bool := rowsCheck (List.finRange 90) CFormula CBox

def diagonalCheck : Bool :=
  (List.finRange 90).all fun i => decide ((∑ j, offUpper i j) < (CBox i i).lo)

/-- Every entry of the root-dependent matrix and both congruence products is
checked. The small outward tables accelerate exact evaluation but supply no
unproved equality or real matrix hypothesis. -/
def check : Bool := shapeCheck && hCheck && hrCheck && cCheck && diagonalCheck

private theorem getD_ofFn {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n) (fallback : α) :
    (Array.ofFn f).getD i.val fallback = f i := by
  simp [Array.getD_eq_getD_getElem?, i.isLt]

private def hRowsPrepared (rows : List Coordinate) : Bool :=
  let weights := Array.ofFn weightBox
  let grams := Array.ofFn gramWeightBox
  let derivatives := Array.ofFn fun (k : Constraint) => Array.ofFn (ABox k)
  let polynomials := Array.ofFn Root.constraint
  let savedH := Array.ofFn fun (i : Coordinate) => Array.ofFn (HBox i)
  let zero := Exact.Interval.pointBounds 0
  let empty : Root.Polynomial := ⟨0, [], []⟩
  let entry := fun (i j : Coordinate) =>
    Exact.Interval.subBounds
      (Exact.Interval.addBounds
        (sumBounds fun k : Constraint =>
          Exact.Interval.scaleBounds (weights.getD k.val zero)
            (((polynomials.getD k.val empty).quadratic.map fun t =>
              if t.1 = geometricIndex i ∧ t.2.1 = geometricIndex j then t.2.2 else 0).sum))
        (Exact.Interval.scaleBounds (sumBounds fun k : Constraint =>
          Exact.Interval.mulBounds
            (Exact.Interval.mulBounds (grams.getD k.val zero)
              ((derivatives.getD k.val #[]).getD i.val zero))
            ((derivatives.getD k.val #[]).getD j.val zero)) 400))
      (Exact.Interval.pointBounds (anchorPenalty i j))
  rowsCheck rows entry (fun i j => (savedH.getD i.val #[]).getD j.val zero)

private theorem hRowsPrepared_eq (rows : List Coordinate) :
    hRowsPrepared rows = rowsCheck rows HFormula HBox := by
  unfold hRowsPrepared
  refine congrArg₂ (rowsCheck rows) ?_ ?_
  · funext i j
    simp only [getD_ofFn, HFormula, MBox, quadraticCoefficient]
  · funext i j
    simp only [getD_ofFn]

private theorem rowsCheck_sound (computed advertised : Coordinate → Coordinate → Exact.Interval.Bounds)
    (h : rowsCheck (List.finRange 90) computed advertised = true) (i j : Coordinate) :
    Exact.Interval.CheckSubset (computed i j) (advertised i j) := by
  unfold rowsCheck at h
  have hrow := List.all_eq_true.mp h i (List.mem_finRange i)
  exact (of_decide_eq_true hrow) j

private def hCheckPrepared : Bool := hRowsPrepared (List.finRange 90)

private theorem hCheckPrepared_eq : hCheckPrepared = hCheck :=
  hRowsPrepared_eq (List.finRange 90)

private def hrRowsPrepared (rows : List Coordinate) : Bool :=
  let r := Array.ofFn fun (i : Coordinate) => Array.ofFn (RQ i)
  let h := Array.ofFn fun (i : Coordinate) => Array.ofFn (HBox i)
  let hr := Array.ofFn fun (i : Coordinate) => Array.ofFn (HRBox i)
  let zero := Exact.Interval.pointBounds 0
  rowsCheck rows
    (fun i j => sumBounds fun k : Coordinate => Exact.Interval.scaleBounds
      ((h.getD i.val #[]).getD k.val zero) ((r.getD k.val #[]).getD j.val 0))
    (fun i j => (hr.getD i.val #[]).getD j.val zero)

private theorem hrRowsPrepared_eq (rows : List Coordinate) :
    hrRowsPrepared rows = rowsCheck rows HRFormula HRBox := by
  unfold hrRowsPrepared
  refine congrArg₂ (rowsCheck rows) ?_ ?_
  · funext i j
    simp only [getD_ofFn, HRFormula]
  · funext i j
    simp only [getD_ofFn]

private def cRowsPrepared (rows : List Coordinate) : Bool :=
  let r := Array.ofFn fun (i : Coordinate) => Array.ofFn (RQ i)
  let hr := Array.ofFn fun (i : Coordinate) => Array.ofFn (HRBox i)
  let c := Array.ofFn fun (i : Coordinate) => Array.ofFn (CBox i)
  let zero := Exact.Interval.pointBounds 0
  rowsCheck rows
    (fun i j => sumBounds fun k : Coordinate => Exact.Interval.scaleBounds
      ((hr.getD k.val #[]).getD j.val zero) ((r.getD k.val #[]).getD i.val 0))
    (fun i j => (c.getD i.val #[]).getD j.val zero)

private theorem cRowsPrepared_eq (rows : List Coordinate) :
    cRowsPrepared rows = rowsCheck rows CFormula CBox := by
  unfold cRowsPrepared
  refine congrArg₂ (rowsCheck rows) ?_ ?_
  · funext i j
    simp only [getD_ofFn, CFormula]
  · funext i j
    simp only [getD_ofFn]

private def hrCheckPrepared : Bool := hrRowsPrepared (List.finRange 90)

private theorem hrCheckPrepared_eq : hrCheckPrepared = hrCheck :=
  hrRowsPrepared_eq (List.finRange 90)

private def cCheckPrepared : Bool := cRowsPrepared (List.finRange 90)

private theorem cCheckPrepared_eq : cCheckPrepared = cCheck :=
  cRowsPrepared_eq (List.finRange 90)

private def checkPrepared : Bool :=
  shapeCheck && hCheckPrepared && hrCheckPrepared && cCheckPrepared && diagonalCheck

private theorem checkPrepared_eq : checkPrepared = check := by
  rw [checkPrepared, hCheckPrepared_eq, hrCheckPrepared_eq, cCheckPrepared_eq]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem actual_check_prepared : checkPrepared = true := by native_decide

theorem actual_check : check = true := by
  rw [← checkPrepared_eq]
  exact actual_check_prepared

theorem checks :
    shapeCheck = true ∧ hCheck = true ∧ hrCheck = true ∧
    cCheck = true ∧ diagonalCheck = true := by
  have h := actual_check
  unfold check at h
  obtain ⟨h, hd⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hc⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hhr⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hshape, hh⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨hshape, hh, hhr, hc, hd⟩

theorem HBox_contains (i j : Coordinate) : Exact.Interval.Contains (HBox i j) (H i j) := by
  have h := checks.2.1
  unfold hCheck at h
  have hentry := rowsCheck_sound HFormula HBox h i j
  exact Exact.Interval.subset hentry (HFormula_contains i j)

theorem HRBox_contains (i j : Coordinate) :
    Exact.Interval.Contains (HRBox i j) ((H*R) i j) := by
  have h := checks.2.2.1
  unfold hrCheck at h
  have hentry := rowsCheck_sound HRFormula HRBox h i j
  apply Exact.Interval.subset hentry
  exact sumBounds_contains (fun k => Exact.Interval.scaleBounds_contains (HBox_contains i k) (RQ k j))

theorem CBox_contains (i j : Coordinate) :
    Exact.Interval.Contains (CBox i j) ((R.transpose*H*R) i j) := by
  have h := checks.2.2.2.1
  unfold cCheck at h
  have hentry := rowsCheck_sound CFormula CBox h i j
  apply Exact.Interval.subset hentry
  rw [Matrix.mul_assoc]
  change Exact.Interval.Contains (CFormula i j) (∑ k, (RQ k i : ℝ) * ((H*R) k j))
  apply sumBounds_contains
  intro k
  simpa only [mul_comm] using Exact.Interval.scaleBounds_contains (HRBox_contains k j) (RQ k i)

theorem R_isUnit : IsUnit R := by
  have h := checks.1
  unfold shapeCheck at h
  obtain ⟨htri, hdiag⟩ := Bool.and_eq_true_iff.mp h
  apply DiskCovering.N18.Lower.Candidate.DiagonalPositive.upperTriangular_isUnit R
  · intro i j hij
    have hi := List.all_eq_true.mp htri i (List.mem_finRange i)
    have hij' := List.all_eq_true.mp hi j (List.mem_finRange j)
    change (RQ i j : ℝ) = 0
    exact_mod_cast (of_decide_eq_true hij') hij
  · intro i
    have hi := List.all_eq_true.mp hdiag i (List.mem_finRange i)
    change (RQ i i : ℝ) ≠ 0
    exact_mod_cast of_decide_eq_true hi

theorem congruence_symmetric (i j : Coordinate) :
    (R.transpose*H*R) i j = (R.transpose*H*R) j i := by
  have ht : H.transpose=H := by
    ext i j
    exact H_symmetric j i
  have hc : (R.transpose*H*R).transpose=R.transpose*H*R := by
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,ht,Matrix.mul_assoc]
  exact (congrFun (congrFun hc i) j).symm

theorem congruence_dominant (i : Coordinate) :
    (∑ j, DiskCovering.N18.Lower.Candidate.DiagonalPositive.offAbs (R.transpose*H*R) i j) <
      (R.transpose*H*R) i i := by
  have h := checks.2.2.2.2
  unfold diagonalCheck at h
  have hdiag := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  have hpoint (j : Coordinate) :
      DiskCovering.N18.Lower.Candidate.DiagonalPositive.offAbs (R.transpose*H*R) i j ≤ (offUpper i j : ℝ) := by
    by_cases hij : i=j
    · simp [DiskCovering.N18.Lower.Candidate.DiagonalPositive.offAbs,offUpper,hij]
    · simpa only [DiskCovering.N18.Lower.Candidate.DiagonalPositive.offAbs,offUpper,ite_eq_right hij] using
        Exact.Interval.absUpper_sound (CBox_contains i j)
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpoint j)
  have hstrict : (∑ j, (offUpper i j : ℝ)) < ((CBox i i).lo : ℝ) := by
    exact_mod_cast hdiag
  exact (hsum.trans_lt hstrict).trans_le (CBox_contains i i).1

/-- The actual 90-dimensional same-root coercive matrix is strictly positive
on every nonzero displacement, including arbitrary unbounded free-node
displacements.  Only the later scalar argument limits anchor motion. -/
theorem positive (d : Coordinate → ℝ) (hd : d ≠ 0) :
    0 < DiskCovering.N18.Lower.Candidate.DiagonalPositive.qform H d :=
  DiskCovering.N18.Lower.Candidate.DiagonalPositive.congruence_positive H R R_isUnit
    congruence_symmetric congruence_dominant d hd

end DiskCovering.N18.Lower.Candidate.IsolationMatrix
