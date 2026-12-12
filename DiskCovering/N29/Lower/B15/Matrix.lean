module

public import DiskCovering.N29.Lower.Classification.ArcLength
public import DiskCovering.Energy.Graph.JointQuadraticForm
public import DiskCovering.Exact.Matrix.RationalLDL
meta import DiskCovering.N29.Lower.Classification.ArcLength
meta import DiskCovering.Energy.Graph.JointQuadraticForm
meta import DiskCovering.Exact.Matrix.RationalLDL

@[expose] public section

/-! Original small-count form on the fifteen handovers followed by the
fifteen owner sites. Its real form is exactly the 8·10^7 scaling used by
the integer certificate, on the thirty x then thirty y coordinates. -/
namespace DiskCovering.N29.Lower.B15.Classification.FifteenMatrix
open DiskCovering.N29.Lower.Classification (cycleNext)
open Geometry.Basic (cross sqNorm)
open Energy.Graph.JointQuadraticForm
open scoped BigOperators Matrix

abbrev R := Fin 60 → ℚ
abbrev M := Matrix (Fin 60) (Fin 60) ℚ

def position (o : Bool) (i : Fin 15) : Fin 30 := if o then ⟨15+i.val,by omega⟩ else ⟨i.val,by omega⟩
def ix (y : Bool) (a : Fin 30) : Fin 60 := if y then ⟨30+a.val,by omega⟩ else ⟨a.val,by omega⟩
def basis (y : Bool) (a : Fin 30) : R := fun k => if k=ix y a then 1 else 0

def norm (a : Fin 30) : M := fun i j => outer (basis false a) (basis false a) i j +
  outer (basis true a) (basis true a) i j
def det (a b : Fin 30) : M := fun i j => symOuter (basis false a) (basis true b) i j -
  symOuter (basis true a) (basis false b) i j
def dist (a b : Fin 30) : M :=
  let x := fun k => basis false a k-basis false b k
  let y := fun k => basis true a k-basis true b k
  fun i j => outer x x i j+outer y y i j

def row (k : Fin 15) : M :=
  let a := position false k
  let b := position false (cycleNext k)
  let O := position true k
  let P := position true (cycleNext k)
  fun i j => 75908880*(dist a O i j+dist a P i j) + 31897800*det O P i j +
    16*norm a i j - 40000000*det a b i j - 10000000*dist a b i j

def matrix : M := fun i j => ∑ k,row k i j

/-- The same coefficients are used in the matrix and in the real energy. -/
theorem checked : Exact.Matrix.RationalLDL.check matrix=true := by native_decide

noncomputable section

def coords (p : Fin 30 → Point) (k : Fin 60) :=
  if h : k.val<30 then (p ⟨k.val,h⟩).1 else (p ⟨k.val-30,by omega⟩).2
def sites (q o : Fin 15 → Point) (k : Fin 30) :=
  if h : k.val<15 then q ⟨k.val,h⟩ else o ⟨k.val-15,by omega⟩

private theorem eval_basis (k : Fin 30) (p : Fin 30 → Point) :
    Energy.Graph.JointQuadraticForm.dot (basis false k) (coords p)=(p k).1 ∧
      Energy.Graph.JointQuadraticForm.dot (basis true k) (coords p)=(p k).2 := by
  have dot_basis (y : Bool) : Energy.Graph.JointQuadraticForm.dot (basis y k) (coords p) = coords p (ix y k) := by
    simp [Energy.Graph.JointQuadraticForm.dot, basis, apply_ite, ite_mul]
  have other : ¬ 30 + k.val < 30 := by omega
  constructor <;> simp [dot_basis, coords, ix, k.isLt, other]
private theorem eval_norm (k : Fin 30) (p : Fin 30 → Point) :
    qEval (norm k) (coords p)=sqNorm (p k) := by
  unfold norm
  rw [eval_add (outer (basis false k) (basis false k)) (outer (basis true k) (basis true k)),eval_outer,eval_outer,(eval_basis k p).1,(eval_basis k p).2]
  dsimp [sqNorm]; ring
private theorem eval_det (k l : Fin 30) (p : Fin 30 → Point) :
    qEval (det k l) (coords p)=cross (p k) (p l) := by
  unfold det
  rw [eval_sub (symOuter (basis false k) (basis true l)) (symOuter (basis true k) (basis false l)),eval_symOuter,eval_symOuter,(eval_basis k p).1,(eval_basis k p).2,
    (eval_basis l p).1,(eval_basis l p).2]; rfl
private theorem eval_dist (k l : Fin 30) (p : Fin 30 → Point) :
    qEval (dist k l) (coords p)=sqDist (p k) (p l) := by
  rw [dist,eval_add,eval_outer,eval_outer]
  have sub (y : Bool) :
      Energy.Graph.JointQuadraticForm.dot (fun j => basis y k j-basis y l j) (coords p) =
        Energy.Graph.JointQuadraticForm.dot (basis y k) (coords p) -
        Energy.Graph.JointQuadraticForm.dot (basis y l) (coords p) := by
    simp only [Energy.Graph.JointQuadraticForm.dot,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]
  rw [sub,sub,(eval_basis k p).1,(eval_basis k p).2,(eval_basis l p).1,(eval_basis l p).2]
  dsimp [sqDist]; ring

theorem joint (q o : Fin 15 → Point) :
    0 ≤ ∑ i, (75908880*(sqDist (q i) (o i)+sqDist (q i) (o (cycleNext i))) +
      31897800*cross (o i) (o (cycleNext i)) + 16*sqNorm (q i) -
      40000000*cross (q i) (q (cycleNext i)) - 10000000*sqDist (q i) (q (cycleNext i))) := by
  let p := sites q o
  have pos := (Exact.Matrix.RationalLDL.check_sound matrix checked).posSemidef.dotProduct_mulVec_nonneg (coords p)
  have H : 0≤qEval matrix (coords p) := by
    simpa [qEval,Matrix.mulVec,dotProduct,Matrix.map_apply,Finset.mul_sum,mul_comm,mul_assoc,mul_left_comm] using pos
  change 0 ≤ qEval (fun i j => ∑ k, row k i j) (coords p) at H
  rw [eval_sum (m := 60) (ι := Fin 15) row] at H
  have eval (i : Fin 15) := fun (h : Bool) => (show p (position h i)=(if h then o i else q i) by
    cases h <;> simp [p,sites,position,i.isLt])
  apply H.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  simp only [row, eval_sub, eval_add, eval_smul, Rat.cast_ofNat]
  let a := position false i
  let b := position false (cycleNext i)
  let O := position true i
  let P := position true (cycleNext i)
  rw [eval_add (dist a O) (dist a P), eval_smul 31897800 (det O P),
    eval_smul 16 (norm a), eval_smul 40000000 (det a b), eval_smul 10000000 (dist a b)]
  simp only [eval_dist, eval_det, eval_norm, a, b, O, P, eval,
    Bool.false_eq_true, ite_false, ite_true, Rat.cast_ofNat]
end
end DiskCovering.N29.Lower.B15.Classification.FifteenMatrix
