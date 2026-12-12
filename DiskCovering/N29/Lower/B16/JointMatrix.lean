module

public import DiskCovering.N29.Lower.B16.JointData
public import DiskCovering.N29.Lower.B16.Winding
public import DiskCovering.Energy.Graph.JointQuadraticForm
public import DiskCovering.Exact.Matrix.RationalLDL
meta import DiskCovering.N29.Lower.B16.JointData
meta import DiskCovering.N29.Lower.B16.Winding
meta import DiskCovering.Energy.Graph.JointQuadraticForm

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenJoint
open Geometry.Basic (cross sqNorm)
open Energy.Graph.JointQuadraticForm
open scoped BigOperators Matrix

abbrev Node := Fin 66
abbrev Owner := Fin 16
abbrev Shell := Fin 9
abbrev Face := Fin 25
abbrev Leg := Fin 107
abbrev Index := Fin 127

def anchor (i : Owner) : Node := ⟨i.val,by omega⟩
def owner (i : Owner) : Node := ⟨16+i.val,by omega⟩
def shell (i : Shell) : Node := ⟨32+i.val,by omega⟩
def witness (i : Face) : Node := ⟨41+i.val,by omega⟩
def headAt (j : Shell) := ∑ t : Shell,if t.val≤j.val then steps.get t else 0
def sector (i : Owner) : Shell := Fin.ofNat 9 ((Finset.univ.filter (fun j : Shell => headAt j ≤ i.val)).card)
def vertex (f : Face) (b : Fin 3) : Node :=
  if h : f.val<16 then
    let i : Owner := ⟨f.val,h⟩
    if b=0 then owner i else if b=1 then owner (i+1) else shell (sector i)
  else
    let j : Shell := ⟨f.val-16,by omega⟩
    if b=0 then shell j else if b=1 then owner (Fin.ofNat 16 (headAt j)) else shell (j+1)

def ends (l : Leg) : Node×Node :=
  if h : l.val<32 then
    let i : Owner := ⟨l.val/2,by omega⟩
    (anchor i,owner (if l.val%2=0 then i else i+1))
  else
    let f : Face := ⟨(l.val-32)/3,by omega⟩
    (witness f,vertex f ⟨(l.val-32)%3,by omega⟩)

inductive Row where
  | rod (l : Leg)
  | unit (i : Owner)
  | whole | rest | central | winding
  deriving DecidableEq

def atIndex (i : Index) : Row :=
  if h : i.val<107 then .rod ⟨i.val,h⟩ else if h : i.val<123 then .unit ⟨i.val-107,by omega⟩
  else if i.val=123 then .whole else if i.val=124 then .rest else if i.val=125 then .central else .winding

def money : Row→ℚ
  | .rod i => (weights.get i:ℚ)/denominator
  | .unit i => (anchorPrice.get i:ℚ)/denominator
  | .whole => (areaPrice.get 0:ℚ)/denominator
  | .rest => (areaPrice.get 1:ℚ)/denominator
  | .central => (areaPrice.get 2:ℚ)/denominator
  | .winding => 1

def radCost : Row→ℚ
  | .rod _ => 1
  | .whole => 40*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
  | .rest => 24*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
  | .central => 15*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-1/3
  | _ => 0

def eqRow : Row→Bool | .unit _ => true | _ => false
def fixedCost (r : Row) : ℚ := if eqRow r then 1 else 0
def totalR := ∑ i : Index,money (atIndex i)*radCost (atIndex i)
def totalC := ∑ i : Index,money (atIndex i)*fixedCost (atIndex i)
theorem budgets : (∀ i : Index,eqRow (atIndex i)=false → 0≤money (atIndex i)) ∧
    0≤totalR ∧ totalR*Root.cap^2+totalC<0 := by native_decide

def polygon {m : ℕ} [NeZero m] {V : Type*} [AddCommMonoid V] (cr : Node→Node→V) (u : Fin m→Node) :=
  ∑ j,cr (u j) (u (j+1))
def flux {V : Type*} [Add V] (cr : Node→Node→V) (i : Owner) :=
  let f : Face := ⟨i.val,by omega⟩
  cr (vertex f 0) (vertex f 1)+cr (vertex f 1) (vertex f 2)+cr (vertex f 2) (vertex f 0)

def value {V : Type*} [AddCommMonoid V] [Mul V] [Sub V] (cast : ℚ→V)
    (dist cr gram : Node→Node→V) (norm : Node→V) : Row→V
  | .rod l => dist (ends l).1 (ends l).2
  | .unit i => norm (anchor i)
  | .whole => cast (1/2)*polygon cr owner
  | .rest => cast (1/2)*(polygon cr owner-∑ i,flux cr i)
  | .central => cast (1/2)*polygon cr shell
  | .winding => ∑ i : Owner, (cast DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal*norm (anchor i)+
      cast (2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart)*gram (anchor i) (anchor (i+2))-
      cast (2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart)*cr (anchor i) (anchor (i+2)))

abbrev R := Fin 132 → ℚ
abbrev M := Matrix (Fin 132) (Fin 132) ℚ

def ix (y : Bool) (a : Fin 66) : Fin 132 := if y then ⟨66+a.val,by omega⟩ else ⟨a.val,by omega⟩
def basis (y : Bool) (a : Fin 66) : R := fun k => if k=ix y a then 1 else 0

def norm (a : Fin 66) : M := fun i j => outer (basis false a) (basis false a) i j +
  outer (basis true a) (basis true a) i j
def det (a b : Fin 66) : M := fun i j => symOuter (basis false a) (basis true b) i j -
  symOuter (basis true a) (basis false b) i j
def dist (a b : Fin 66) : M :=
  let x := fun k => basis false a k-basis false b k
  let y := fun k => basis true a k-basis true b k
  fun i j => outer x x i j+outer y y i j

def gram (a b : Node) : M := fun i j => symOuter (basis false a) (basis false b) i j+
  symOuter (basis true a) (basis true b) i j

def entry (r : Row) : M := fun i j => value id (fun u v => dist u v i j)
  (fun u v => det u v i j) (fun u v => gram u v i j) (fun u => norm u i j) r

def matrix : M := fun i j => ∑ a : Index,money (atIndex a)*entry (atIndex a) i j

noncomputable section

def coords (p : Fin 66 → Point) (k : Fin 132) :=
  if h : k.val<66 then (p ⟨k.val,h⟩).1 else (p ⟨k.val-66,by omega⟩).2
private theorem eval_basis (k : Fin 66) (p : Fin 66 → Point) :
    Energy.Graph.JointQuadraticForm.dot (basis false k) (coords p)=(p k).1 ∧
      Energy.Graph.JointQuadraticForm.dot (basis true k) (coords p)=(p k).2 := by
  have select (y : Bool) : Energy.Graph.JointQuadraticForm.dot (basis y k) (coords p) = coords p (ix y k) := by
    unfold Energy.Graph.JointQuadraticForm.dot
    have term (j : Fin 132) : (basis y k j : ℝ) * coords p j =
        if j = ix y k then coords p j else 0 := by
      by_cases h : j = ix y k <;> simp [basis, h]
    simp only [term, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [select, select]
  constructor
  · change (if h : k.val < 66 then (p ⟨k.val,h⟩).1 else _) = _
    rw [dite_eq_left k.isLt]
  · have h : ¬66 + k.val < 66 := by omega
    simp only [coords, ix, Fin.val_mk, ite_true, dite_eq_right h, Nat.add_sub_cancel_left]
theorem eval_norm (k : Fin 66) (p : Fin 66 → Point) :
    qEval (norm k) (coords p)=sqNorm (p k) := by
  unfold norm
  rw [eval_add,eval_outer,eval_outer,(eval_basis k p).1,(eval_basis k p).2]
  dsimp [sqNorm]; ring
theorem eval_det (k l : Fin 66) (p : Fin 66 → Point) :
    qEval (det k l) (coords p)=cross (p k) (p l) := by
  unfold det
  rw [eval_sub,eval_symOuter,eval_symOuter,(eval_basis k p).1,(eval_basis k p).2,
    (eval_basis l p).1,(eval_basis l p).2]
  rfl
theorem eval_dist (k l : Fin 66) (p : Fin 66 → Point) :
    qEval (dist k l) (coords p)=sqDist (p k) (p l) := by
  rw [dist,eval_add,eval_outer,eval_outer]
  have sub (y : Bool) :
      Energy.Graph.JointQuadraticForm.dot (fun j => basis y k j-basis y l j) (coords p) =
        Energy.Graph.JointQuadraticForm.dot (basis y k) (coords p) -
        Energy.Graph.JointQuadraticForm.dot (basis y l) (coords p) := by
    simp only [Energy.Graph.JointQuadraticForm.dot,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]
  rw [sub,sub,(eval_basis k p).1,(eval_basis k p).2,(eval_basis l p).1,(eval_basis l p).2]
  dsimp [sqDist]; ring

theorem eval_gram (i j : Node) (z : Node→Point) : qEval (gram i j) (coords z)=Geometry.Basic.dot (z i) (z j) := by
  unfold gram
  rw [eval_add,eval_symOuter,eval_symOuter,(eval_basis i z).1,(eval_basis i z).2,
    (eval_basis j z).1,(eval_basis j z).2]
  rfl

def actual (z : Node→Point) : Row→ℝ := value (fun t:ℚ => (t:ℝ))
  (fun i j => sqDist (z i) (z j)) (fun i j => cross (z i) (z j))
  (fun i j => Geometry.Basic.dot (z i) (z j)) (fun i => sqNorm (z i))

private def polygonMatrix {m : ℕ} [NeZero m] (v : Fin m → Node) : M :=
  fun i j => polygon (fun a b => det a b i j) v

private theorem eval_polygon {m : ℕ} [NeZero m] (z : Node → Point) (v : Fin m → Node) :
    qEval (polygonMatrix v) (coords z) = polygon (fun a b => cross (z a) (z b)) v := by
  change qEval (fun i j => ∑ k, det (v k) (v (k+1)) i j) (coords z) = _
  rw [eval_sum (fun k => det (v k) (v (k+1)))]
  simp only [eval_det, polygon]

private def faceMatrix (a : Owner) : M :=
  fun i j => flux (fun u v => det u v i j) a

private theorem eval_face (z : Node → Point) (a : Owner) :
    qEval (faceMatrix a) (coords z) = flux (fun u v => cross (z u) (z v)) a := by
  let f : Face := ⟨a.val, by have := a.isLt; omega⟩
  let A := det (vertex f 0) (vertex f 1)
  let B := det (vertex f 1) (vertex f 2)
  let C := det (vertex f 2) (vertex f 0)
  change qEval (fun i j => A i j + B i j + C i j) (coords z) = _
  rw [eval_add (fun i j => A i j + B i j) C, eval_add A B]
  simp only [A, B, C, eval_det, flux]
  rfl

private def windingRow (a : Owner) : M := fun i j =>
  DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal * norm (anchor a) i j +
    (2 * DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart) * gram (anchor a) (anchor (a+2)) i j -
    (2 * DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart) * det (anchor a) (anchor (a+2)) i j

private theorem eval_windingRow (z : Node → Point) (a : Owner) :
    qEval (windingRow a) (coords z) =
      (DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal : ℝ) * sqNorm (z (anchor a)) +
        ((2 * DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart : ℚ) : ℝ) * Geometry.Basic.dot (z (anchor a)) (z (anchor (a+2))) -
        ((2 * DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart : ℚ) : ℝ) * cross (z (anchor a)) (z (anchor (a+2))) := by
  let A := norm (anchor a)
  let B := gram (anchor a) (anchor (a+2))
  let C := det (anchor a) (anchor (a+2))
  let ab : M := fun i j => DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal * A i j + (2 * DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart) * B i j
  change qEval (fun i j => ab i j - (2 * DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart) * C i j) (coords z) = _
  rw [eval_sub ab (fun i j => (2 * DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart) * C i j), eval_smul _ C]
  change qEval (fun i j => DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal * A i j + (2 * DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart) * B i j) (coords z) - _ = _
  rw [eval_add (fun i j => DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal * A i j)
    (fun i j => (2 * DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart) * B i j), eval_smul _ A, eval_smul _ B]
  simp only [A, B, C, eval_norm, eval_gram, eval_det]

theorem eval_entry (r : Row) (z : Node→Point) : qEval (entry r) (coords z)=actual z r := by
  cases r with
  | rod l => exact eval_dist (ends l).1 (ends l).2 z
  | unit a => exact eval_norm (anchor a) z
  | whole =>
    change qEval (fun i j => (1/2:ℚ) * polygonMatrix owner i j) (coords z) = _
    rw [eval_smul _ (polygonMatrix owner), eval_polygon]
    rfl
  | rest =>
    let sum : M := fun i j => ∑ a, faceMatrix a i j
    let net : M := fun i j => polygonMatrix owner i j - sum i j
    change qEval (fun i j => (1/2:ℚ) * net i j) (coords z) = _
    rw [eval_smul _ net]
    change (↑(1/2:ℚ):ℝ) * qEval (fun i j => polygonMatrix owner i j - sum i j) (coords z) = _
    rw [eval_sub (polygonMatrix owner) sum, eval_polygon]
    change _ * (_ - qEval (fun i j => ∑ a, faceMatrix a i j) (coords z)) = _
    rw [eval_sum faceMatrix]
    simp only [eval_face, actual, value]
  | central =>
    change qEval (fun i j => (1/2:ℚ) * polygonMatrix shell i j) (coords z) = _
    rw [eval_smul _ (polygonMatrix shell), eval_polygon]
    rfl
  | winding =>
    change qEval (fun i j => ∑ a, windingRow a i j) (coords z) = _
    rw [eval_sum windingRow]
    simp only [eval_windingRow, actual, value]

def Paid (z : Node→Point) (r : ℝ) := ∀ t : Row,
  if eqRow t then actual z t=(radCost t:ℝ)*r^2+fixedCost t
  else actual z t≤(radCost t:ℝ)*r^2+fixedCost t

theorem excluded (ch : Exact.Matrix.RationalLDL.check matrix=true) (z : Node→Point) (r : ℝ)
    (small : r^2≤(Root.cap:ℝ)^2) (paid : Paid z r) : False := by
  have pos := (Exact.Matrix.RationalLDL.check_sound matrix ch).posSemidef.dotProduct_mulVec_nonneg (coords z)
  have h : 0≤qEval matrix (coords z) := by
    simpa [qEval,Matrix.mulVec,dotProduct,Matrix.map_apply,Finset.mul_sum,mul_comm,mul_assoc,mul_left_comm] using pos
  let rows : Index → M := fun s i j => money (atIndex s) * entry (atIndex s) i j
  change 0 ≤ qEval (fun i j => ∑ s, rows s i j) (coords z) at h
  rw [eval_sum rows] at h
  have eval_row (s : Index) : qEval (rows s) (coords z) =
      (money (atIndex s):ℝ) * actual z (atIndex s) := by
    change qEval (fun i j => money (atIndex s) * entry (atIndex s) i j) (coords z) = _
    rw [eval_smul _ (entry (atIndex s)), eval_entry]
  simp only [eval_row] at h
  have pay (i : Index) : (money (atIndex i):ℝ)*actual z (atIndex i)≤
      (money (atIndex i):ℝ)*((radCost (atIndex i):ℝ)*r^2+fixedCost (atIndex i)) := by
    have ticket:=paid (atIndex i)
    by_cases eq : eqRow (atIndex i)=true
    · rw [ite_eq_left eq] at ticket;rw [ticket]
    · rw [ite_eq_right eq] at ticket
      exact mul_le_mul_of_nonneg_left ticket (by exact_mod_cast budgets.1 i (Bool.eq_false_iff.mpr eq))
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pay i)
  simp_rw [mul_add,←mul_assoc] at all
  rw [Finset.sum_add_distrib,←Finset.sum_mul] at all
  have rt : ((totalR:ℚ):ℝ)=∑ i,(money (atIndex i):ℝ)*(radCost (atIndex i):ℝ) := by simp [totalR]
  have ct : ((totalC:ℚ):ℝ)=∑ i,(money (atIndex i):ℝ)*(fixedCost (atIndex i):ℝ) := by simp [totalC]
  rw [←rt,←ct] at all
  have hi : (totalR:ℝ)*(Root.cap:ℝ)^2+totalC<0 := by exact_mod_cast budgets.2.2
  have upper:=mul_le_mul_of_nonneg_left small (show (0:ℝ)≤totalR by exact_mod_cast budgets.2.1)
  linarith only [h,all,hi,upper]

end

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem matrix_checked : Exact.Matrix.RationalLDL.check matrix=true := by native_decide

end DiskCovering.N29.Lower.B16.Classification.SixteenJoint
