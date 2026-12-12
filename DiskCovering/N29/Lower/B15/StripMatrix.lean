module

public import DiskCovering.N29.Lower.B15.StripData
public import DiskCovering.N29.Lower.Classification.OriginalRimOrientation
public import DiskCovering.Energy.Graph.JointQuadraticForm
public import DiskCovering.Exact.Matrix.RationalLDL
meta import DiskCovering.N29.Lower.B15.StripData
meta import DiskCovering.N29.Lower.Classification.OriginalRimOrientation
meta import DiskCovering.Energy.Graph.JointQuadraticForm

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenStrip
open Geometry.Basic (cross sqNorm)
open Energy.Graph.JointQuadraticForm
open scoped BigOperators Matrix

abbrev Node := Fin 34
abbrev Owner := Fin 15
abbrev Face := Fin 3
abbrev Mode := Fin 7
abbrev Index := Fin 182

def anchor (i : Owner) : Node := ⟨i.val,by omega⟩
def owner (i : Owner) : Node := ⟨15+i.val,by omega⟩
def shell : Node := 30
def witness (f : Face) : Node := ⟨31+f.val,by omega⟩
def base (f : Face) : Owner := ⟨f.val,by omega⟩
def vertex (f v : Face) : Node := if v=0 then owner (base f) else if v=1 then owner (base f+1) else shell
def step (k : Mode) : Owner := ⟨k.val+1,by omega⟩
def centerCos (k : Mode) : ℚ := (cosMillion.get k:ℚ)/1000000
def centerSin (k : Mode) : ℚ := (sinMillion.get k:ℚ)/1000000
def widthCos (k : Mode) : ℚ := (widthTenMillion.get k:ℚ)/10000000
def costPhase (k : Mode) := -widthCos k+2/1000000
def money (i : Index) : ℚ := (weights.get i:ℚ)/denominator

inductive Row where
  | switchRod (j : Owner) (right : Bool)
  | faceRod (f v : Face)
  | whole
  | rest
  | phase (j : Owner) (k : Mode)
  | faceEq (f : Face) (v : Fin 2)
  | switchEq (j : Owner)
  | unitEq (j : Owner)
  deriving DecidableEq, Repr

def atIndex (i : Index) : Row :=
  if h : i.val<30 then .switchRod ⟨i.val/2,by omega⟩ (i.val%2==1)
  else if h : i.val<39 then .faceRod ⟨(i.val-30)/3,by omega⟩ ⟨(i.val-30)%3,by omega⟩
  else if i.val=39 then .whole
  else if i.val=40 then .rest
  else if h : i.val<146 then .phase ⟨(i.val-41)/7,by omega⟩ ⟨(i.val-41)%7,by omega⟩
  else if h : i.val<152 then .faceEq ⟨(i.val-146)/2,by omega⟩ ⟨(i.val-146)%2,by omega⟩
  else if h : i.val<167 then .switchEq ⟨i.val-152,by omega⟩
  else .unitEq ⟨i.val-167,by omega⟩

def radCost : Row→ℚ
  | .switchRod .. | .faceRod .. => 1
  | .whole => 41*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
  | .rest => 38*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
  | _ => 0

def fixedCost : Row→ℚ
  | .phase _ k => costPhase k
  | .unitEq _ => 1
  | _ => 0

def equality : Row→Bool
  | .faceEq .. | .switchEq .. | .unitEq .. => true
  | _ => false

def totalR := ∑ i,money i*radCost (atIndex i)
def totalC := ∑ i,money i*fixedCost (atIndex i)

theorem budgets : (∀ i,equality (atIndex i)=false → 0≤money i) ∧
    0≤totalR ∧ totalR*Root.cap^2+totalC<67494/20000 := by native_decide

def polygon {V : Type*} [AddCommMonoid V] (cr : Node→Node→V) (v : Owner→Node) :=
  ∑ j,cr (v j) (v (j+1))
def faceFlux {V : Type*} [Add V] (cr : Node→Node→V) (f : Face) :=
  cr (vertex f 0) (vertex f 1)+cr (vertex f 1) (vertex f 2)+cr (vertex f 2) (vertex f 0)

/-- Identical formulas build both the exact rational matrix entries and
the physical charges on the 34 original planar variables. -/
def value {V : Type*} [AddCommMonoid V] [Mul V] [Sub V] (cast : ℚ→V)
    (dist cr gram : Node→Node→V) (norm : Node→V) : Row→V
  | .switchRod j right => dist (anchor j) (owner (if right then j+1 else j))
  | .faceRod f v => dist (witness f) (vertex f v)
  | .whole => cast (1/2)*polygon cr owner
  | .rest => cast (1/2)*(polygon cr owner-∑ f,faceFlux cr f)
  | .phase j k => cast (-centerCos k)*gram (anchor j) (anchor (j+step k))-
      cast (centerSin k)*cr (anchor j) (anchor (j+step k))
  | .faceEq f v => dist (witness f) (vertex f v.succ)-dist (witness f) (vertex f 0)
  | .switchEq j => dist (anchor j) (owner j)-dist (anchor j) (owner (j+1))
  | .unitEq j => norm (anchor j)

def objective {V : Type*} [AddCommMonoid V] [Mul V] (cast : ℚ→V) (dist cr : Node→Node→V) :=
  cast (1/2)*polygon cr anchor+cast (1/8)*(∑ j,dist (anchor j) (anchor (j+1)))

abbrev R := Fin 68 → ℚ
abbrev M := Matrix (Fin 68) (Fin 68) ℚ

def ix (y : Bool) (a : Fin 34) : Fin 68 := if y then ⟨34+a.val,by omega⟩ else ⟨a.val,by omega⟩
def basis (y : Bool) (a : Fin 34) : R := fun k => if k=ix y a then 1 else 0

def norm (a : Fin 34) : M := fun i j => outer (basis false a) (basis false a) i j +
  outer (basis true a) (basis true a) i j
def det (a b : Fin 34) : M := fun i j => symOuter (basis false a) (basis true b) i j -
  symOuter (basis true a) (basis false b) i j
def dist (a b : Fin 34) : M :=
  let x := fun k => basis false a k-basis false b k
  let y := fun k => basis true a k-basis true b k
  fun i j => outer x x i j+outer y y i j

def gram (a b : Node) : M := fun i j => symOuter (basis false a) (basis false b) i j+
  symOuter (basis true a) (basis true b) i j

def entry (r : Row) : M := fun i j => value id (fun u v => dist u v i j)
  (fun u v => det u v i j) (fun u v => gram u v i j) (fun u => norm u i j) r

def goal : M := fun i j => objective id (fun u v => dist u v i j) (fun u v => det u v i j)

def matrix : M := fun i j => (∑ s,money s*entry (atIndex s) i j)-goal i j

noncomputable section

def coords (p : Fin 34 → Point) (k : Fin 68) :=
  if h : k.val<34 then (p ⟨k.val,h⟩).1 else (p ⟨k.val-34,by omega⟩).2
private theorem eval_basis (k : Fin 34) (p : Fin 34 → Point) :
    Energy.Graph.JointQuadraticForm.dot (basis false k) (coords p)=(p k).1 ∧
      Energy.Graph.JointQuadraticForm.dot (basis true k) (coords p)=(p k).2 := by
  have select (y : Bool) : Energy.Graph.JointQuadraticForm.dot (basis y k) (coords p) = coords p (ix y k) := by
    unfold Energy.Graph.JointQuadraticForm.dot
    have term (j : Fin 68) : (basis y k j : ℝ) * coords p j =
        if j = ix y k then coords p j else 0 := by
      by_cases h : j = ix y k <;> simp [basis, h]
    simp only [term, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [select, select]
  constructor
  · change (if h : k.val < 34 then (p ⟨k.val,h⟩).1 else _) = _
    rw [dite_eq_left k.isLt]
  · have h : ¬34 + k.val < 34 := by omega
    simp only [coords, ix, Fin.val_mk, ite_true, dite_eq_right h, Nat.add_sub_cancel_left]
private theorem eval_norm (k : Fin 34) (p : Fin 34 → Point) :
    qEval (norm k) (coords p)=sqNorm (p k) := by
  unfold norm
  rw [eval_add,eval_outer,eval_outer,(eval_basis k p).1,(eval_basis k p).2]
  dsimp [sqNorm]; ring
private theorem eval_det (k l : Fin 34) (p : Fin 34 → Point) :
    qEval (det k l) (coords p)=cross (p k) (p l) := by
  unfold det
  rw [eval_sub,eval_symOuter,eval_symOuter,(eval_basis k p).1,(eval_basis k p).2,
    (eval_basis l p).1,(eval_basis l p).2]
  rfl
private theorem eval_dist (k l : Fin 34) (p : Fin 34 → Point) :
    qEval (dist k l) (coords p)=sqDist (p k) (p l) := by
  rw [dist,eval_add,eval_outer,eval_outer]
  have sub (y : Bool) :
      Energy.Graph.JointQuadraticForm.dot (fun j => basis y k j-basis y l j) (coords p) =
        Energy.Graph.JointQuadraticForm.dot (basis y k) (coords p) -
        Energy.Graph.JointQuadraticForm.dot (basis y l) (coords p) := by
    simp only [Energy.Graph.JointQuadraticForm.dot,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]
  rw [sub,sub,(eval_basis k p).1,(eval_basis k p).2,(eval_basis l p).1,(eval_basis l p).2]
  dsimp [sqDist]; ring

private theorem eval_gram (i j : Node) (z : Node→Point) : qEval (gram i j) (coords z)=Geometry.Basic.dot (z i) (z j) := by
  unfold gram
  rw [eval_add,eval_symOuter,eval_symOuter,(eval_basis i z).1,(eval_basis i z).2,
    (eval_basis j z).1,(eval_basis j z).2]
  rfl

def actual (z : Node→Point) : Row→ℝ := value (fun t:ℚ => (t:ℝ))
  (fun i j => sqDist (z i) (z j)) (fun i j => cross (z i) (z j))
  (fun i j => Geometry.Basic.dot (z i) (z j)) (fun i => sqNorm (z i))

def winding (z : Node→Point) := objective (fun t:ℚ => (t:ℝ))
  (fun i j => sqDist (z i) (z j)) (fun i j => cross (z i) (z j))

private def polygonMatrix (v : Owner → Node) : M :=
  fun i j => polygon (fun a b => det a b i j) v

private theorem eval_polygon (z : Node → Point) (v : Owner → Node) :
    qEval (polygonMatrix v) (coords z) = polygon (fun a b => cross (z a) (z b)) v := by
  change qEval (fun i j => ∑ k, det (v k) (v (k+1)) i j) (coords z) = _
  rw [eval_sum (fun k => det (v k) (v (k+1)))]
  simp only [eval_det, polygon]

private def faceMatrix (f : Face) : M :=
  fun i j => faceFlux (fun a b => det a b i j) f

private theorem eval_face (z : Node → Point) (f : Face) :
    qEval (faceMatrix f) (coords z) = faceFlux (fun a b => cross (z a) (z b)) f := by
  let A := det (vertex f 0) (vertex f 1)
  let B := det (vertex f 1) (vertex f 2)
  let C := det (vertex f 2) (vertex f 0)
  change qEval (fun i j => (A i j + B i j) + C i j) (coords z) = _
  rw [eval_add (fun i j => A i j + B i j) C, eval_add A B]
  simp only [A, B, C, eval_det, faceFlux]

theorem eval_entry (r : Row) (z : Node→Point) : qEval (entry r) (coords z)=actual z r := by
  cases r with
  | switchRod j right =>
    exact eval_dist (anchor j) (owner (if right then j+1 else j)) z
  | faceRod f v => exact eval_dist (witness f) (vertex f v) z
  | whole =>
    change qEval (fun i j => (1/2:ℚ) * polygonMatrix owner i j) (coords z) = _
    rw [eval_smul _ (polygonMatrix owner), eval_polygon]
    rfl
  | rest =>
    let sum : M := fun i j => ∑ f, faceMatrix f i j
    let net : M := fun i j => polygonMatrix owner i j - sum i j
    change qEval (fun i j => (1/2:ℚ) * net i j) (coords z) = _
    rw [eval_smul _ net]
    change (↑(1/2:ℚ):ℝ) * qEval (fun i j => polygonMatrix owner i j - sum i j) (coords z) = _
    rw [eval_sub (polygonMatrix owner) sum, eval_polygon]
    change _ * (_ - qEval (fun i j => ∑ f, faceMatrix f i j) (coords z)) = _
    rw [eval_sum faceMatrix]
    simp only [eval_face, actual, value]
  | phase j k =>
    let G := gram (anchor j) (anchor (j+step k))
    let D := det (anchor j) (anchor (j+step k))
    change qEval (fun i l => -centerCos k * G i l - centerSin k * D i l) (coords z) = _
    rw [eval_sub (fun i l => -centerCos k * G i l) (fun i l => centerSin k * D i l)]
    rw [eval_smul _ G, eval_smul _ D]
    simp only [G, D, eval_gram, eval_det, actual, value]
  | faceEq f v =>
    let A := dist (witness f) (vertex f v.succ)
    let B := dist (witness f) (vertex f 0)
    change qEval (fun i j => A i j - B i j) (coords z) = _
    rw [eval_sub A B]
    simp only [A, B, eval_dist, actual, value]
  | switchEq j =>
    let A := dist (anchor j) (owner j)
    let B := dist (anchor j) (owner (j+1))
    change qEval (fun i k => A i k - B i k) (coords z) = _
    rw [eval_sub A B]
    simp only [A, B, eval_dist, actual, value]
  | unitEq j => exact eval_norm (anchor j) z

theorem eval_goal (z : Node→Point) : qEval goal (coords z)=winding z := by
  let arms : Owner → M := fun k => dist (anchor k) (anchor (k+1))
  let sum : M := fun i j => ∑ k, arms k i j
  change qEval (fun i j => (1/2:ℚ) * polygonMatrix anchor i j + (1/8:ℚ) * sum i j) (coords z) = _
  rw [eval_add (fun i j => (1/2:ℚ) * polygonMatrix anchor i j) (fun i j => (1/8:ℚ) * sum i j)]
  rw [eval_smul _ (polygonMatrix anchor), eval_smul _ sum, eval_polygon]
  change _ + (↑(1/8:ℚ):ℝ) * qEval (fun i j => ∑ k, arms k i j) (coords z) = _
  rw [eval_sum arms]
  simp only [arms, eval_dist, winding, objective]

def Paid (z : Node→Point) (r : ℝ) := ∀ i,let s:=atIndex i
  if equality s then actual z s=(radCost s:ℝ)*r^2+fixedCost s
  else actual z s≤(radCost s:ℝ)*r^2+fixedCost s

theorem excluded (ch : Exact.Matrix.RationalLDL.check matrix=true) (z : Node→Point) (r : ℝ)
    (small : r^2≤(Root.cap:ℝ)^2) (lower : (67494/20000:ℝ)≤winding z) (paid : Paid z r) : False := by
  have pos := (Exact.Matrix.RationalLDL.check_sound matrix ch).posSemidef.dotProduct_mulVec_nonneg (coords z)
  have h : 0≤qEval matrix (coords z) := by
    simpa [qEval,Matrix.mulVec,dotProduct,Matrix.map_apply,Finset.mul_sum,mul_comm,mul_assoc,mul_left_comm] using pos
  let rows : Index → M := fun s i j => money s * entry (atIndex s) i j
  change 0 ≤ qEval (fun i j => (∑ s, rows s i j) - goal i j) (coords z) at h
  rw [eval_sub (fun i j => ∑ s, rows s i j) goal, eval_sum rows, eval_goal] at h
  have eval_row (s : Index) : qEval (rows s) (coords z) =
      (money s:ℝ) * actual z (atIndex s) := by
    change qEval (fun i j => money s * entry (atIndex s) i j) (coords z) = _
    rw [eval_smul _ (entry (atIndex s)), eval_entry]
  simp only [eval_row] at h
  have pay (i : Index) : (money i:ℝ)*actual z (atIndex i)≤
      (money i:ℝ)*((radCost (atIndex i):ℝ)*r^2+fixedCost (atIndex i)) := by
    have ticket:=paid i
    dsimp only at ticket
    by_cases eq : equality (atIndex i)=true
    · rw [ite_eq_left eq] at ticket;rw [ticket]
    · rw [ite_eq_right eq] at ticket
      exact mul_le_mul_of_nonneg_left ticket (by exact_mod_cast budgets.1 i (Bool.eq_false_iff.mpr eq))
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pay i)
  simp_rw [mul_add,←mul_assoc] at all
  rw [Finset.sum_add_distrib,←Finset.sum_mul] at all
  have rt : ((totalR:ℚ):ℝ)=∑ i,(money i:ℝ)*(radCost (atIndex i):ℝ) := by simp [totalR]
  have ct : ((totalC:ℚ):ℝ)=∑ i,(money i:ℝ)*(fixedCost (atIndex i):ℝ) := by simp [totalC]
  rw [←rt,←ct] at all
  have hi : (totalR:ℝ)*(Root.cap:ℝ)^2+totalC<67494/20000 := by
    have b : ((totalR * Root.cap ^ 2 + totalC : ℚ) : ℝ) < ((67494 / 20000 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr budgets.2.2
    push_cast at b
    exact b
  have rbound:=mul_le_mul_of_nonneg_left small (show (0:ℝ)≤totalR by exact_mod_cast budgets.2.1)
  linarith only [h,lower,all,hi,rbound]

end
end DiskCovering.N29.Lower.B15.Classification.FifteenStrip
