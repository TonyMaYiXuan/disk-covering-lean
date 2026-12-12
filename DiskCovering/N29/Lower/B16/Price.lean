module

public import DiskCovering.N29.Lower.B16.SourceWind
public import DiskCovering.N29.Lower.B16.PriceData
meta import DiskCovering.N29.Lower.B16.SourceWind
meta import DiskCovering.N29.Lower.B16.PriceData

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenPrice
open Geometry.Basic (cross sqNorm vsub)
open Geometry.Rod (orient)
open OwnerAnnulus.Sixteen (O S)
open OwnerAnnulus.Sixteen.SourceWord (Physical ends sector)
open DiskCovering.N29.Lower.B16.Classification.SixteenJoint (Node Owner Index atIndex eqRow radCost fixedCost coords anchor owner shell)
open Energy.Graph.JointQuadraticForm
open scoped BigOperators Matrix

def money (t : Ticket) : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.Row→ℚ
  | .rod i => (t.weights.get i:ℚ)/t.den
  | .unit i => (t.diag.get i:ℚ)/t.den
  | .whole => (t.areas.get 0:ℚ)/t.den
  | .rest => (t.areas.get 1:ℚ)/t.den
  | .central => (t.areas.get 2:ℚ)/t.den
  | .winding => 1

def radial (t : Ticket) := ∑ i : Index,money t (atIndex i)*radCost (atIndex i)
def fixed (t : Ticket) := ∑ i : Index,money t (atIndex i)*fixedCost (atIndex i)
def Cheap (t : Ticket) : Prop := (∀ i,eqRow (atIndex i)=false → 0≤money t (atIndex i)) ∧
    0≤radial t ∧ radial t*Root.cap^2+fixed t<0
instance (t : Ticket) : Decidable (Cheap t) := by unfold Cheap;infer_instance

theorem budgets : ∀ i : Fin 64,Cheap (tickets.get i) := by native_decide
theorem splitRow : ∀ t : Fin 71,(∃ i : Fin 7,scalar.get i=t) ∨ ∃ j : Fin 64,(tickets.get j).index=t := by native_decide

def detSum {V : Type*} [AddCommMonoid V] (cr : Node→Node→V) (t : Fin 71) (i : O) :=
    cr (owner i) (owner (i+1))+cr (owner (i+1)) (shell (sector t i))+cr (shell (sector t i)) (owner i)

def value {V : Type*} [AddCommMonoid V] [Mul V] [Sub V] (t : Fin 71) (cast : ℚ→V)
    (dist cr gram : Node→Node→V) (norm : Node→V) : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.Row→V
  | .rod l => dist (ends t l).1 (ends t l).2
  | .unit i => norm (anchor i)
  | .whole => cast (1/2)*DiskCovering.N29.Lower.B16.Classification.SixteenJoint.polygon cr owner
  | .rest => cast (1/2)*(DiskCovering.N29.Lower.B16.Classification.SixteenJoint.polygon cr owner-∑ i,detSum cr t i)
  | .central => cast (1/2)*DiskCovering.N29.Lower.B16.Classification.SixteenJoint.polygon cr shell
  | .winding => ∑ i : O,(cast DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal*norm (anchor i)+
      cast (2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart)*gram (anchor i) (anchor (i+2))-
      cast (2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart)*cr (anchor i) (anchor (i+2)))

def entry (t : Fin 71) (r : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.Row) : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.M := fun i j => value t id (fun u v => DiskCovering.N29.Lower.B16.Classification.SixteenJoint.dist u v i j)
  (fun u v => DiskCovering.N29.Lower.B16.Classification.SixteenJoint.det u v i j) (fun u v => DiskCovering.N29.Lower.B16.Classification.SixteenJoint.gram u v i j) (fun u => DiskCovering.N29.Lower.B16.Classification.SixteenJoint.norm u i j) r

def matrix (t : Ticket) : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.M := fun i j => ∑ a : Index,money t (atIndex a)*entry t.index (atIndex a) i j

noncomputable section
open OwnerAnnulus.Sixteen.SourceWord (polygon rimNet windRow)
def actual (t : Fin 71) (z : Node→Point) : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.Row→ℝ := value t (fun x:ℚ => (x:ℝ))
  (fun i j => sqDist (z i) (z j)) (fun i j => cross (z i) (z j))
  (fun i j => Geometry.Basic.dot (z i) (z j)) (fun i => sqNorm (z i))

private def polygonEntry {m : Nat} [NeZero m] (v : Fin m→Node) : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.M :=
  fun i j => DiskCovering.N29.Lower.B16.Classification.SixteenJoint.polygon (fun a b => DiskCovering.N29.Lower.B16.Classification.SixteenJoint.det a b i j) v

private theorem eval_polygonEntry {m : Nat} [NeZero m] (v : Fin m→Node) (z : Node→Point) :
    qEval (polygonEntry v) (coords z) = DiskCovering.N29.Lower.B16.Classification.SixteenJoint.polygon (fun a b => cross (z a) (z b)) v := by
  unfold polygonEntry DiskCovering.N29.Lower.B16.Classification.SixteenJoint.polygon
  rw [eval_sum (fun k => DiskCovering.N29.Lower.B16.Classification.SixteenJoint.det (v k) (v (k+1)))]
  simp only [DiskCovering.N29.Lower.B16.Classification.SixteenJoint.eval_det]

private def detEntry (t : Fin 71) (a : O) : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.M :=
  fun i j => detSum (fun u v => DiskCovering.N29.Lower.B16.Classification.SixteenJoint.det u v i j) t a

private theorem eval_detEntry (t : Fin 71) (a : O) (z : Node→Point) :
    qEval (detEntry t a) (coords z) = detSum (fun u v => cross (z u) (z v)) t a := by
  let A := DiskCovering.N29.Lower.B16.Classification.SixteenJoint.det (owner a) (owner (a+1))
  let B := DiskCovering.N29.Lower.B16.Classification.SixteenJoint.det (owner (a+1)) (shell (sector t a))
  let C := DiskCovering.N29.Lower.B16.Classification.SixteenJoint.det (shell (sector t a)) (owner a)
  change qEval (fun i j => A i j+B i j+C i j) (coords z) = _
  rw [eval_add (fun i j => A i j+B i j) C,eval_add A B]
  simp only [A,B,C,detSum,DiskCovering.N29.Lower.B16.Classification.SixteenJoint.eval_det]

private def windEntry (a : O) : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.M := fun i j =>
  DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal * DiskCovering.N29.Lower.B16.Classification.SixteenJoint.norm (anchor a) i j +
    (2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart)*DiskCovering.N29.Lower.B16.Classification.SixteenJoint.gram (anchor a) (anchor (a+2)) i j -
    (2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart)*DiskCovering.N29.Lower.B16.Classification.SixteenJoint.det (anchor a) (anchor (a+2)) i j

private theorem eval_windEntry (a : O) (z : Node→Point) :
    qEval (windEntry a) (coords z) =
      (DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal:ℝ)*sqNorm (z (anchor a))+
        ((2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart:ℚ):ℝ)*Geometry.Basic.dot (z (anchor a)) (z (anchor (a+2)))-
        ((2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart:ℚ):ℝ)*cross (z (anchor a)) (z (anchor (a+2))) := by
  let A := DiskCovering.N29.Lower.B16.Classification.SixteenJoint.norm (anchor a)
  let B := DiskCovering.N29.Lower.B16.Classification.SixteenJoint.gram (anchor a) (anchor (a+2))
  let C := DiskCovering.N29.Lower.B16.Classification.SixteenJoint.det (anchor a) (anchor (a+2))
  let AB : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.M := fun i j => DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal*A i j+(2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart)*B i j
  change qEval (fun i j => AB i j-(2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart)*C i j) (coords z) = _
  rw [eval_sub AB (fun i j => (2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart)*C i j),eval_smul _ C]
  change qEval (fun i j => DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal*A i j+(2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart)*B i j) (coords z)-_ = _
  rw [eval_add (fun i j => DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal*A i j)
    (fun i j => (2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart)*B i j),eval_smul _ A,eval_smul _ B]
  simp only [A,B,C,DiskCovering.N29.Lower.B16.Classification.SixteenJoint.eval_norm,DiskCovering.N29.Lower.B16.Classification.SixteenJoint.eval_gram,DiskCovering.N29.Lower.B16.Classification.SixteenJoint.eval_det]

theorem eval_entry (t : Fin 71) (r : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.Row) (z : Node→Point) : qEval (entry t r) (coords z)=actual t z r := by
  cases r with
  | rod l => exact DiskCovering.N29.Lower.B16.Classification.SixteenJoint.eval_dist (ends t l).1 (ends t l).2 z
  | unit a => exact DiskCovering.N29.Lower.B16.Classification.SixteenJoint.eval_norm (anchor a) z
  | whole =>
    change qEval (fun i j => (1/2:ℚ)*polygonEntry owner i j) (coords z)=_
    rw [eval_smul _ (polygonEntry owner),eval_polygonEntry]
    rfl
  | central =>
    change qEval (fun i j => (1/2:ℚ)*polygonEntry shell i j) (coords z)=_
    rw [eval_smul _ (polygonEntry shell),eval_polygonEntry]
    rfl
  | rest =>
    let A := polygonEntry owner
    let B : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.M := fun i j => ∑ a,detEntry t a i j
    let C : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.M := fun i j => A i j-B i j
    change qEval (fun i j => (1/2:ℚ)*C i j) (coords z)=_
    rw [eval_smul _ C,eval_sub A B]
    change ((1/2:ℚ):ℝ)*(qEval (polygonEntry owner) (coords z)-
      qEval (fun i j => ∑ a,detEntry t a i j) (coords z))=_
    rw [eval_polygonEntry,eval_sum (detEntry t)]
    simp only [eval_detEntry,actual,value]
  | winding =>
    change qEval (fun i j => ∑ a,windEntry a i j) (coords z)=_
    rw [eval_sum windEntry]
    simp only [eval_windEntry,actual,value]

theorem paid {t : Fin 71} {r : ℝ} {z : Node→Point} (Y : Physical t z r) (p : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.Row) :
    if eqRow p then actual t z p=(radCost p:ℝ)*r^2+fixedCost p
    else actual t z p≤(radCost p:ℝ)*r^2+fixedCost p := by
  have oriented (i : O) : detSum (fun u v => cross (z u) (z v)) t i=
      orient (z (owner i)) (z (owner (i+1))) (z (shell (sector t i))) := by
    unfold detSum orient cross vsub;ring
  cases p with
  | rod i => simpa [actual,value,eqRow,radCost,fixedCost] using Y.rods i
  | unit i => simpa [actual,value,eqRow,radCost,fixedCost] using Y.unit i
  | whole =>
    simpa [actual,value,eqRow,radCost,fixedCost,polygon,DiskCovering.N29.Lower.B16.Classification.SixteenJoint.polygon,←Finset.sum_div,div_eq_mul_inv,mul_comm,Finset.mul_sum] using Y.whole
  | central =>
    simpa [actual,value,eqRow,radCost,fixedCost,polygon,DiskCovering.N29.Lower.B16.Classification.SixteenJoint.polygon,←Finset.sum_div,div_eq_mul_inv,mul_comm,Finset.mul_sum] using Y.shell
  | rest =>
    have h := Y.net
    simp only [rimNet,polygon,Function.comp_apply,←Finset.sum_div] at h
    simp [actual,value,eqRow,radCost,fixedCost,DiskCovering.N29.Lower.B16.Classification.SixteenJoint.polygon,oriented]
    linarith only [h]
  | winding =>
    simpa [actual,value,eqRow,radCost,fixedCost,windRow] using Y.wind

theorem impossible (i : Fin 64) {z : Node→Point} {r : ℝ} (Y : Physical (tickets.get i).index z r)
    (small : r^2≤(Root.cap:ℝ)^2) (ch : Exact.Matrix.RationalLDL.check (matrix (tickets.get i))=true) : False := by
  let t := tickets.get i
  have cheap : Cheap t := budgets i
  have pos := (Exact.Matrix.RationalLDL.check_sound (matrix t) ch).posSemidef.dotProduct_mulVec_nonneg (coords z)
  have h : 0≤qEval (matrix t) (coords z) := by
    simpa [qEval,Matrix.mulVec,dotProduct,Matrix.map_apply,Finset.mul_sum,mul_comm,mul_assoc,mul_left_comm] using pos
  change 0≤qEval (fun i j => ∑ a : Index,money t (atIndex a)*entry t.index (atIndex a) i j) (coords z) at h
  rw [eval_sum (fun a : Index => fun i j => money t (atIndex a)*entry t.index (atIndex a) i j)] at h
  have term (a : Index) := (eval_smul (money t (atIndex a)) (entry t.index (atIndex a)) (coords z)).trans
    (congrArg (fun y : ℝ => (money t (atIndex a):ℝ)*y) (eval_entry t.index (atIndex a) z))
  simp only [term] at h
  have pay (k : Index) : (money t (atIndex k):ℝ)*actual t.index z (atIndex k)≤
      (money t (atIndex k):ℝ)*((radCost (atIndex k):ℝ)*r^2+fixedCost (atIndex k)) := by
    have ok := paid Y (atIndex k)
    by_cases eq : eqRow (atIndex k)=true
    · rw [ite_eq_left eq] at ok;rw [ok]
    · rw [ite_eq_right eq] at ok
      exact mul_le_mul_of_nonneg_left ok (by exact_mod_cast cheap.1 k (Bool.eq_false_iff.mpr eq))
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => pay k)
  simp_rw [mul_add,←mul_assoc] at all
  rw [Finset.sum_add_distrib,←Finset.sum_mul] at all
  have rt : ((radial t:ℚ):ℝ)=∑ k,(money t (atIndex k):ℝ)*(radCost (atIndex k):ℝ) := by simp [radial]
  have ct : ((fixed t:ℚ):ℝ)=∑ k,(money t (atIndex k):ℝ)*(fixedCost (atIndex k):ℝ) := by simp [fixed]
  rw [←rt,←ct] at all
  have hi : (radial t:ℝ)*(Root.cap:ℝ)^2+fixed t<0 := by exact_mod_cast cheap.2.2
  have top := mul_le_mul_of_nonneg_left small (show (0:ℝ)≤radial t by exact_mod_cast cheap.2.1)
  linarith only [h,all,hi,top]

end
end DiskCovering.N29.Lower.B16.Classification.SixteenPrice
