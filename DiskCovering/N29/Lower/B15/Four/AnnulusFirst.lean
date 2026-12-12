module

public import DiskCovering.N29.Lower.B15.K10.BoundaryData
public import DiskCovering.N29.Lower.B15.Four.AnnulusPhysical
public import DiskCovering.N29.Lower.B15.Bridge.JointPrice
meta import DiskCovering.N29.Lower.B15.K10.BoundaryData
meta import DiskCovering.N29.Lower.B15.Four.AnnulusPhysical
meta import DiskCovering.N29.Lower.B15.Bridge.JointPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus
open K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Annulus (referencePairs)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement inside)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id gAt price table)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O total)
open Geometry.Basic (dot sqNorm)
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators Classical
noncomputable section
abbrev Circle := Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.Kind
abbrev Pair:=O×O

def ringKind (k : Key) : Circle := if degrees.get k=2 then .gram else .cubic
def readPrice (entries : Vector (ℤ×ℤ) 105) (p : Pair) : ℚ×ℚ :=
  if p.1<p.2 then
    let a:=p.1.val
    let j:=a*(29-a)/2+(p.2.val-a-1)
    let v:=entries.toArray.getD j (0,0)
    ((v.1:ℚ)/10^12,(v.2:ℚ)/10^12)
  else (0,0)
def proposal:=readPrice firstBoundary
def boundaryForm (w : Pair→ℚ×ℚ) : Terms 65 := all fun i : O=>all fun j : O=>
  weight ((w (i,j)).1/2) (atom (.sq (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.anchor i) (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.anchor j)))++
    weight (w (i,j)).2 (atom (.determinant (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.anchor i) (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.anchor j)))
def normForm : Terms 65:=all fun i : O=>atom (.scalar (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.anchor i) (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.anchor i))
def residual (k : Key) (w : Pair→ℚ×ℚ) := weight (1/total k) (weighted k)++
  (weight (-1) (boundaryForm w)++weight Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.epsilon normForm)
def checked (k : Key) (w : Pair→ℚ×ℚ) := portCheck k && (DiskCovering.N29.Lower.B15.Classification.OriginalHermitian.check (residual k w) && decide
  (0<total k ∧ (degrees.get k=2 ∨ degrees.get k=3) ∧
   (∀ j,K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.row ((K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.table (gAt (addresses.get k))).get j)∈K10.Classification.OwnerAnnulus.Fifteen.Ten.centers (gAt (addresses.get k))) ∧
   (∀ p : Pair,¬p.1<p.2 → w p=(0,0)) ∧
   ∀ t,Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.threshold≤Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.coefficient (ringKind k) w t))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem first : checked 0 proposal=true := by native_decide

/-- Every row has its own rounded 105-pair response in the same original cyclic order. -/
def boundaryAt (k : Key) : Vector (ℤ × ℤ) 105 := Vector.ofFn fun j =>
  let u := 210*k.val+2*j.val
  (referencePairs.getD u 0,referencePairs.getD (u+1) 0)
def allBoundary (k : Key) := readPrice (boundaryAt k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_non_alternating : ∀ k : Key, checked k (allBoundary k) = true := by native_decide

theorem retained_address : ∀ i : Id, price i = (-1) → i = 59 ∨ ∃ k : Key, i = addresses.get k := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
open Bridge.Classification.FifteenBridgeTrace.RunBook
theorem paid_exclude (k : Key) {U : Placement (gAt (addresses.get k)) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (outer : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(fullCap:ℝ)*r^2)
    (coreArea : shellArea U≤(coreCap:ℝ)*r^2)
    (budget : portCheck k=true → (∑ i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex,(portCoin k i:ℝ)/(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.den.get i:ℝ)*DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw i (U.center∘inside))≤(∑ i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex,(portCoin k i:ℝ))*r^2)
    (w : Pair→ℚ×ℚ) (ok : checked k w=true) : False := by
  obtain ⟨core,test⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨pd0,tab⟩:=Bool.and_eq_true_iff.mp test
  obtain ⟨pos,_,rows,triangle,coef⟩:=of_decide_eq_true tab
  obtain ⟨z,qa,top⟩:=paid_physical k C M cap coreArea outer rows (budget core)
  have ord : Bridge.Classification.FifteenBridgeTrace.RunBook.Ordered (z∘K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.anchor) U.angle := by simpa only [Function.comp_def,qa] using U.order
  have charge:=Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.price (ringKind k) w Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.threshold triangle coef ord
  have norm (i : O) : Geometry.Basic.dot (z (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.anchor i)) (z (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.anchor i))=1 := by
    rw [qa];have h:=U.order.unit_length i
    dsimp [sqNorm] at h;dsimp [Geometry.Basic.dot];nlinarith only [h]
  have norm' : value z normForm=15 := by simp [normForm,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,norm]
  have eval : value z (boundaryForm w)=Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.terminalValue w (z∘K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.anchor) := by
    simp only [boundaryForm,value_all,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_div,Rat.cast_ofNat,
      Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.terminalValue,Fintype.sum_prod_type,Function.comp_apply]
  have psd:=DiskCovering.N29.Lower.B15.Classification.OriginalHermitian.nonnegative (L:=residual k w) pd0 z
  simp only [residual,value_append,value_weight,eval,norm',Rat.cast_div,Rat.cast_one,Rat.cast_neg] at psd
  have mass : 0<(total k:ℝ) := by exact_mod_cast pos
  have bound:=mul_le_mul_of_nonneg_left top (by positivity : 0≤1/(total k:ℝ))
  rw [show (1/(total k:ℝ))*((total k:ℝ)*r^2)=r^2 by field_simp [mass.ne']] at bound
  have radius:=pow_le_pow_left₀ M.covering.1 cap 2
  simp only [Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.threshold,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow] at charge
  have excess : 0<(Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.margin:ℝ) := by norm_num [Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.margin]
  linarith only [psd,charge,bound,radius,excess]

theorem exclude (k : Key) {U : Placement (gAt (addresses.get k)) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (outer : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(fullCap:ℝ)*r^2)
    (w : Pair→ℚ×ℚ) (ok : checked k w=true) : ¬DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Fits C := by
  intro src
  apply paid_exclude k C M cap outer _ (portBudget C M src k) w ok
  simpa only [coreCap,Rat.cast_mul,Rat.cast_ofNat] using central C M src

def Remaining (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) :=
  (∀ (U : Placement (gAt 31) r) (C : Drawing D Q U),¬DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Fits C) ∧
  ∀ (k : Key) (U : Placement (gAt (addresses.get k)) r) (C : Drawing D Q U), ¬DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Fits C

theorem original (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (bounds : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(fullCap:ℝ)*r^2) :
    Remaining D Q := by
  constructor
  · intro U C;exact exclude 0 C M cap bounds proposal first
  · exact fun k _ C=>exclude k C M cap bounds (allBoundary k) (all_non_alternating k)

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus
