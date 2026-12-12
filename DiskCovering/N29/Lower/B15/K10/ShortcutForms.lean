module

public import DiskCovering.N29.Lower.B15.K10.ShortcutData
public import DiskCovering.N29.Lower.B15.K10.CorePortPhysical
meta import DiskCovering.N29.Lower.B15.K10.ShortcutData
meta import DiskCovering.N29.Lower.B15.K10.CorePortPhysical

@[expose] public section

open Fin.NatCast

namespace DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Annulus.Short
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (Circle Fee N Pair avgCap boundaryForm coreCap crossedTerm fullCap normForm outerN ownerArea poly poly_eval polygon primary readPrice shellArea shellForm shellN shell_eval sideTerm strip stripCap whole)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O parity)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten (Drawing outer)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt price)
open Geometry.Basic (dot sqNorm)
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open Bridge.Classification.FifteenBridgeTrace.RunBook
open scoped BigOperators Classical
noncomputable section
abbrev Role := Fin 5
def get (k : Role) (j : ℕ) := fields.getD (358*k.val+j) 0
def start (k : Role) : S := ((get k 0).toNat:ℕ)
def step (k : Role) : S := ((get k 1).toNat:ℕ)
def hops (k : Role) := (get k 2).toNat
def degree (k : Role) := (get k 3).toNat
def fee (k : Role) (j : Fee) : ℚ := ((get k (4+j.val)).toNat:ℕ)
def fast (k : Role) : ℚ := ((get k 143).toNat:ℕ)
def port (k : Role) (j : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex) : ℚ := ((get k (144+j.val)).toNat:ℕ)
def limit (k : Role) : ℚ := (2*(hops k:ℚ))^2
def kind (k : Role) : Circle := if degree k=2 then .gram else .cubic
def triangular (k : Role) : Vector (ℤ×ℤ) 105 := Vector.ofFn fun j =>
  (get k (148+2*j.val),get k (149+2*j.val))
def priceAt (k : Role) := readPrice (triangular k)
def shortcuts (k : Role) : Terms 65 := atom (.sq (shellN (start k)) (shellN (start k+step k)))
def cost (k : Role) : Terms 65 := (all fun e : Fee=>weight (fee k e) (primary 59 e)) ++
  ((all fun i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex=>weight (port k i/(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.den.get i:ℚ)) (shellForm i)) ++
   weight (fast k/limit k) (shortcuts k))
def sumFees (k : Role) : ℚ := (∑ e,fee k e)+(∑ i,port k i)+fast k
def form (k : Role) := weight (1/sumFees k) (cost k) ++
  (weight (-1) (boundaryForm (priceAt k))++weight Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.epsilon normForm)
def ok (k : Role) := DiskCovering.N29.Lower.B15.Classification.OriginalHermitian.check (form k) && decide
  (0<sumFees k ∧ 0<limit k ∧ (degree k=2 ∨ degree k=3) ∧
   (∀ j, DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.row ((DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.table (gAt 59)).get j)∈centers (gAt 59)) ∧
   (∀ p : Pair,¬p.1<p.2 → priceAt k p=(0,0)) ∧
   ∀ t,Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.threshold≤Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.coefficient (kind k) (priceAt k) t)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allFive : ∀ k : Role,ok k=true := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem paid (k : Role) {U : Placement (gAt 59) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (coreArea : shellArea U≤(coreCap:ℝ)*r^2) (outer : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(fullCap:ℝ)*r^2)
    (rows : ∀ j,DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.row ((DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.table (gAt 59)).get j)∈centers (gAt 59))
    (portBound : ∀ i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw i (U.center∘inside)≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.den.get i:ℝ)*r^2)
    (dist : sqDist (U.center (inside (start k))) (U.center (inside (start k+step k)))≤(2*(hops k:ℝ)*r)^2)
    (hl : 0<limit k) :
    ∃ z : N→Point, (∀ j,z (Plain.Net.anchor j)=U.anchor j) ∧ value z (cost k)≤(sumFees k:ℝ)*r^2 := by
  let idx : Id:=59
  obtain ⟨z,qa,cen,rods⟩:=DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.physical U _ rows
  have hsh (i) : z (shellN i)=U.center (inside i):=cen _
  have hou (i) : z (outerN i)=U.center (outside i):=cen _
  have a : value z (poly shellN)=shellArea U := by simp only [poly_eval,polygon,shellArea,Function.comp_def,hsh]
  have b : value z (poly outerN)=ownerArea U := by simp only [poly_eval,polygon,ownerArea,Function.comp_def,hou]
  have lens (i) : value z (crossedTerm idx i)=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.leg U i := by simp [crossedTerm,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.leg,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,qa,hsh,idx]
  have side (i) : value z (sideTerm i)=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.sideSq U i := by simp [sideTerm,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.sideSq,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,hou]
  have W:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.wallet C M cap
  have pay {c : ℚ} {x : ℝ} (h : 0<c) (cost : x≤(c:ℝ)*r^2) : ((1/c:ℚ):ℝ)*x≤r^2 := by
    have pos : 0<(c:ℝ) := by exact_mod_cast h
    push_cast
    calc _≤(1/(c:ℝ))*((c:ℝ)*r^2) := mul_le_mul_of_nonneg_left cost (by positivity)
         _=_ := by field_simp [pos.ne']
  have paid (e : Fee) : value z (primary idx e)≤r^2 := by
    by_cases small : e.val<105
    · simpa only [primary,dite_eq_left small,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value] using rods ⟨e.val,small⟩
    simp only [primary,dite_eq_right small]
    split_ifs with c₁ c₂ c₃ c₄ parity
    · rw [value_weight,a];exact pay (by norm_num [coreCap,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]) coreArea
    · rw [value_weight,b,whole C];exact pay (by norm_num [fullCap,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]) outer
    · simp only [value_weight,value_append,a,b,Rat.cast_neg,Rat.cast_one,neg_one_mul,←sub_eq_add_neg]
      apply pay (by norm_num [stripCap,fullCap,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap])
      exact (strip U).trans (mul_le_mul_of_nonneg_right (by norm_num [stripCap,fullCap,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]) (sq_nonneg r))
    · rw [value_weight,value_all];simp_rw [lens]
      exact pay (by norm_num [avgCap]) (by simpa only [avgCap,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using W.average.le)
    · simp only [value_weight,value_append,lens,side]
      apply pay (by norm_num : (0:ℚ)<54/5)
      simpa only [Rat.cast_div,Rat.cast_ofNat] using W.first _
    · simp only [value_weight,value_append,lens,side]
      apply pay (by norm_num : (0:ℚ)<1219/130)
      simpa only [Rat.cast_div,Rat.cast_ofNat] using W.second _
  have b1:=Finset.sum_le_sum (s:=Finset.univ) (fun e _=>mul_le_mul_of_nonneg_left (paid e)
    (by dsimp [fee];positivity : 0≤(fee k e:ℝ)))
  have term (i) : value z (shellForm i)=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw i (U.center∘inside) := by rw [shell_eval];apply congrArg (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw i);funext j;exact hsh j
  have ppay (i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex) : (port k i:ℝ)/(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.den.get i:ℝ)*value z (shellForm i)≤(port k i:ℝ)*r^2 := by
    rw [term]
    have pos : 0 < (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.den.get i:ℝ) := by exact_mod_cast (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.sums i).2.1
    have nn : 0≤(port k i:ℝ) := by unfold port; positivity
    have bound:=mul_le_mul_of_nonneg_left (portBound i) (div_nonneg nn pos.le)
    convert bound using 1; field_simp [pos.ne']
  have b2:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>ppay i)
  have pos : 0<(limit k:ℝ) := by exact_mod_cast hl
  have hdist : value z (shortcuts k)≤(limit k:ℝ)*r^2 := by
    simp only [shortcuts,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,hsh,limit,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
    convert dist using 1; ring
  have nn : 0≤(fast k:ℝ) := by unfold fast; positivity
  have b3 : (fast k:ℝ)/(limit k:ℝ)*value z (shortcuts k)≤(fast k:ℝ)*r^2 := by
    have bound:=mul_le_mul_of_nonneg_left hdist (div_nonneg nn pos.le)
    convert bound using 1; field_simp [pos.ne']
  rw [←Finset.sum_mul] at b1 b2
  refine ⟨z,qa,?_⟩
  simp only [cost,value_append,value_weight,value_all,sumFees,Rat.cast_add,Rat.cast_div,Rat.cast_sum,add_mul]
  dsimp only [idx] at b1
  push_cast
  linarith only [b1,b2,b3]

theorem exclude (k : Role) {U : Placement (gAt 59) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (central : shellArea U≤(coreCap:ℝ)*r^2) (outer : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(fullCap:ℝ)*r^2)
    (portBound : ∀ i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw i (U.center∘inside)≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.den.get i:ℝ)*r^2)
    (dist : sqDist (U.center (inside (start k))) (U.center (inside (start k+step k)))≤(2*(hops k:ℝ)*r)^2) : False := by
  obtain ⟨pd0,tab⟩:=Bool.and_eq_true_iff.mp (allFive k)
  obtain ⟨pos,hl,_,rows,triangle,coef⟩:=of_decide_eq_true tab
  obtain ⟨z,qa,top⟩:=paid k C M cap central outer rows portBound dist hl
  have ord : Bridge.Classification.FifteenBridgeTrace.RunBook.Ordered (z∘Plain.Net.anchor) U.angle := by simpa only [Function.comp_def,qa] using U.order
  have charge:=Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.price (kind k) (priceAt k) Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.threshold triangle coef ord
  have norm (i : O) : Geometry.Basic.dot (z (Plain.Net.anchor i)) (z (Plain.Net.anchor i))=1 := by
    rw [qa];have h:=U.order.unit_length i
    dsimp [sqNorm] at h;dsimp [Geometry.Basic.dot];nlinarith only [h]
  have norm' : value z normForm=15 := by simp [normForm,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,norm]
  have eval : value z (boundaryForm (priceAt k))=Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.terminalValue (priceAt k) (z∘Plain.Net.anchor) := by
    simp only [boundaryForm,value_all,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_div,Rat.cast_ofNat,
      Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.terminalValue,Fintype.sum_prod_type,Function.comp_apply]
  have psd:=DiskCovering.N29.Lower.B15.Classification.OriginalHermitian.nonnegative (L:=form k) pd0 z
  simp only [form,value_append,value_weight,eval,norm',Rat.cast_div,Rat.cast_one,Rat.cast_neg] at psd
  have mass : 0<(sumFees k:ℝ) := by exact_mod_cast pos
  have bound:=mul_le_mul_of_nonneg_left top (by positivity : 0≤1/(sumFees k:ℝ))
  rw [show (1/(sumFees k:ℝ))*((sumFees k:ℝ)*r^2)=r^2 by field_simp [mass.ne']] at bound
  have radius:=pow_le_pow_left₀ M.covering.1 cap 2
  simp only [Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.threshold,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow] at charge
  have excess : 0<(Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.margin:ℝ) := by norm_num [Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.margin]
  linarith only [psd,charge,bound,radius,excess]

end
end DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Annulus.Short
