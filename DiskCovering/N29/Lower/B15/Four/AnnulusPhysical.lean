module

public import DiskCovering.N29.Lower.B15.Four.AnnulusPorts
public import DiskCovering.N29.Lower.B15.Bridge.JointCircle

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement centers inside outside raw)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt table)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O parity)
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators Classical
noncomputable section
abbrev N:=K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.Node
abbrev Fee:=Fin 139
def shellN (i : S) :=K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.site (inside i)
def outerN (i : O) :=K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.site (outside i)
def poly {m : ℕ} [NeZero m] (w : Fin m→N) : Terms 65 :=
  weight (1/2) (all fun j=>atom (.determinant (w j) (w (j+1))))
def crossedTerm (idx : Id) (i : O) : Terms 65:=atom (.sq (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.anchor i) (shellN (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.pick (gAt idx) i).1))
def sideTerm (i : O) : Terms 65:=atom (.sq (outerN i) (outerN (i+1)))
def coreCap : ℚ:=16*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
def fullCap : ℚ:=41*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-27/100
def stripCap : ℚ:=fullCap-8991/500
def avgCap : ℚ:=15*(107/25)
def primary (idx : Id) (e : Fee) : Terms 65 :=
  if h : e.val<105 then
    let p:=K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.edge (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.table (gAt idx)) ⟨e.val,h⟩
    atom (.sq p.1 p.2)
  else if e=105 then weight (1/coreCap) (poly shellN)
  else if e=106 then weight (1/fullCap) (poly outerN)
  else if e=107 then weight (1/stripCap) (poly outerN++weight (-1) (poly shellN))
  else if e=108 then weight (1/avgCap) (all (crossedTerm idx))
  else
    let i : O:=⟨(e.val-109)/2,by omega⟩
    if (e.val-109)%2=0 then weight (1/(54/5)) (crossedTerm idx i++weight (9/4) (sideTerm i))
    else weight (1/(1219/130)) (crossedTerm idx i++weight (23/13) (sideTerm i))
def shellForm (p : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex) : Terms 65:=all fun i : S=>all fun j : S=>
    weight (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.rr p i j) (atom (.scalar (shellN i) (shellN j)))++
    weight (-(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.ii p i j:ℚ)) (atom (.determinant (shellN i) (shellN j)))
def feeCoin (k : Key) (e : Fee) :=coin k ⟨e.val,by omega⟩
def primaryMass (k : Key) := ∑ e,feeCoin k e
def portMass (k : Key) := ∑ i,portCoin k i
def total (k : Key) :=primaryMass k+portMass k
def weighted (k : Key) := (all fun e : Fee=>weight (feeCoin k e) (primary (addresses.get k) e))++
  all fun i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex=>weight (portCoin k i/(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.den.get i:ℚ)) (shellForm i)

theorem poly_eval {m : ℕ} [NeZero m] (z : N→Point) (w : Fin m→N) : value z (poly w)=polygon (z∘w) := by
  simp [poly,polygon,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value]; ring

theorem shell_eval (z : N→Point) (i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex) : value z (shellForm i)=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw i (z∘shellN) := by
  simp only [shellForm,value_all,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_intCast,
    Rat.cast_neg,neg_mul,←sub_eq_add_neg,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw,Function.comp_apply]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem paid_physical (k : Key) {U : Placement (gAt (addresses.get k)) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (coreArea : shellArea U≤(coreCap:ℝ)*r^2) (outer : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(fullCap:ℝ)*r^2)
    (rows : ∀ j,K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.row ((K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.table (gAt (addresses.get k))).get j)∈centers (gAt (addresses.get k))) (core : (∑ i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex,(portCoin k i:ℝ)/(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.den.get i:ℝ)*DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw i (U.center∘inside))≤(∑ i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex,(portCoin k i:ℝ))*r^2) :
    ∃ z : N→Point, (∀ j,z (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.anchor j)=U.anchor j) ∧ value z (weighted k)≤(total k:ℝ)*r^2 := by
  let idx:=addresses.get k
  obtain ⟨z,qa,cen,rods⟩:=K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.physical U _ rows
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
  have base:=Finset.sum_le_sum (s:=Finset.univ) (fun e _=>mul_le_mul_of_nonneg_left (paid e)
    (by dsimp [feeCoin,coin];positivity : 0≤(feeCoin k e:ℝ)))
  have ps (i) : value z (shellForm i)=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw i (U.center∘inside) := by rw [shell_eval];apply congrArg (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw i);funext j;exact hsh j
  refine ⟨z,qa,?_⟩
  simp only [weighted,value_append,value_all,value_weight,ps,Rat.cast_div,Rat.cast_natCast,total,primaryMass,portMass,Rat.cast_add,Rat.cast_sum,add_mul]
  rw [←Finset.sum_mul] at base
  exact add_le_add base core

theorem physical (k : Key) {U : Placement (gAt (addresses.get k)) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (src : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Fits C) (outer : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(fullCap:ℝ)*r^2)
    (rows : ∀ j,K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.row ((K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.table (gAt (addresses.get k))).get j)∈centers (gAt (addresses.get k))) (ok : portCheck k=true) :
    ∃ z : N→Point, (∀ j,z (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.Net.anchor j)=U.anchor j) ∧ value z (weighted k)≤(total k:ℝ)*r^2 := by
  apply paid_physical k C M cap _ outer rows (portBudget C M src k ok)
  simpa only [coreCap,Rat.cast_mul,Rat.cast_ofNat] using central C M src

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus
