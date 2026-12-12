module

public import DiskCovering.N29.Lower.B16.ShiftFormValues
public import DiskCovering.N29.Lower.B16.ShiftGramData
public import DiskCovering.Energy.Graph.RationalGramRemainder
meta import DiskCovering.N29.Lower.B16.ShiftFormValues
meta import DiskCovering.N29.Lower.B16.ShiftGramData
meta import DiskCovering.Energy.Graph.RationalGramRemainder

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.Price
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open DiskCovering.Energy.Graph.RationalGramRemainder (Certificate GramRow)
open scoped BigOperators

abbrev C := Fin 148
def lr := (Exact.Certificate.PackedData.decode GramData.realLower).getD #[]
def li := (Exact.Certificate.PackedData.decode GramData.imagLower).getD #[]
def piv := (Exact.Certificate.PackedData.decode GramData.pivots).getD #[]
def side (i : C) := i.val<74
instance (i : C) : Decidable (side i) := by unfold side;infer_instance
def lower (i k : C) : ℤ :=
  let a:=i.val%74
  let b:=k.val%74
  let idx:=a*(a+1)/2+b
  if a<b then 0 else if side i↔side k then lr.getD idx 0
  else if side i then -(li.getD idx 0) else li.getD idx 0

def column (k : C) : GramRow :=
  ⟨(piv.getD (k.val%74) 0:ℚ)/((GramData.scale:ℚ)*2^(3*GramData.bits)),
   (Vector.ofFn (fun i : C => (lower i k:ℚ))).toArray⟩
def certificate : Certificate := ⟨(Vector.ofFn column).toArray,#[],0⟩

def grid : C→C→ℚ := matrix totalForm

def gramCheck : Bool :=
  let A:=Exact.Certificate.FiniteTable.materialize grid
  let cert:=certificate
  let R:=Exact.Certificate.FiniteTable.materialize (DiskCovering.Energy.Graph.RationalGramRemainder.remainder A.get cert)
  decide (lr.size=2775 ∧ li.size=2775 ∧ piv.size=74 ∧
    (∀ k : Fin cert.positive.size,0≤cert.positive[k].weight ∧ cert.positive[k].vector.size=148) ∧
    (∀ i j,R.get i j=R.get j i) ∧ ∀ i,(∑ j,if i=j then 0 else |R.get i j|)≤R.get i i)

theorem gram_sound (ok : gramCheck=true) (z : Node→Point) : 0≤Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value z totalForm := by
  simp only [gramCheck,Exact.Certificate.FiniteTable.materialize_get,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,weights,sym,dominant⟩:=ok
  have hc : DiskCovering.Energy.Graph.RationalGramRemainder.check (matrix totalForm) certificate=true := by
    have holds : DiskCovering.Energy.Graph.RationalGramRemainder.Conditions grid certificate := by
      refine ⟨le_rfl,weights,?_,sym,dominant⟩
      intro k
      exact Fin.elim0 k
    change DiskCovering.Energy.Graph.RationalGramRemainder.check grid certificate=true
    unfold DiskCovering.Energy.Graph.RationalGramRemainder.check
    rw [decide_eq_true_eq]
    exact holds
  have hp := DiskCovering.Energy.Graph.RationalGramRemainder.check_lower (matrix totalForm) certificate hc (coords z)
  let _ : IsEmpty (Fin certificate.negative.size) := (inferInstance : IsEmpty (Fin 0))
  have e : certificate.eta=0 := rfl
  simpa [e,DiskCovering.Energy.Graph.RationalGramRemainder.scalarQuad,value_eq] using hp

set_option maxRecDepth 16384 in
theorem actual_costs : costs=true ∧ spent=GramData.expectedBudget := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem actual_gram : gramCheck=true := by native_decide

noncomputable section
theorem excluded {p : Pose} {h o : O→Point} {s : Shell→Point} {r : ℝ} (Z : Placed p h o s r)
    (P : Paid Z.z r) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : False := by
  have costsOK := of_decide_eq_true (show costs=true from actual_costs.1)
  obtain ⟨_,_,_,nonneg,strict⟩:=costsOK
  have rowBound (i : Id) : (weightAt i:ℝ)*Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value Z.z (row (source i))≤
      (weightAt i:ℝ)*(budget (source i):ℝ) := by
    have v:=valid Z P hr hu (source i)
    cases b : equality (source i) with
    | true =>
      have eq : Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value Z.z (row (source i))=(budget (source i):ℝ) := by simpa only [Valid,b,ite_true] using v
      rw [eq]
    | false =>
      apply mul_le_mul_of_nonneg_left (by simpa only [Valid,b,Bool.false_eq_true,ite_false] using v)
      exact_mod_cast nonneg i b
  have bill:= Finset.sum_le_sum (s:=Finset.univ) (fun i _ => rowBound i)
  have total : (spent:ℝ)=∑ i,(weightAt i:ℝ)*(budget (source i):ℝ) := by simp [spent]
  rw [←total] at bill
  have psd:=gram_sound actual_gram Z.z
  simp only [totalForm,value_all,value_weight,Rat.cast_intCast] at psd
  exact (not_le_of_gt (show (spent:ℝ)<0 by exact_mod_cast strict)) (psd.trans bill)
end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.Price
