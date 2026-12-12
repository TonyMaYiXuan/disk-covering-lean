module

public import DiskCovering.N29.Lower.B15.Bridge.PlainAll
public import DiskCovering.N29.Lower.B15.Bridge.JointData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Joint
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (cross)
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped Classical BigOperators Fin.NatCast
noncomputable section

abbrev N := Plain.Net.Node
abbrev Tag := Fin 118
abbrev Key := Fin 91
def address (i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Id) := ((DiskCovering.Exact.Certificate.CompactStream.Payload.decode addresses).getD #[]).getD i.val (-1)
def kindCode (k : Key) := ((DiskCovering.Exact.Certificate.CompactStream.Payload.decode degrees).getD #[]).getD k.val 0
def coins (k : Key) (e : Tag) : ℚ :=
  let block := ((coinBlocks[k.val/16]?).bind DiskCovering.Exact.Certificate.CompactStream.Payload.decode).getD #[]
  (block.getD (118*(k.val%16)+e.val) 0:ℤ)

private def decodedAddresses : Array ℤ := (DiskCovering.Exact.Certificate.CompactStream.Payload.decode addresses).getD #[]
private def decodedDegrees : Array ℤ := (DiskCovering.Exact.Certificate.CompactStream.Payload.decode degrees).getD #[]
private def decodedCoinBlocks : Array (Array ℤ) := coinBlocks.map fun b => (DiskCovering.Exact.Certificate.CompactStream.Payload.decode b).getD #[]

@[no_expose] def addressFast (i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Id) : ℤ := decodedAddresses.getD i.val (-1)
@[csimp] theorem address_eq_fast : address = addressFast := by
  funext i
  unfold address addressFast decodedAddresses
  rfl

@[no_expose] def kindCodeFast (k : Key) : ℤ := decodedDegrees.getD k.val 0
@[csimp] theorem kindCode_eq_fast : kindCode = kindCodeFast := by
  funext k
  unfold kindCode kindCodeFast decodedDegrees
  rfl

@[no_expose] def coinsFast (k : Key) (e : Tag) : ℚ :=
  ((decodedCoinBlocks.getD (k.val / 16) #[]).getD (118 * (k.val % 16) + e.val) 0 : ℤ)

@[csimp] theorem coins_eq_fast : coins = coinsFast := by
  funext k e
  unfold coins coinsFast decodedCoinBlocks
  dsimp only
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases coinBlocks[k.val / 16]? <;> rfl
def shellN (i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Shell) := Plain.Net.site (inner (shell i))
def ownerN (i : Slot) := Plain.Net.site (outer i)
def poly {m : ℕ} [NeZero m] (v : Fin m→N) : Terms 68 :=
  weight (1/2) (all fun j : Fin m => atom (.determinant (v j) (v (j+1))))
def portForm (h : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.H) : Terms 68 :=
  all fun i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Shell => all fun j : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Shell =>
    weight (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.coeff h false i j) (atom (.scalar (shellN i) (shellN j)))++
    weight (-DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.coeff h true i j) (atom (.determinant (shellN i) (shellN j)))
def central : ℚ := 14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
def full : ℚ := 41*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-119/100
def annular : ℚ := full-8991/500
def cell (i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Id) (e : Tag) : Terms 68 :=
  if h : e.val<111 then
    let p := DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.edge (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.table (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i)) ⟨e.val,h⟩
    atom (.sq p.1 p.2)
  else if e=111 then weight (1/central) (poly shellN)
  else if e=112 then weight (1/full) (poly ownerN)
  else if e=113 then weight (1/annular) (poly ownerN++weight (-1) (poly shellN))
  else portForm ((e.val-114:ℕ):DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.H)
def weighted (i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Id) (k : Key) := all fun e : Tag => weight (coins k e) (cell i e)
def mass (k : Key) := ∑ e : Tag,coins k e

theorem poly_eval {m : ℕ} [NeZero m] (z : N→Point) (v : Fin m→N) :
    value z (poly v)=(∑ i,cross (z (v i)) (z (v (i+1))))/2 := by
  simp [poly,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value]
  ring

theorem port_eval (z : N→Point) (h : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.H) :
    value z (portForm h)=DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.cost h (z∘shellN) := by
  simp [portForm,DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.cost,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,sub_eq_add_neg]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
theorem placed (i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Id) (B : ChargePlacement (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i) r)
    (ports : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Charges B D) (budget : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Wallet B)
    (orig : ∀ j,DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.row ((DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.table (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i)).get j)∈centers (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i)) :
    ∃ (z : N→Point) (a : Slot→ℝ),Ordered (z∘Plain.Net.anchor) a ∧ ∀ e,value z (cell i e)≤r^2 := by
  obtain ⟨z,qa,cen,rods⟩ := DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.physical B _ orig
  have cp : value z (poly shellN)=DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.innerArea B := by
    simp only [poly_eval,shellN,cen,DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.innerArea,DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.area10]
  have op : value z (poly ownerN)=DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.ownerArea B := by
    simp only [poly_eval,ownerN,cen,DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.ownerArea,DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.outerArea]
  have pay {c : ℚ} {y : ℝ} (h : 0<c) (bounds : y≤(c:ℝ)*r^2) : ((1/c:ℚ):ℝ)*y≤r^2 := by
    have pos : (0:ℝ)<c := by exact_mod_cast h
    push_cast
    calc _ ≤ (1/(c:ℝ))*((c:ℝ)*r^2) := mul_le_mul_of_nonneg_left bounds (by positivity)
         _ = _ := by field_simp
  refine ⟨z,B.angle,by simpa only [Function.comp_def,qa] using B.order,fun e => ?_⟩
  by_cases early : e.val<111
  · simpa only [cell,dite_eq_left early,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value] using rods ⟨e.val,early⟩
  by_cases sc : e=111
  · subst e
    change value z (weight (1/central) (poly shellN))≤r^2
    rw [value_weight,cp]
    apply pay (by norm_num [central,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]);simpa [central] using budget.core
  by_cases oc : e=112
  · subst e
    change value z (weight (1/full) (poly ownerN))≤r^2
    rw [value_weight,op]
    apply pay (by norm_num [full,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]);simpa [full] using budget.whole
  by_cases ac : e=113
  · subst e
    change value z (weight (1/annular) (poly ownerN++weight (-1) (poly shellN)))≤r^2
    simp only [value_weight,value_append,cp,op,Rat.cast_neg,Rat.cast_one,neg_one_mul,←sub_eq_add_neg]
    apply pay (by norm_num [annular,full,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]);simpa [annular,full] using budget.shell.le
  simpa only [cell,dite_eq_right early,ite_eq_right sc,ite_eq_right oc,ite_eq_right ac,port_eval,Function.comp_def,shellN,cen] using
    ports.1 ((e.val-114:ℕ):DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.H)

theorem weighted_upper (i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Id) (k : Key) (z : N→Point) (positive : ∀ e,0≤coins k e)
    (actual : ∀ e,value z (cell i e)≤r^2) : value z (weighted i k)≤(mass k:ℝ)*r^2 := by
  simp only [weighted,value_all,value_weight,mass,Rat.cast_sum,Finset.sum_mul]
  exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (actual e) (by exact_mod_cast positive e))

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Joint
