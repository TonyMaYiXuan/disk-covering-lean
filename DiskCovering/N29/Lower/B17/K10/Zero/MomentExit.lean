module

public import DiskCovering.N29.Lower.B17.K10.Zero.CommonData
public import DiskCovering.N29.Lower.Residual.Bridge.GaussianProposal
meta import DiskCovering.N29.Lower.B17.K10.Zero.CommonData
meta import DiskCovering.N29.Lower.Residual.Bridge.GaussianProposal

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (inner)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (checked)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver Residual.Receiver00 Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped Classical BigOperators Fin.NatCast
noncomputable section
abbrev Id:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id
abbrev Node:=Fin 72
abbrev Small:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.Node
abbrev S:=Central.Classification.SeventeenCentral.Annular.ShellSlot
abbrev R:=Terms 72
abbrev Price:=Fin 174
def address (i : Id) := addresses.getD i.val 0
def srcDegree (i : Id) := degreeData.getD (address i - 1) 0
def allWeights (i : Id) : Array Nat :=
  let off := (address i - 1) * 174
  Array.ofFn fun j : Fin 174 => sourceWeight.getD (off + j.val) 0
def priceOf (i : Id) (t : Price) :=(allWeights i).getD t.val 0
def g (i : Id) :=digit (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.exteriorCode i)
def runs (i : Id) :=List.ofFn (g i)
def oa (a : Slot) : Node:=Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor a
def own (a : Slot) : Node:=⟨17+a.val,by omega⟩
def sh (a : S) : Node:=⟨34+a.val,by omega⟩
def apex (i : Id) (j : Slot):=sh (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.support (g i) j)
def aux : Node:=71
def compress (j : Small) : Node:=if j.val<44 then (j.val:Nat) else (j.val-2:Nat)
def expand (j : Node) : Small:=if j.val<44 then (j.val:Nat) else (j.val+2:Nat)
def source (i : Id) :=(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.sourceRods (runs i)).toArray
def ends (i : Id) (j : Fin 115) :=let e:=(source i).getD j.val (0,0);(compress e.1,compress e.2)
def paidEdge (e : Small×Small) :=expand (compress e.1)=e.1 ∧ expand (compress e.2)=e.2 ∧ compress e.1≠aux ∧ compress e.2≠aux
instance (e : Small×Small) : Decidable (paidEdge e):=by unfold paidEdge;infer_instance
theorem records : ∀ i : Id,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=2 ↔ 0<address i ∧ address i≤941 :=by native_decide
theorem sources : ∀ i : Id,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=2 → (srcDegree i=2 ∨ srcDegree i=3) ∧ (allWeights i).size=174 ∧
    (allWeights i).all (fun v=>decide (0<v))=true ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.checked (runs i)=true ∧
    (source i).size=115 ∧ (source i).all (fun e=>decide (paidEdge e))=true :=by native_decide

def sq (a b : Node) : R:=atom (.sq a b)
def xy (a b : Node) : R:=atom (.scalar a b)
def det (a b : Node) : R:=atom (.determinant a b)
def poly {n : Nat} [NeZero n] (x : Fin n→Node) : R:=all fun i=>weight (1/2) (det (x i) (x (i+1)))
def pair (a b c d : Node) : R:=xy a c++weight (-1) (xy a d)++weight (-1) (xy b c)++xy b d
def across (i : Id) (j : Slot) : R:=
  let a:=oa j;let b:=own j;let c:=apex i j;let d:=own (j+1)
  sq a b++sq c d++weight 2 (pair a b c d)++weight (49/10) (sq a b)
def tariff (i : Id) (j : Slot) (h : ℚ) : R:=sq (oa j) (apex i j)++weight (1+1/(2*h)) (sq (own j) (own (j+1)))
def port (k : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Port) : R :=all fun i : S=>all fun j : S=>
  weight (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.rr k i j) (xy (sh i) (sh j))++weight (-(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.ii k i j:ℚ)) (det (sh i) (sh j))
inductive Tag where
  | leg (i : Fin 115)
  | inner | outer | net | mean
  | side (j : Slot) (second : Bool)
  | affine (j : Slot)
  | central (k : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Port)
def tag (t : Price) : Tag:=
  if h:t.val<115 then .leg ⟨t.val,h⟩ else if t.val=115 then .inner else if t.val=116 then .outer else if t.val=117 then .net else if t.val=118 then .mean
  else if t.val<170 then let k:=t.val-119;let j:Slot:=((k/3 : Nat) : Slot)
    if k%3=2 then .affine j else .side j (decide (k%3=1))
  else .central (t.val-170:Nat)
def scale (i : Id) : Tag→ℚ
  | .leg _=>1
  | .inner=>12*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top
  | .outer=>39*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top
  | .net=>39*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top-DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.floorAt i
  | .mean=>17*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.mean
  | .side _ flag=>let h:ℚ:=if flag then 13/20 else 2/5;5+2*h+2/h
  | .affine _=>59/10
  | .central k=>DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k
def row (i : Id) : Tag→R
  | .leg e=>sq (ends i e).1 (ends i e).2
  | .inner=>poly sh
  | .outer=>poly own
  | .net=>poly own++weight (-1) (poly sh)
  | .mean=>all fun j=>sq (oa j) (apex i j)
  | .side j flag=>tariff i j (if flag then 13/20 else 2/5)
  | .affine j=>across i j
  | .central k=>port k
def normalized (i : Id) (t : Price) : R:=weight (1/scale i (tag t)) (row i (tag t))
def wallet (i : Id) : R:=all fun t=>weight (priceOf i t) (normalized i t)
def mass (i : Id) :=∑ t : Price,priceOf i t
def polynomial (i : Id) : R:=weight (1/(mass i:ℚ)) (wallet i)++xy aux aux
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (inner)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (raw)
open Geometry.Basic (dot length length_nonneg length_sq sqNorm vadd vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver Residual.Receiver00 Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {r : ℝ}
attribute [local irreducible] g
structure Placement (i : Id) (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (g i) r) where
  z : Node→Point
  unused : z aux=(0,0)
  hands : ∀ j : Slot,z (oa j)=U.points j.val
  owners : ∀ j : Slot,z (own j)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U j
  shells : ∀ j : S,z (sh j)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U j
  rods : ∀ e : Fin 115,sqDist (z (ends i e).1) (z (ends i e).2)≤r^2

theorem place (i : Id) (src : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=2) (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (g i) r) : Nonempty (Placement i U):=by
  obtain ⟨_,_,_,valid,len,edges⟩:=sources i src
  have agree:∀ j : Fin (runs i).length,g i (j.val:S)=(runs i)[j.val]:=by
    intro j
    have small : j.val < 10 := by simpa only [runs,List.length_ofFn] using j.isLt
    calc
      g i (j.val:S) = g i ⟨j.val,small⟩ :=
        congrArg (g i) (Fin.ext (Nat.mod_eq_of_lt small))
      _ = (runs i)[j.val] :=
        (List.getElem_ofFn (f:=g i)
          (show j.val < (List.ofFn (g i)).length from j.isLt)).symm
  obtain ⟨Z⟩:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.actual U (runs i) valid agree
  let z:=fun j : Node=>if j=aux then (0,0) else Z.z (expand j)
  have labels : (∀ j,oa j≠aux ∧ expand (oa j)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.anchor j) ∧
      (∀ j,own j≠aux ∧ expand (own j)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.windowSite (Central.Classification.SeventeenCentral.Annular.o j)) ∧
      (∀ j,sh j≠aux ∧ expand (sh j)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.windowSite (Central.Classification.SeventeenCentral.Annular.sh j)):=by decide
  refine ⟨⟨z,by simp [z],fun j=>by simp only [z,ite_eq_right (labels.1 j).1,(labels.1 j).2,Z.anchors],
    fun j=>by simp only [z,ite_eq_right (labels.2.1 j).1,(labels.2.1 j).2,Z.sites,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner],
    fun j=>by simp only [z,ite_eq_right (labels.2.2 j).1,(labels.2.2 j).2,Z.sites,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint],?_⟩⟩
  intro e;have h:e.val<(source i).size:=by rw [len];exact e.isLt
  let v:=(source i)[e.val]
  have guards:paidEdge v:=of_decide_eq_true (Array.all_eq_true.mp edges e.val h)
  have mem:v∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.sourceRods (runs i):=by
    have live:v∈(source i).toList:=Array.getElem_mem_toList h
    simpa [source] using live
  have raw:=Z.paid v mem
  have endEq:ends i e=(compress v.1,compress v.2):=by
    simp only [ends,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem h,Option.getD_some,v]
  rw [endEq];simp only [z,ite_eq_right guards.2.2.1,ite_eq_right guards.2.2.2,guards.1,guards.2.1]
  simpa only [length_sq,sqDist,sqNorm,vsub] using pow_le_pow_left₀ (length_nonneg _) raw 2

theorem poly_eval {m : Nat} [NeZero m] (z : Node→Point) (f : Fin m→Node) :
    value z (poly f)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (z∘f):=by
  simp only [poly,value_all,value_weight,value_one,det,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area,Function.comp_apply]
  rw [←Finset.mul_sum];ring

theorem rates (i : Id) (t : Tag) : 0<scale i t:=by
  cases t with
  | leg=>norm_num [scale]
  | inner=>norm_num [scale,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top]
  | outer=>norm_num [scale,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top]
  | net=>
    have bound:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.floorAt i≤12*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top:=(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.table.2.2.2 i).2
    dsimp [scale];linarith only [bound,(show (0:ℚ)<DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top by norm_num [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top])]
  | mean=>norm_num [scale,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.mean]
  | side j b=>cases b <;> norm_num [scale]
  | affine=>norm_num [scale]
  | central k=>
    change (0:ℚ)<(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℚ)
    exact_mod_cast ((DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.positive 0 k).2.1)

theorem row_cap {i : Id} (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (g i) r) (Z : Placement i U)
    (crossed : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.Paid U) (areas : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Costs U i)
    (ports : ∀ k,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℝ)*r^2) (t : Tag) :
    value Z.z (row i t)≤(scale i t:ℝ)*r^2:=by
  have own:Z.z∘own=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U:=funext Z.owners
  have sh:Z.z∘CommonResponse.sh=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U:=funext Z.shells
  have leg (j : Slot) : value Z.z (sq (oa j) (apex i j))=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.leg U j:=by simp only [sq,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Z.hands,apex,Z.shells,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.leg,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint]
  have pairBill (j : Slot) : value Z.z (sq (CommonResponse.own j) (CommonResponse.own (j+1)))=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.sideSq U j:=by
    simp only [sq,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Z.owners,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.sideSq,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner]
  cases t with
  | leg e=>simpa [row,scale,sq,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value] using Z.rods e
  | inner=>simpa only [row,scale,poly_eval,sh,Rat.cast_mul,Rat.cast_ofNat] using areas.shell_bound
  | outer=>simpa only [row,scale,poly_eval,own,Rat.cast_mul,Rat.cast_ofNat] using areas.owner_bound
  | net=>simpa only [row,scale,value_append,value_weight,poly_eval,own,sh,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_one,neg_one_mul,sub_eq_add_neg] using areas.net_bound
  | mean=>simpa only [row,scale,value_all,leg,Rat.cast_mul,Rat.cast_ofNat] using crossed.average.le
  | side j b=>
    cases b <;> dsimp only [row,scale,tariff,Bool.false_eq_true,ite_false,ite_true] <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,value_append,value_weight,pairBill,leg,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] <;>
      first | exact crossed.side_cost j (2/5) (by norm_num) | exact crossed.side_cost j (13/20) (by norm_num)
  | affine j=>
    have fee:=crossed.affine_cost j
    simp only [row,scale,across,sq,pair,xy,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Z.hands,Z.owners,apex,Z.shells,
      Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_one]
    dsimp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.charge,DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint,sqNorm,sqDist,vadd,vsub,dot] at fee ⊢
    nlinarith only [fee]
  | central k=>simpa only [row,port,scale,value_all,value_append,value_weight,value_one,det,xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Z.shells,
      DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.raw,Rat.cast_intCast,Rat.cast_natCast,Rat.cast_neg,neg_mul,sub_eq_add_neg] using ports k

theorem original_budget (i : Id) (src : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=2) (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (g i) r) (Z : Placement i U)
    (crossed : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.Paid U) (areas : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Costs U i) (ports : ∀ k,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℝ)*r^2) :
    value Z.z (polynomial i)≤r^2:=by
  have one (t : Price) : value Z.z (normalized i t)≤r^2:=by
    rw [normalized,value_weight,Rat.cast_div,Rat.cast_one,one_div_mul_eq_div]
    apply (div_le_iff₀ (show (0:ℝ)<(scale i (tag t):ℝ) by exact_mod_cast rates i (tag t))).mpr
    simpa only [mul_comm (r^2)] using row_cap U Z crossed areas ports (tag t)
  have total : value Z.z (wallet i)≤(mass i:ℝ)*r^2:=by
    simp only [wallet,value_all,value_weight,Rat.cast_natCast,mass,Nat.cast_sum,Finset.sum_mul]
    exact Finset.sum_le_sum (fun t _=>mul_le_mul_of_nonneg_left (one t) (Nat.cast_nonneg _))
  have pos:0<mass i:=by
    have ass:=sources i src
    have h:(0:Nat)<(allWeights i).size:=by rw [ass.2.1];decide
    have v:=of_decide_eq_true (Array.all_eq_true.mp ass.2.2.1 0 h)
    have first:0<priceOf i 0:=by simpa [priceOf,Array.getD,h] using v
    exact first.trans_le (Finset.single_le_sum (f:=fun t=>priceOf i t) (fun _ _=>Nat.zero_le _) (Finset.mem_univ 0))
  have zero : dot (0,0) (0,0)=0:=by norm_num [dot]
  simp only [polynomial,xy,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Z.unused,zero,add_zero,
    Rat.cast_div,Rat.cast_one,Rat.cast_natCast,one_div_mul_eq_div]
  apply (div_le_iff₀ (by exact_mod_cast pos : (0:ℝ)<mass i)).mpr
  exact le_trans total (by rw [mul_comm])
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Pair gram)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (check raw)
open Geometry.Basic (dot length_nonneg sqNorm)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver Residual.Receiver00 Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook
open scoped Classical BigOperators
noncomputable section
variable {r : ℝ}
def proposal (i : Id) :=_root_.Id.run do
  let m:=Exact.Certificate.FiniteTable.materialize (matrix (polynomial i))
  let tab:=Array.ofFn fun a : Node=>Array.ofFn fun b : Node=>
    let x:=Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Gaussian.order a;let y:=Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Gaussian.order b
    (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Gaussian.quantize (m.get (ix false x) (ix false y)),
     Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Gaussian.quantize (-(m.get (ix false x) (ix true y))))
  return (List.range 55).foldlM Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Gaussian.step tab
def threshold : ℚ:=Root.cap^2+17*Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.epsilon+1/10^10
def residual (i : Id) (w : Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ) : R:=polynomial i++(weight (-1) (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.boundaryForm w)++weight Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.epsilon Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.unitForm)
def angleTest (k : Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (w : Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ) :=decide (∀ t,threshold≤Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.coefficient k w t)
def signedTest (i : Id) :=
  match proposal i with
  | none=>false
  | some t=>let w:=Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Gaussian.price t
    let d:=if srcDegree i=2 then Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind.gram else .cubic
    B15.Classification.OriginalHermitian.check (residual i w) && (angleTest d w || angleTest .quartic w)
theorem fixed_fails (i : Id) (src : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=2) (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (g i) r) (cap : r≤(Root.cap:ℝ))
    (crossed : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.Paid U) (areas : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Costs U i) (ports : ∀ k,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℝ)*r^2) :
    signedTest i=false:=by
  unfold signedTest
  cases h:proposal i with
  | none=>rfl
  | some t=>
    let w:=Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Gaussian.price t;let d:=if srcDegree i=2 then Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind.gram else .cubic
    cases verdict:(B15.Classification.OriginalHermitian.check (residual i w) && (angleTest d w || angleTest .quartic w)) with
    | false=>exact verdict
    | true=>
      obtain ⟨pdok,dgood⟩:=Bool.and_eq_true_iff.mp verdict
      obtain ⟨k,coeff⟩ : ∃ e,angleTest e w=true:=by
        rcases Bool.or_eq_true_iff.mp dgood with l|u
        · exact ⟨d,l⟩
        · exact ⟨.quartic,u⟩
      obtain ⟨Z⟩:=place i src U
      let q:=Z.z∘Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor
      have same (j : Slot):q j=U.points j.val:=Z.hands j
      have ord:OrderedAnchors q U.gaps:=⟨fun j=>by rw [same];exact U.winding.unit_length j,
        fun j=>(U.winding.bounded j).1,fun j=>(U.winding.bounded j).2,U.winding.winding,fun j=>by rw [same,same];exact U.winding.transport j⟩
      have top:=original_budget i src U Z crossed areas ports
      have psd:=B15.Classification.OriginalHermitian.nonnegative pdok Z.z
      have val:value Z.z (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.boundaryForm w)=Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.terminalValue w q:=by
        simp only [Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.boundaryForm,value_all,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_div,Rat.cast_ofNat,
          Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.terminalValue,Fintype.sum_prod_type,q,Function.comp_apply]
      have each (j : Slot) : dot (Z.z (Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor j)) (Z.z (Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor j))=1:=by
        have one:=U.winding.unit_length j
        rw [show Z.z (Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor j)=U.points j.val from Z.hands j];dsimp [dot,sqNorm] at one ⊢;linarith only [one]
      have unit:value Z.z Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.unitForm=17:=by simp [Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.unitForm,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,each]
      simp only [residual,value_append,value_weight,Rat.cast_neg,Rat.cast_one,val,unit] at psd
      have low:=Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.price k w threshold (fun p bad=>by simp [w,Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Gaussian.price,bad]) (of_decide_eq_true coeff) ord
      have rp:0≤r:=(length_nonneg _).trans (U.tips 0 (Central.Classification.SeventeenCentral.Annular.o 0) (Or.inl rfl))
      have lim:=pow_le_pow_left₀ rp cap 2
      simp only [threshold,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] at low
      exact (by linarith only [low,psd,lim,top] : False).elim
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (checked raw)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

def ticket (s : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) (i : Id) :=(List.finRange 4).all (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked s) && signedTest i

theorem pure (s : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) (i : Id) (early : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=2) {f : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat} (hit : f=g i)
    (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical f r) (cap : r≤(Root.cap:ℝ)) (crossed : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.Paid U) (areas : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Costs U i)
    (ports : ∀ k : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Port,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked s k=true→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℝ)*r^2) : ticket s i=false:=by
  subst f
  unfold ticket
  cases c:(List.finRange 4).all (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked s) with
  | false=>rfl
  | true=>simpa only [Bool.true_and] using fixed_fails i early U cap crossed areas (fun k=>ports k (List.all_eq_true.mp c k (by simp)))

structure Located (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Linked D Q hb cover where
  original_responses : (origins D hb).card=0 →
    let C:=toLinked.toCoordinates
    ∃ i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id,∃ p : Central.Classification.SeventeenCentral.Catalog.Pose,∃ s b,
      width C.cumulative p=g i ∧ (∀ j,width C.cumulative C.pose j=g i (perm s b j)) ∧
      DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.dispatch C i ∧ (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i≤1→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.fixed i=false) ∧ (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=2→ticket C.key i=false) ∧
      ∃ U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.Paid U ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Costs U i ∧
        (∀ k : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Port,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked C.key k=true → DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℝ)*r^2)

theorem original_responses (D : PhysicalDiagram d mark r) (cap : r≤(Root.cap:ℝ)) (stock : Nonempty (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Linked D Q hb cover)) :
    Nonempty (Located D Q hb cover):=by
  obtain ⟨R⟩:=stock;refine ⟨⟨R,?_⟩⟩;intro none
  let C:=R.toCoordinates
  obtain ⟨i,p,s,b,c,w,src,prior,U,paid,loc,cost,ports⟩:=R.original_ports none
  exact ⟨i,p,s,b,c,w,src,prior,fun h=>pure C.key i h c U cap paid cost ports,U,paid,loc,cost,ports⟩
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments
def rates : Vector ℚ 2:=#v[(49/10),(104/5)]
def intercepts : Vector ℚ 2:=#v[(147/500),(-13/4)]
def floors : Vector ℚ 2:=#v[(1789/50),(1886/25)]
def depths : Vector Nat 2:=#v[(11),(13)]
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (depth high)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven.Ear Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped Classical BigOperators
noncomputable section
abbrev K:=Fin 2
def q : ℚ:=3609/800
def xlo (b : ℚ) :=lowerRoot (q^2-b^2)
def yhi (a : ℚ) :=lowerRoot (1-a^2)+1/rootScale
def base (a b : ℚ) :=(xlo b-yhi a)*a/q
def top (a b : ℚ) :=lowerRoot (1-(base a b)^2)+1/rootScale
def radial (a b : ℚ) :=q-1-2*top a b
def leaf (k : K) (a b : ℚ) :=
  let θ:=B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.asinProposal (b/q)
  decide (0≤a ∧ b≤1 ∧ 0≤xlo b ∧ (xlo b)^2≤q^2-b^2 ∧
    0≤yhi a ∧ 1-a^2≤(yhi a)^2 ∧ yhi a≤xlo b ∧
    0≤top a b ∧ 1-(base a b)^2≤(top a b)^2 ∧ 0≤radial a b ∧
    2*rates.get k*θ+intercepts.get k<(radial a b)^(k.val+1)) &&
    Exact.Interval.InverseTrigUpper.asinCheck (b/q) θ
def run (k : K) (a b : ℚ) : Nat→Bool
  | 0=>leaf k a b
  | n+1=>leaf k a b || (run k a ((a+b)/2) n && run k ((a+b)/2) b n)
theorem receipts : ∀ k,0<rates.get k ∧ run k 0 1 (depths.get k)=true ∧
    floors.get k<2*(3141592/1000000)*rates.get k+17*intercepts.get k:=by native_decide

theorem scalar (k : K) {a b : ℚ} {u s h θ rad : ℝ} (low : (a:ℝ)≤u) (high : u≤(b:ℝ))
    (sp : 0≤s) (obs : Real.sqrt ((q:ℝ)^2-u^2)-Real.sqrt (1-u^2)≤s) (leg : (s*u/(q:ℝ))^2≤h)
    (distance : (q:ℝ)-1-2*Real.sqrt (1-h)≤rad) (turn : θ=2*Real.arcsin (u/(q:ℝ))) (fuel : Nat) (ok : run k a b fuel=true) :
    (rates.get k:ℝ)*θ+(intercepts.get k:ℝ)<rad^(k.val+1) :=by
  have qp:0<(q:ℝ):=by norm_num [q]
  have positive:0<(rates.get k:ℝ):=by exact_mod_cast (receipts k).1
  have «local» {a b : ℚ} (low : (a:ℝ)≤u) (high : u≤(b:ℝ)) (ok : leaf k a b=true) :
      (rates.get k:ℝ)*θ+(intercepts.get k:ℝ)<rad^(k.val+1):=by
    obtain ⟨num,as⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨al,bh,xpos,xsq,ypos,ysq,order,zpos,zsq,rpos,fee⟩:=of_decide_eq_true num
    have aa : 0≤(a:ℝ) := by exact_mod_cast al
    have bb : (b:ℝ)≤1 := by exact_mod_cast bh
    have yp : 0≤(yhi a:ℝ) := by exact_mod_cast ypos
    have ymax : 1-(a:ℝ)^2≤(yhi a:ℝ)^2 := by exact_mod_cast ysq
    have xmax : (xlo b:ℝ)^2≤(q:ℝ)^2-(b:ℝ)^2 := by exact_mod_cast xsq
    have zb : 0≤(top a b:ℝ) := by exact_mod_cast zpos
    have qz : 1-(base a b:ℝ)^2≤(top a b:ℝ)^2 := by exact_mod_cast zsq
    have cmp : (yhi a:ℝ)≤xlo b := by exact_mod_cast order
    have up:=aa.trans low
    have uu:=pow_le_pow_left₀ up high 2
    have ll:=pow_le_pow_left₀ aa low 2
    have x : (xlo b:ℝ)≤Real.sqrt ((q:ℝ)^2-u^2) := Real.le_sqrt_of_sq_le (by linarith only [xmax,uu])
    have y : Real.sqrt (1-u^2)≤(yhi a:ℝ) := Real.sqrt_le_iff.mpr ⟨yp,by linarith only [ymax,ll]⟩
    have mul:=mul_le_mul (by linarith only [obs,x,y] : (xlo b:ℝ)-yhi a≤s) low aa sp
    have qmul:=div_le_div_of_nonneg_right mul qp.le
    have base0 : 0≤(base a b:ℝ) := by unfold base;push_cast;exact div_nonneg (mul_nonneg (sub_nonneg.mpr cmp) aa) qp.le
    have basehi : (base a b:ℝ)≤s*u/(q:ℝ) := by simpa only [base,Rat.cast_div,Rat.cast_mul,Rat.cast_sub] using qmul
    have sqbase:=pow_le_pow_left₀ base0 basehi 2
    have root := Real.sqrt_le_iff.mpr ⟨zb,(by linarith only [leg,sqbase,qz] : 1-h≤(top a b:ℝ)^2)⟩
    have lower:(radial a b:ℝ)≤rad:=by
      dsimp only [radial];push_cast;linarith only [root,distance]
    have rp:(0:ℝ)≤radial a b:=by exact_mod_cast rpos
    have pow:=pow_le_pow_left₀ rp lower (k.val+1)
    have angle:=Exact.Interval.InverseTrigUpper.asin_sound as (show u/(q:ℝ)≤((b/q:ℚ):ℝ) by rw [Rat.cast_div];exact div_le_div_of_nonneg_right high qp.le)
    have ang:=mul_le_mul_of_nonneg_left angle positive.le
    have cost:2*(rates.get k:ℝ)*(B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.asinProposal (b/q):ℝ)+(intercepts.get k:ℝ)<(radial a b:ℝ)^(k.val+1):=by exact_mod_cast fee
    rw [turn];linarith only [cost,ang,pow]
  induction fuel generalizing a b with
  | zero=>exact «local» low high ok
  | succ depth ih=>
    rcases Bool.or_eq_true_iff.mp ok with win|more
    · exact «local» low high win
    obtain ⟨l,h⟩:=Bool.and_eq_true_iff.mp more
    by_cases side : u≤(((a+b)/2:ℚ):ℝ)
    · exact ih low side l
    · exact ih (le_of_not_ge side) high h

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments
open DiskCovering.N29.Lower.Classification (CappedMinimum Listed PhysicalDiagram Rim cycleNext positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength («prefix»)
open Geometry.Basic (dot dot_le_length_mul length length_nonneg length_sq length_vsub_swap sqNorm vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg sqDist_vsmul)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B17Unit22.SwitchMatrix Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Basic.VectorAngle DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators
noncomputable section
variable {g : Central.Classification.SeventeenCentral.Annular.ShellSlot → Nat} {r : ℝ}
def moment (k : K) (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (i : Slot) :=let x:=U.sites (Central.Classification.SeventeenCentral.Annular.sh (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.support g i))
  if k.val=0 then (q:ℝ)*dot (U.points i.val) x else (q:ℝ)*length x

theorem single (k : K) (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (i : Slot) (whole : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g 10=17) (cap : r≤(Root.cap:ℝ)) :
    (rates.get k:ℝ)*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.angleAt U i+(intercepts.get k:ℝ)<(moment k U i)^(k.val+1):=by
  let s:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.support g i
  let a:=U.sites (Central.Classification.SeventeenCentral.Annular.o i);let b:=U.sites (Central.Classification.SeventeenCentral.Annular.o (i+1));let h:=U.points i.val;let x:=U.sites (Central.Classification.SeventeenCentral.Annular.sh s)
  have actual:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os s i∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces g:=Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,
    Finset.mem_image.mpr ⟨i,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.supports g whole i,rfl⟩⟩)
  obtain ⟨w,_,legs,_⟩:=U.witnesses _ actual
  have unit0:sqNorm h=1:=U.winding.unit_length i
  have hand:length h=1:=by rw [length,unit0,Real.sqrt_one]
  have qp:0<(q:ℝ):=by norm_num [q]
  have qr:(q:ℝ)*r≤1:=by
    have endPt:(q:ℝ)*(Root.cap:ℝ)<1:=by norm_num [q,Root.cap]
    exact (mul_le_mul_of_nonneg_left cap qp.le).trans endPt.le
  let scale:=vsmul (q:ℝ)
  have scaled {v z : Point} (l : length (vsub v z)≤r) : sqDist (scale z) (scale v)≤1:=by
    have l':length (vsub z v)≤r:=by rw [length_vsub_swap];exact l
    have pay:0≤(q:ℝ)*length (vsub z v):=mul_nonneg qp.le (length_nonneg _)
    have upper:=pow_le_pow_left₀ pay ((mul_le_mul_of_nonneg_left l' qp.le).trans qr) 2
    rw [mul_pow,length_sq] at upper
    change sqDist (vsmul (q:ℝ) z) (vsmul (q:ℝ) v)≤1
    rw [sqDist_vsmul]
    simpa only [one_pow,sqDist,sqNorm,vsub] using upper
  have ha:=scaled (U.tips i (Central.Classification.SeventeenCentral.Annular.o i) (Or.inl rfl))
  have hb:=scaled (U.tips i (Central.Classification.SeventeenCentral.Annular.o (i+1)) (Or.inr rfl))
  have wa:=scaled (legs (Central.Classification.SeventeenCentral.Annular.o i) (by simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os]))
  have wb:=scaled (legs (Central.Classification.SeventeenCentral.Annular.o (i+1)) (by simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os]))
  have wx:=scaled (legs (Central.Classification.SeventeenCentral.Annular.sh s) (by simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os]))
  have hs:length (scale h)=(q:ℝ):=by rw [show scale h=vsmul (q:ℝ) h from rfl,length_vsmul_nonneg _ _ qp.le,hand,mul_one]
  let θ:=angle (scale a) (scale b);let u:=(q:ℝ)*Real.sin (θ/2)
  let geom:=Real.sqrt (length (scale a)*length (scale b))
  obtain ⟨low,hi,sp,obs,leg,turn⟩:=B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.polar (by norm_num [q] : 1<(q:ℝ)) hs ha hb
  have bound:=B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.lens (by norm_num : (0:ℝ)≤1)
    (by simpa using ha) (by simpa using hb) (by simpa using wa) (by simpa using wb) (by simpa using wx)
  have d1:=dot_le_length_mul h (vsub (scale h) (scale x));rw [hand,one_mul] at d1
  have id:dot h (vsub (scale h) (scale x))=(q:ℝ)-(q:ℝ)*dot h x:=by
    have u:=congrArg (fun s : ℝ=>(q:ℝ)*s) unit0
    dsimp [scale,dot,vsub,vsmul,sqNorm] at u ⊢;linarith only [u]
  rw [id] at d1
  have d2:=dot_le_length_mul h x;rw [hand,one_mul] at d2
  have rad:(q:ℝ)-1-2*Real.sqrt (1-sqDist (scale a) (scale b)/4)≤moment k U i:=by
    have reduced:(q:ℝ)-1-2*Real.sqrt (1-sqDist (scale a) (scale b)/4)≤(q:ℝ)*dot h x:=by linarith only [bound.2,d1]
    change _ ≤ (if k.val=0 then (q:ℝ)*dot h x else (q:ℝ)*length x)
    split;exact reduced;exact reduced.trans (mul_le_mul_of_nonneg_left d2 qp.le)
  have priced:=scalar k (a:=0) (b:=1) (by simpa using low) (by simpa using hi) sp obs leg rad turn (depths.get k) (receipts k).2.1
  simpa only [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.angleAt,Geometry.Basic.OrthogonalPhase.scale_angle qp,scale,a,b] using priced

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
theorem total (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (z : origins D hb=∅) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r) (loc : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U) (k : K) :
    (floors.get k:ℝ)<∑ j,(moment k U j)^(k.val+1):=by
  let b:=backwards C.cumulative.flip p;let e:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d
  let label:=indexAt C p;let o:=rimOrder label
  obtain ⟨H,_,border⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.actual_diagram D M cap b
  obtain ⟨_,stored,_,sites,_⟩:=loc
  have L:CappedMinimum 29 n r e := by
    cases h : b
    · simpa only [e,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers,h,Bool.false_eq_true,ite_false] using M
    · simpa only [e,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers,h,ite_true] using DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum M
  have ol:Listed (positiveOwners e) H.labels.2 o:=border.symm ▸ stored
  have own (i : Slot) : U.sites (Central.Classification.SeventeenCentral.Annular.o i)=e (o i):=by
    rw [sites,show label (Central.Classification.SeventeenCentral.Annular.o i)=o i by congr 1;exact (by decide : ∀ j : Slot,Central.Classification.SeventeenCentral.Annular.o j=B17Unit22.SwitchMatrix.site j.val) i]
  have step (i : Slot) : cycleNext i=i+1 := by apply Fin.ext; rfl
  have turns:2*Real.pi≤∑ j,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.angleAt U j:=by simpa only [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.angleAt,own,step,e] using DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.circle H L ol
  have one:=fun j=>single k U j (full_turn C.cumulative p z).2 cap
  have all:=Finset.sum_lt_sum (s:=Finset.univ) (fun i _=>(one i).le) ⟨0,Finset.mem_univ _,one 0⟩
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at all
  have pos:0<(rates.get k:ℝ):=by exact_mod_cast (receipts k).1
  have lower:(floors.get k:ℝ)<2*(3141592/1000000:ℝ)*(rates.get k:ℝ)+17*(intercepts.get k:ℝ):=by
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_lt (K:=ℝ)).mpr (receipts k).2.2
  have v:=mul_le_mul_of_nonneg_left turns pos.le
  have pi:=mul_lt_mul_of_pos_right Real.pi_gt_d6 pos
  linarith only [lower,v,pi,all]
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (checked «prefix»)
open Geometry.Basic (dot dot_le_length_mul length length_nonneg length_sq length_vsub_swap sqNorm vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B17Unit22.SwitchMatrix Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Basic.VectorAngle DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators
noncomputable section
variable {g : Central.Classification.SeventeenCentral.Annular.ShellSlot → Nat} {r : ℝ}
def product (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (j : Slot) :=dot (U.points j.val) (U.sites (Central.Classification.SeventeenCentral.Annular.sh (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.support g j)))
def radialNorm (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (j : Slot) :=sqNorm (U.sites (Central.Classification.SeventeenCentral.Annular.sh (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.support g j)))
structure Charges (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) : Prop where
  first : (1789/50:ℝ)/(q:ℝ)<∑ j,product U j
  second : (1886/25:ℝ)/(q:ℝ)^2<∑ j,radialNorm U j
  directional : ∀ j,∀ h : ℝ,0<h→ -product U j+DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.sideSq U j/(4*h*(Root.cap:ℝ))≤ -1+(Root.cap:ℝ)*(1+h+1/h)

theorem directional (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (whole : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g 10=17) (cap : r≤(Root.cap:ℝ)) (j : Slot) {h : ℝ} (hp : 0<h) :
    -product U j+DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.sideSq U j/(4*h*(Root.cap:ℝ))≤ -1+(Root.cap:ℝ)*(1+h+1/h):=by
  let q:=(Root.cap:ℝ);have qp:0<q:=by norm_num [q,Root.cap]
  let s:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.support g j;let X:=U.sites (Central.Classification.SeventeenCentral.Annular.sh s);let S:=U.points j.val
  let A:=U.sites (Central.Classification.SeventeenCentral.Annular.o j);let B:=U.sites (Central.Classification.SeventeenCentral.Annular.o (j+1))
  have actual:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os s j∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces g:=Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,Finset.mem_image.mpr ⟨j,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.supports g whole j,rfl⟩⟩)
  obtain ⟨w,_,legs,_⟩:=U.witnesses _ actual
  have scaled {v z : Point} (t : length (vsub v z)≤r) : sqDist z v≤q^2:=by
    rw [length_vsub_swap] at t
    simpa only [length_sq,sqNorm,vsub,sqDist] using pow_le_pow_left₀ (length_nonneg _) (t.trans cap) 2
  obtain ⟨non,diam⟩:=B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.lens qp.le (scaled (U.tips j (Central.Classification.SeventeenCentral.Annular.o j) (Or.inl rfl)))
    (scaled (U.tips j (Central.Classification.SeventeenCentral.Annular.o (j+1)) (Or.inr rfl))) (scaled (legs (Central.Classification.SeventeenCentral.Annular.o j) (by simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os])))
    (scaled (legs (Central.Classification.SeventeenCentral.Annular.o (j+1)) (by simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os]))) (scaled (legs (Central.Classification.SeventeenCentral.Annular.sh s) (by simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os])))
  let t:=Real.sqrt (q^2-sqDist A B/4)
  have tt:t^2=q^2-sqDist A B/4:=Real.sq_sqrt non
  have one:sqNorm S=1:=U.winding.unit_length j
  have prod:=dot_le_length_mul S (vsub S X)
  rw [show length S=1 by rw [length,one,Real.sqrt_one],one_mul] at prod
  have shift:dot S (vsub S X)=1-product U j:=by dsimp [dot,vsub,sqNorm,product,X,S,s] at one ⊢;linarith only [one]
  rw [shift] at prod
  change length (vsub S X)≤q+2*t at diam
  have bound:=mul_le_mul_of_nonneg_left (prod.trans diam) (mul_nonneg hp.le qp.le)
  change -product U j+sqDist A B/(4*h*q)≤ -1+q*(1+h+1/h)
  have clear :
      4*h*q*(-product U j+sqDist A B/(4*h*q))=-4*h*q*product U j+sqDist A B :=by field_simp [hp.ne',qp.ne']
  have rhs : 4*h*q*(-1+q*(1+h+1/h))= -4*h*q+4*h*q^2+4*(h*q)^2+4*q^2 :=by field_simp [hp.ne'];ring
  apply (mul_le_mul_iff_right₀ (show 0<4*h*q by positivity)).mp
  rw [clear,rhs];nlinarith only [bound,tt,sq_nonneg (h*q-t)]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
theorem charges (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (z : origins D hb=∅) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r) (loc : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U) : Charges U:=by
  have first:=total C p z M cap U loc 0;have second:=total C p z M cap U loc 1
  have a (i : Slot) : (moment 0 U i)^((0:K).val+1)=(q:ℝ)*product U i:=by simp [moment,product]
  have b (i : Slot) : (moment 1 U i)^((1:K).val+1)=(q:ℝ)^2*radialNorm U i:=by
    change ((q:ℝ)*length _)^2=(q:ℝ)^2*sqNorm _
    rw [mul_pow,length_sq]
  simp_rw [a] at first;simp_rw [b] at second
  rw [←Finset.mul_sum] at first second
  have qpos:0<(q:ℝ):=by norm_num [q]
  refine ⟨(div_lt_iff₀ qpos).mpr ?_,(div_lt_iff₀ (sq_pos_of_pos qpos)).mpr ?_,fun j h hp=>directional U (full_turn C.cumulative p z).2 cap j hp⟩
  · rw [mul_comm]
    rw [show floors.get 0=(1789/50:ℚ) from rfl] at first
    simpa only [Rat.cast_div,Rat.cast_ofNat] using first
  · rw [mul_comm]
    rw [show floors.get 1=(1886/25:ℚ) from rfl] at second
    simpa only [Rat.cast_div,Rat.cast_ofNat] using second

structure Measured (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends toResponses : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.Located D Q hb cover where
  original_moments : (origins D hb).card=0 →
    let C:=toCoordinates
    ∃ i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id,∃ p : Central.Classification.SeventeenCentral.Catalog.Pose,∃ s b,
      width C.cumulative p=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i ∧ (∀ j,width C.cumulative C.pose j=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i (perm s b j)) ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.dispatch C i ∧
      (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i≤1→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.fixed i=false) ∧ (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=2→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.ticket C.key i=false) ∧
      ∃ U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.Paid U ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Costs U i ∧ Charges U ∧
        (∀ k : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Port,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked C.key k=true → DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℝ)*r^2)

theorem original_moments (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (stock : Nonempty (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.Located D Q hb cover)) : Nonempty (Measured D Q hb cover):=by
  obtain ⟨R⟩:=stock;refine ⟨⟨R,?_⟩⟩;intro none
  let C:=R.toCoordinates
  obtain ⟨i,p,s,b,e,w,src,prior,common,U,paid,loc,area,ports⟩:=R.original_responses none
  exact ⟨i,p,s,b,e,w,src,prior,common,U,paid,loc,area,charges C p (Finset.card_eq_zero.mp none) M cap U loc,ports⟩
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments
