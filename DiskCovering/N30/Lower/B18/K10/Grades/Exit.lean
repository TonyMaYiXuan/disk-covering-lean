module

public import DiskCovering.N30.Lower.B18.K10.FaceLists
public import DiskCovering.N30.Lower.B18.K10.Grade
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Grades.B18Actual.TenGradeExit
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open Stars.B18Actual.TenStarBudget Stars.B18Actual.TenStarGeometry B17.FullStars.FullStarRates
open scoped BigOperators Classical

abbrev Bank:=Std.HashMap Nat Int
def readEntry : StateT Exact.Certificate.CompactStream.Cursor Option (Nat×Int):=do
  return (←Exact.Certificate.CompactStream.readNat,←Exact.Certificate.CompactStream.readInt)
def prices (blob : Exact.Certificate.CompactStream.Payload) : Bank:=
  ((Exact.Certificate.CompactStream.parse blob (Exact.Certificate.CompactStream.readList readEntry)).getD []).foldl (fun h (k,v)=>h.insert k v) {}
def rawRole (S : Finset Tile) : Site→Nat
  | .inl _=>0
  | .inr (.inr false)=>10
  | .inr (.inr true)=>11
  | .inr (.inl s)=>let d:=degree S (.inl s);if 4≤d ∧ d≤12 then d-3 else 20+d
def rough (r : Nat) := if r=0 then 0 else if 10≤r then (if r=10 then 4 else 5)
  else if r≤2 then 1 else if r=3 then 2 else 3
def kind : Site→Nat | .inl _=>0 | .inr (.inl _)=>1 | .inr (.inr _)=>2
def endpoint (e : Tile) (k : Site→Nat) := ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.vertices e).map k).mergeSort (·≤·)
def field (S : Finset Tile) (book : Bank) (fine : Bool) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.Field:=
  let grade:=fun x=>if fine then rawRole S x else rough (rawRole S x)
  let key:=fun (e:Tile) (a b:Nat)=>
    let vs:=endpoint e (if fine then grade else kind)
    let l:=vs.getD 0 0;let h:=vs.getD 1 0
    if fine then 1+((l*64+h)*64+a)*64+b else 1+((l*3+h)*6+a)*6+b
  ⟨grade,fun e a b=>book.getD (key e a b) 0⟩

def zero (C : Finset Tile) (W : Word) (r : Rate) (ds : Option (Stars.B18Actual.TenStarBudget.Price×Stars.B18Actual.TenStarBudget.Price))
    (payment : B17.FullStars.FullStarPolygon.Key→ℚ) (book : Bank) (fine : Bool) :=
  let S:=region C W
  let F:=retained S
  let q:=Stars.B18Actual.TenStarZero.fees r S ds
  valid S q && F.checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped &&
    decide (DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.cap r q (field S book fine) F+∑i : Fin 10,(W.width i:ℚ)*payment (Stars.B18Actual.TenStarZero.key S (.inl i))<Stars.B18Actual.TenStarZero.required r q)
def one (C : Finset Tile) (W : Word) (e : Fin 18) (r : Rate) (ds : Option (Stars.B18Actual.TenStarBudget.Price×Stars.B18Actual.TenStarBudget.Price))
    (o n c : B17.FullStars.FullStarPolygon.Key→ℚ) (book : Bank) (fine : Bool) :=
  let S:=region C W
  let F:=retained S
  let q:=Stars.B18Actual.TenStarZero.fees r S ds
  Stars.B18Actual.TenStarPorts.regular W e && valid S q && F.checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped &&
    decide (DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.cap r q (field S book fine) F+Stars.B18Actual.TenStarOne.expense S W e o n c<Stars.B18Actual.TenStarZero.required r q)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => originalWord M T.P T.ten T.whole

include hb in
theorem free (hm : M.diagram.m=30) (ea : ears D=0) (C : Finset Tile) (id : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (r : Rate) (ds : Option (Stars.B18Actual.TenStarBudget.Price×Stars.B18Actual.TenStarBudget.Price)) (o : B17.FullStars.FullStarPolygon.Key→ℚ)
    (book : Bank) (fine : Bool) (paid : ∀k,B17.FullStars.FullStarSwitch.checkAll r k (o k)=true) :
    zero C W r ds o book fine=false:=by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨first,price⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨vs,faces⟩:=Bool.and_eq_true_iff.mp first
  let S:=region C W
  let q:=Stars.B18Actual.TenStarZero.fees r S ds
  let cost:=fun f : M.diagram.Face=>faceCost M T hb q (r.flux/100000) f
  have lowers:=Stars.B18Actual.TenStarBudget.budget M T hb hm C id q vs (r.flux/100000) (r.turn/100000)
  have enough:=Stars.B18Actual.TenStarZero.lower_total r q
  have whole:=Classification.B17Profile.Outer.SeventeenProfile.layers D cost
  have interior:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.inside M T hb hm C id r q (field S book fine) faces
  have exterior:=Stars.B18Actual.TenStarBoundary.zero M T hb ea r q (fun s=>Stars.B18Actual.TenStarZero.key S (.inl s)) (fun s=>o (Stars.B18Actual.TenStarZero.key S (.inl s))) (fun _=>rfl) (fun _=>paid _)
  have strict : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.cap r q (field S book fine) (retained S):ℝ)+
      (∑i : Fin 10,(((originalWord M T.P T.ten T.whole).width) i:ℝ)*(o (Stars.B18Actual.TenStarZero.key S (.inl i)):ℝ))<(Stars.B18Actual.TenStarZero.required r q:ℝ):=by
    exact_mod_cast of_decide_eq_true price
  change (∑f∈layer D (Q D) 3,cost f)+(∑f∈layer D (Q D) 2,cost f)≤_ at interior
  change _≤(∑f:M.diagram.Face,cost f)+_ at lowers
  have empty : layer D (Q D) 0=∅:=Finset.card_eq_zero.mp ea
  rw [empty,Finset.sum_empty,zero_add] at whole
  change (∑f∈layer D (Q D) 1,cost f)+_≤_ at exterior
  linarith only [whole,interior,exterior,lowers,enough,strict]

include hb in
theorem marked (hm : M.diagram.m=30) (ea : ears D=1) (e : Fin 18) (C : Finset Tile) (id : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (r : Rate) (ds : Option (Stars.B18Actual.TenStarBudget.Price×Stars.B18Actual.TenStarBudget.Price)) (o n c : B17.FullStars.FullStarPolygon.Key→ℚ)
    (book : Bank) (fine : Bool) (a : ∀k,B17.FullStars.FullStarSwitch.checkAll r k (o k)=true)
    (b : ∀k,B17.FullStars.FullStarNeighbor.checkAll r k (n k)=true) (k : ∀j,B17.FullStars.FullStarCut.checkAll r j (c j)=true) :
    one C W e r ds o n c book fine=false:=by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨first,price⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨second,faces⟩:=Bool.and_eq_true_iff.mp first
  obtain ⟨reg,vs⟩:=Bool.and_eq_true_iff.mp second
  let S:=region C W
  let q:=Stars.B18Actual.TenStarZero.fees r S ds
  let kr:=fun s : Fin 10=>Stars.B18Actual.TenStarZero.key S (.inl s)
  let cost:=fun f : M.diagram.Face=>faceCost M T hb q (r.flux/100000) f
  have charge:=Stars.B18Actual.TenStarCutBoundary.boundary M T hb r q kr (fun _=>rfl) e ea reg (o ∘ kr) (n ∘ kr) (c ∘ kr)
    (fun _=>a _) (fun _=>b _) (fun _=>k _)
  have actual:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.inside M T hb hm C id r q (field S book fine) faces
  have lower:=Stars.B18Actual.TenStarBudget.budget M T hb hm C id q vs (r.flux/100000) (r.turn/100000)
  have base:=Stars.B18Actual.TenStarZero.lower_total r q
  have total:=Classification.B17Profile.Outer.SeventeenProfile.layers D cost
  have strict : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.cap r q (field S book fine) (retained S):ℝ)+
      (∑p:Stars.B18Actual.TenStarPorts.Slot W,(Stars.B18Actual.TenStarCutBoundary.quote W e (o ∘ kr) (n ∘ kr) (c ∘ kr) p:ℝ))<(Stars.B18Actual.TenStarZero.required r q:ℝ):=by
    exact_mod_cast of_decide_eq_true price
  change (∑f∈layer D (Q D) 0,cost f)+(∑f∈layer D (Q D) 1,cost f)+_≤_ at charge
  change (∑f∈layer D (Q D) 3,cost f)+(∑f∈layer D (Q D) 2,cost f)≤_ at actual
  change _≤(∑f:M.diagram.Face,cost f)+_ at lower
  linarith only [total,actual,charge,lower,base,strict]
end
end DiskCovering.N30.Lower.B18.K10.Grades.B18Actual.TenGradeExit
