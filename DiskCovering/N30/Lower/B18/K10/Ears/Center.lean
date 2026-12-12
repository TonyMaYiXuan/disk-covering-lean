module

public import DiskCovering.N30.Lower.B18.K10.Empty.Pay

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter
open Root (upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Stars.B18Actual.TenStarGeometry Stars.B18Actual.TenStarBudget DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter B16.StarFaceGeometry
open scoped BigOperators

/-- The retained ten SSO and twelve central faces use the same original
exterior angle tariff as the directed ordinary and cut owner edges. -/
def price (w : Int) : B17.FullStars.FullStarRates.Rate:=⟨w,0,0,0,[],[],[],[],0,0,0,0⟩

structure Tariff where
  owner : Int
  x : Int
  y : Int
  z : Int
  markedLinks : Bool
  entries : Grades.B18Actual.TenGradeExit.Bank

/-- Lexicographic owner, unmarked shell, first deep, second deep, marked shell. -/
def label (zs : Finset (Fin 10)) : Site→Nat
  | .inl _=>0
  | .inr (.inl i)=>if i∈zs then 4 else 1
  | .inr (.inr false)=>2
  | .inr (.inr true)=>3

def fee (t : Tariff) (zs : Finset (Fin 10)) : Interior→Price
  | .inl i=>⟨if i∈zs then t.z else 0,0,0⟩
  | .inr false=>⟨t.x,0,0⟩
  | .inr true=>⟨t.y,0,0⟩

def index (i j a b : Nat) := ((i*5+j)*5+a)*5+b
def field (s : Tariff) (zs : Finset (Fin 10)) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.Field:=
  let g:=label zs
  ⟨g,fun e a b=>
    let k:=Grades.B18Actual.TenGradeExit.endpoint e g
    let i:=k.getD 0 0
    let j:=k.getD 1 0
    if i=0 ∧ (s.markedLinks=false ∨ j≠4) then 0 else
      s.entries.getD (index i j a b) 0⟩

def credit (q : Interior→Price) := ∑i,Stars.B18Actual.TenStarZero.floor (q i).angle
def charge (C : Finset Tile) (W : Word) (r : Tariff) (zs : Finset (Fin 10)) : Option ℚ:=
  let S:=region C W
  let F:=retained S
  let q:=fee r zs
  if valid S q && S.checkAll (Empty.B18Actual.TenEmptyPay.absent q) && F.checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped then
    some (DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.cap (price r.owner) q (field r zs) F-credit q)
  else none

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole

def inside (p : ℝ) := (∑f∈layer D (Q D) 3,area f upperRadius)+
  ∑f∈layer D (Q D) 2,(area f upperRadius-p*sector D (Finset.univ\Q D) f)

include hb in
theorem upper_of_sum (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (r : Tariff) (zs : Finset (Fin 10)) (B : ℚ)
    (hs : valid (region C W) (fee r zs)=true)
    (ha : (region C W).checkAll (Empty.B18Actual.TenEmptyPay.absent (fee r zs))=true)
    (account : (∑f∈layer D (Q D) 3,faceCost M T hb (fee r zs) ((price r.owner).flux/100000) f)+
      (∑f∈layer D (Q D) 2,faceCost M T hb (fee r zs) ((price r.owner).flux/100000) f)≤(B:ℝ)) :
    inside M (r.owner/100000:ℝ)≤((B-credit (fee r zs):ℚ):ℝ):=by
  let q:=fee r zs
  change (∑f∈layer D (Q D) 3,faceCost M T hb q ((price r.owner).flux/100000) f)+
      (∑f∈layer D (Q D) 2,faceCost M T hb q ((price r.owner).flux/100000) f)≤_ at account
  have star:=Empty.B18Actual.TenEmptyPay.supports M T hb hm C src q hs ha
  have floor : (credit q:ℝ)≤(∑i : Interior,((q i).angle:ℝ)/100000)*(2*Real.pi):=by
    simp only [credit,Rat.cast_sum,Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _=>Stars.B18Actual.TenStarZero.lower_price _)
  let p:ℝ:=r.owner/100000
  let L:=lineCost M T hb q
  have central (f:M.diagram.Face) (h:f∈layer D (Q D) 3) :
      faceCost M T hb q ((price r.owner).flux/100000) f=area f upperRadius+L f:=by
    have k:=(Finset.mem_filter.mp h).2
    have x:f∉layer D (Q D) 1:=fun w=>by have eq:=(Finset.mem_filter.mp w).2;omega
    have y:f∉layer D (Q D) 2:=fun w=>by have eq:=(Finset.mem_filter.mp w).2;omega
    simp only [faceCost,B17.FullStars.FullStarAccount.turn,ite_eq_right x,ite_eq_right y,sub_zero,add_zero,L,lineCost]
  have collar (f:M.diagram.Face) (h:f∈layer D (Q D) 2) :
      faceCost M T hb q ((price r.owner).flux/100000) f=area f upperRadius-p*sector D (Finset.univ\Q D) f+L f:=by
    have k:=(Finset.mem_filter.mp h).2
    have x:f∉layer D (Q D) 1:=fun w=>by have eq:=(Finset.mem_filter.mp w).2;omega
    simp only [faceCost,B17.FullStars.FullStarAccount.turn,ite_eq_right x,ite_eq_left h,zero_sub,←sub_eq_add_neg,L,lineCost,price,p]
  rw [Finset.sum_congr rfl central,Finset.sum_congr rfl collar,Finset.sum_add_distrib,Finset.sum_add_distrib] at account
  dsimp only [L] at account
  unfold inside
  change _+∑f∈layer D (Q D) 2,(area f upperRadius-p*sector D (Finset.univ\Q D) f)≤((B-credit q:ℚ):ℝ)
  push_cast
  linarith only [star,account,floor]

include hb in
theorem upper (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (r : Tariff) (zs : Finset (Fin 10)) (v : ℚ) (paid : charge C W r zs=some v) :
    inside M (r.owner/100000:ℝ)≤(v:ℝ):=by
  dsimp only [charge] at paid
  split at paid
  next h=>
    obtain ⟨h,hf⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨hs,ha⟩:=Bool.and_eq_true_iff.mp h
    rw [←Option.some.inj paid]
    exact upper_of_sum M T hb hm C src r zs _ hs ha (DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.inside M T hb hm C src (price r.owner) (fee r zs) (field r zs) hf)
  next=>contradiction

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter
