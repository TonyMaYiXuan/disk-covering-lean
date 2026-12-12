module

public import DiskCovering.N30.Lower.B18.K10.Grades.Exit

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Empty.B18Actual.TenEmptyPay
open Root (upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open Stars.B18Actual.TenStarBudget Stars.B18Actual.TenStarGeometry B17.FullStars.FullStarRates
open scoped BigOperators

def rate : Rate:=⟨50000,759000,0,0,[],[],[],[],0,0,0,0⟩
def absent (q : Interior→Stars.B18Actual.TenStarBudget.Price) (t : Tile) :=
  decide (2≤rank t) || (Finset.univ : Finset Interior).checkAll (fun i=>
    decide (Sum.inr i∉t ∨ ((q i).angle=0 ∧ (q i).polygon=0 ∧ (q i).square=0)))
def bound (W : Word) (q : Interior→Stars.B18Actual.TenStarBudget.Price) : ℚ:=
  Stars.B18Actual.TenStarZero.required rate q-18*1.5968+(Degrees.B18Actual.TenDegreeScore.score W:ℚ)/10000
def blocked (C : Finset Tile) (W : Word) (q : Interior→Stars.B18Actual.TenStarBudget.Price) (p : DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.Field) :=
  let S:=region C W;let F:=retained S
  valid S q && S.checkAll (absent q) && F.checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped && decide (DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.cap rate q p F<bound W q)

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => originalWord M T.P T.ten T.whole
local notation "I" => interpret M T.P T.ten hb T.x T.y

theorem supports (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (q : Interior→Stars.B18Actual.TenStarBudget.Price) (vs : valid (region C W) q=true)
    (cut : (region C W).checkAll (absent q)=true) :
    (∑i : Interior,((q i).angle:ℝ)/100000)*(2*Real.pi)≤
      (∑f∈layer D (Q D) 3,lineCost M T hb q f)+(∑f∈layer D (Q D) 2,lineCost M T hb q f):=by
  let S:=region C W
  obtain ⟨A⟩:=Stars.B18Actual.TenStarGeometry.original M T hb hm C src
  have h:=Stars.B18Actual.TenStarBudget.star_floor M T hb hm C src q vs
  have small (k : Nat) (lk : k<2) : (∑f∈layer D (Q D) k,lineCost M T hb q f)=0:=by
    apply Finset.sum_eq_zero
    intro f hf
    obtain ⟨t,rfl⟩:=A.face.surjective f
    have correspond:=actual_rank M T hb A t
    have layerEq:=(Finset.mem_filter.mp hf).2
    have low:¬2≤rank t.val:=by omega
    have data:=(Finset.checkAll_eq_true _ _).mp cut _ t.property
    simp only [absent,low,decide_false,Bool.false_or] at data
    unfold lineCost
    apply Finset.sum_eq_zero
    intro i _
    have sub:=of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp data i (Finset.mem_univ _))
    rcases sub with no|⟨a,b,c⟩
    · simp [B17.FullStars.FullStarLedger.line,((Stars.B18Actual.TenStarGeometry.membership M T hb A t _).not.mpr no)]
    · simp [B17.FullStars.FullStarLedger.line,a,b,c]
  have split:=Classification.B17Profile.Outer.SeventeenProfile.layers D (lineCost M T hb q)
  rw [small 0 (by decide),small 1 (by decide)] at split
  linarith only [h,split]

include hb in
theorem original (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (q : Interior→Stars.B18Actual.TenStarBudget.Price) (p : DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.Field) : blocked C W q p=false:=by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨v,price⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨v,shaped⟩:=Bool.and_eq_true_iff.mp v
  obtain ⟨stars,absent⟩:=Bool.and_eq_true_iff.mp v
  have comps:=supports M T hb hm C src q stars absent
  have charge:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.inside M T hb hm C src rate q p shaped
  have gains:=Fans.Four.B18Actual.FourFanGain.inner M T.P T.whole hb T.ears_max
  have score:=Degrees.B18Actual.TenDegreeScore.lower M T.P T.ten T.whole hb T.ears_max
  have floor:=Stars.B18Actual.TenStarZero.lower_total rate q
  let L:=lineCost M T hb q
  have inn (f : M.diagram.Face) (cf : f∈layer D (Q D) 3) : faceCost M T hb q (rate.flux/100000) f=area f upperRadius+L f:=by
    have k:=(Finset.mem_filter.mp cf).2
    have no1:f∉layer D (Q D) 1:=fun w=>by have n:=(Finset.mem_filter.mp w).2;omega
    have no2:f∉layer D (Q D) 2:=fun w=>by have n:=(Finset.mem_filter.mp w).2;omega
    simp only [faceCost,B17.FullStars.FullStarAccount.turn,ite_eq_right no1,ite_eq_right no2,sub_zero,add_zero,L,lineCost]
  have rim (f : M.diagram.Face) (cf : f∈layer D (Q D) 2) : faceCost M T hb q (rate.flux/100000) f=
      area f upperRadius-(1/2)*sector D (Finset.univ\Q D) f+L f:=by
    have k:=(Finset.mem_filter.mp cf).2
    have no1:f∉layer D (Q D) 1:=fun w=>by have n:=(Finset.mem_filter.mp w).2;omega
    simp only [faceCost,B17.FullStars.FullStarAccount.turn,ite_eq_right no1,ite_eq_left cf,zero_sub,←sub_eq_add_neg,L,lineCost]
    norm_num [rate]
  rw [Finset.sum_congr rfl inn,Finset.sum_congr rfl rim,Finset.sum_add_distrib,Finset.sum_add_distrib] at charge
  have strict : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.cap rate q p (retained (region C W)):ℝ)<(bound W q:ℝ):=by exact_mod_cast of_decide_eq_true price
  dsimp [bound] at strict
  push_cast at strict
  have hrt : (rate.flux / 100000 : ℝ) + (rate.turn / 100000 : ℝ) = 7.59 + 1 / 2 := by
    norm_num [rate]
  rw [hrt] at floor
  dsimp only [L] at charge
  linarith only [comps,charge,gains,score,floor,strict]
end
end DiskCovering.N30.Lower.B18.K10.Empty.B18Actual.TenEmptyPay
