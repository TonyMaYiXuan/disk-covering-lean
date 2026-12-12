module

public import DiskCovering.N30.Lower.B18.K10.Hex.Exit
public import DiskCovering.N30.Lower.B18.K10.Scalar.Domain
meta import DiskCovering.N30.Lower.B18.K10.Hex.Exit
meta import DiskCovering.N30.Lower.B18.K10.Scalar.Domain

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.FiveEight.B18Actual.TenFives
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open scoped BigOperators

def shortWords : Nat→Nat→List (List Nat)
  | 0,k=>if k=0 then [[]] else []
  | n+1,k=>(List.range (min k 2+1)).flatMap fun d=>(shortWords n (k-d)).map (d::·)

theorem short_mem (w : List Nat) (small : ∀d∈w,d≤2) : w∈shortWords w.length w.sum:=by
  induction w with
  | nil=>simp [shortWords]
  | cons d ds ih=>
    have two:=small d (by simp)
    have tail:=ih (fun v hv=>small v (List.mem_cons_of_mem _ hv))
    simp only [List.length_cons,List.sum_cons,shortWords,List.mem_flatMap]
    refine ⟨d,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨ds,?_,rfl⟩⟩
    simpa only [Nat.add_sub_cancel_left] using tail

def killed (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (w : List Nat) :=
  let r : Fans.B18Actual.FanChart.Ring:=⟨w,none⟩
  !(Degrees.B18Actual.TenLocalDegrees.possible (Stars.B18Actual.TenStarBudget.region (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r))) ||
    Scalar.B18Actual.TenScalarDomain.commonBlocked c r

set_option maxRecDepth 400000 in
theorem short_paid : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 2 2).checkAll (fun c=>
    decide (Hex.B18Actual.TenHexPlan.need (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)=0) || (shortWords 10 18).all (killed c))=true:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem excluded (hm : M.diagram.m=30) (a:T.a=2) (b:T.b=2) : False:=by
  by_cases zero:ears D=0
  · obtain ⟨c,on,src,_,_,ok⟩:=Scalar.B18Actual.TenScalarDomain.original M T hb hm
    let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
    have score:=Hex.B18Actual.TenHexExit.necessary M T hb hm c src a b on
    change Degrees.B18Actual.TenDegreeScore.score W < Hex.B18Actual.TenHexPlan.need C at score
    rw [a,b] at on
    have checks:decide (Hex.B18Actual.TenHexPlan.need C=0) || (shortWords 10 18).all (killed c)=true:=
      (Finset.checkAll_eq_true _ _).mp short_paid c on
    have positive:Hex.B18Actual.TenHexPlan.need C≠0:=by omega
    have rows:(shortWords 10 18).all (killed c)=true:=by simpa [positive] using checks
    have maximum:Hex.B18Actual.TenHexPlan.need C≤2374:=by unfold Hex.B18Actual.TenHexPlan.need;split <;> decide
    obtain ⟨len,sum,small⟩:=Planar.B18Actual.MeasuredRing.budget M T.P T.ten T.whole hb hm T.ears_max T.tag
    have short (d:Nat) (mem:d∈((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps)):d≤2:=by
      have max4:=small d mem
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem
      have cost:Degrees.B18Actual.TenDegreeScore.earned W i≤Degrees.B18Actual.TenDegreeScore.score W:=
        Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
      by_contra! h
      have cases:steps W i=3 ∨ steps W i=4:=by omega
      rcases cases with triple|four
      · by_cases skip:(Degrees.B18Actual.TenDegreeScore.skipped W i).card=0
        · simp only [Degrees.B18Actual.TenDegreeScore.earned,triple,skip] at cost
          norm_num at cost
          omega
        · simp [Degrees.B18Actual.TenDegreeScore.earned,triple,skip] at cost
          omega
      · simp [Degrees.B18Actual.TenDegreeScore.earned,four] at cost
        omega
    have eligible:=short_mem ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps) short
    rw [len,sum] at eligible
    have billed:=List.all_eq_true.mp rows ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps) eligible
    obtain ⟨front,_⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨degree,unpaid⟩:=Bool.and_eq_true_iff.mp front
    have good:Degrees.B18Actual.TenLocalDegrees.possible (Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word R))=true:=(Bool.and_eq_true_iff.mp degree).2
    have tag:=T.tag_ear.mpr zero
    have named:(⟨((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps),none⟩:Fans.B18Actual.FanChart.Ring)=R:=by
      change (⟨List.ofFn (steps W),none⟩:Fans.B18Actual.FanChart.Ring)=⟨List.ofFn (steps W),T.tag⟩
      rw [tag]
    unfold killed at billed
    dsimp only at billed
    dsimp only [C] at good
    rw [named,good] at billed
    simp only [Bool.not_true,Bool.false_or] at billed
    rw [billed] at unpaid
    exact Bool.noConfusion unpaid
  · have one:ears D=1:=by have h:=T.ears_max;omega
    exact Pairs.B18Actual.TenPairExit.five_five_one M T hb hm one a b

end
end DiskCovering.N30.Lower.B18.K10.FiveEight.B18Actual.TenFives
