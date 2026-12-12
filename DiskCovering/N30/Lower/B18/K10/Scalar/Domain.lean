module

public import DiskCovering.N30.Lower.B18.K10.Stars.Common
public import DiskCovering.N30.Lower.B18.K10.Stars.One
public import DiskCovering.N30.Lower.B18.K10.Degrees.Local
public import DiskCovering.N30.Lower.B18.K10.Open

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Scalar.B18Actual.TenScalarDomain
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Stars.B18Actual.TenStarBudget B17.FullStars.FullStarRates
open scoped BigOperators

def widths : Nat→Nat→List (List Nat)
  | 0,k=>if k=0 then [[]] else []
  | n+1,k=>(List.range (min k 4+1)).flatMap fun d=>(widths n (k-d)).map (d::·)

theorem widths_complete (w : List Nat) (small : ∀d∈w,d≤4) : w∈widths w.length w.sum:=by
  induction w with
  | nil=>simp [widths]
  | cons d ds ih=>
    have d4:=small d (by simp)
    have rest:=ih (fun v hv=>small v (List.mem_cons_of_mem _ hv))
    simp only [List.length_cons,List.sum_cons,widths,List.mem_flatMap]
    refine ⟨d,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨ds,?_,rfl⟩⟩
    simpa only [Nat.add_sub_cancel_left] using rest

def tags (w : List Nat) : List (Option (Nat×Nat)) :=
  none::(List.range 10).flatMap fun i=>(List.range (w.getD i 0-1)).map fun j=>some (i,j)

def measuredRows (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) :=
  Planar.Mesh.B18Actual.RawMesh.rows (region (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r))

def commonBlocked (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) := match r.ear with
  | none=>Stars.B18Actual.TenStarZero.fails (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r) bare none (B17.FullStars.FullStarSwitch.cost false)
  | some _=>Stars.B18Actual.TenStarOne.fails (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r) (Fin.ofNat 18 (Fans.B18Actual.FanChart.origin r))
    oneEar none (B17.FullStars.FullStarSwitch.cost true) B17.FullStars.FullStarNeighbor.cost B17.FullStars.FullStarCut.cost

def permitted (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) :=
  decide ((Degrees.B18Actual.TenDegreeScore.score (Fans.B18Actual.FanChart.word r):Int)<Degrees.B18Actual.TenDegreeData.limit a b) &&
    Degrees.B18Actual.TenLocalDegrees.possible (region (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r)) && !commonBlocked c r && DiskCovering.N30.Lower.B18.K10.B18Actual.TenAngular.permitted (measuredRows c r) r

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

theorem original_tag : T.tag∈tags ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps):=by
  cases eq:T.tag with
  | none=>simp [tags]
  | some v=>
    obtain ⟨i,j⟩:=v
    obtain ⟨t,k,old,off,marked⟩:=T.port i j eq
    have size : ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps.getD) i 0=((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) t+1:=by
      change (List.ofFn (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.steps W)).getD i 0=_
      rw [old,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn,Caps.B18Actual.CapRead.true_steps W t k marked t]
      simp
    change some (i,j)∈none::_
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by simpa only [old] using t.isLt),List.mem_map.mpr
      ⟨j,List.mem_range.mpr (by rw [←eq,size,off];omega),rfl⟩⟩

theorem source (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (id : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    measuredRows c R=Planar.Mesh.B18Actual.RawMesh.rows (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M T.P T.ten T.whole T.x T.y):=by
  unfold measuredRows
  rw [←T.read,id]
  apply congrArg Planar.Mesh.B18Actual.RawMesh.rows
  unfold region Caps.B18Actual.CapAnnulus.annulus DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.raw
  simp only [Caps.B18Actual.CapBalanced.originalCenter,Finset.union_assoc]

include hb in
theorem original (hm : M.diagram.m=30) :
    ∃c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b,DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y ∧
      ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps)∈widths 10 18 ∧ T.tag∈tags ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps) ∧ permitted T.a T.b c R=true:=by
  obtain ⟨c,on,id⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  obtain ⟨len,sum,small⟩:=Planar.B18Actual.MeasuredRing.budget M T.P T.ten T.whole hb hm T.ears_max T.tag
  have domain:=widths_complete ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps) small
  rw [len,sum] at domain
  have raw:commonBlocked c R=false:=by
    cases eq:T.tag with
    | none=>
      have ear:ears D=0:=T.tag_ear.mp eq
      have h:=Stars.B18Actual.TenStarZero.physical M T hb hm ear _ id bare Option.none (B17.FullStars.FullStarSwitch.cost false) (B17.FullStars.FullStarSwitch.checked false)
      have hh:=congrArg (fun w=>Stars.B18Actual.TenStarZero.fails (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) w bare none (B17.FullStars.FullStarSwitch.cost false)) T.read
      simpa only [commonBlocked,Planar.B18Actual.MeasuredRing.measured,eq] using hh.symm.trans h
    | some p=>
      have ear:ears D=1:=by
        have pos:ears D≠0:=fun h=>by have bad:=(T.tag_ear.mpr h);rw [eq] at bad;contradiction
        have lim:=T.ears_max
        omega
      have h:=Stars.B18Actual.TenStarOne.physical M T hb hm ear (Fin.ofNat 18 (Fans.B18Actual.FanChart.origin R)) _ id oneEar Option.none _ _ _
        (B17.FullStars.FullStarSwitch.checked true) B17.FullStars.FullStarNeighbor.checked B17.FullStars.FullStarCut.checked
      have hh:=congrArg (fun w=>Stars.B18Actual.TenStarOne.fails (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) w (Fin.ofNat 18 (Fans.B18Actual.FanChart.origin R))
        oneEar none (B17.FullStars.FullStarSwitch.cost true) B17.FullStars.FullStarNeighbor.cost B17.FullStars.FullStarCut.cost) T.read
      simpa only [commonBlocked,Planar.B18Actual.MeasuredRing.measured,eq] using hh.symm.trans h
  have degrees:=Degrees.B18Actual.TenLocalDegrees.physical M T hb hm _ id
  rw [T.read] at degrees
  have allowed:=T.angle_ok
  rw [←source M T c id] at allowed
  have score:(Degrees.B18Actual.TenDegreeScore.score (Fans.B18Actual.FanChart.word R):Int)<Degrees.B18Actual.TenDegreeData.limit T.a T.b:=by rw [←T.read];exact T.score_ok
  exact ⟨c,on,id,domain,original_tag M T,by simp [permitted,degrees,raw,allowed,score]⟩
end
end DiskCovering.N30.Lower.B18.K10.Scalar.B18Actual.TenScalarDomain
