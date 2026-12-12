module

public import DiskCovering.N30.Lower.B18.K10.Bare.Area.Bank
public import DiskCovering.N30.Lower.B18.K10.Bare.Ports.Geometry
public import DiskCovering.N30.Lower.B18.K10.Single.Witness

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Area.B18Actual.TenBareArea
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
def identityFrame : Single.B18Actual.TenSingleWitness.Frame:=⟨0,false,false⟩

def table : Std.HashMap Nat Nat:=Id.run do
  let mut t:Std.HashMap Nat Nat:={}
  for j in [:codes.size] do
    t:=t.insert (codes.getD j 0) j
  return t

def candidates (w : List Nat) :=
  (((List.range w.length).map fun i=>(w.take (i+1)).foldl (fun k d=>5*k+d) 1).filterMap table.get?)

def valid (fs : List (List Nat)) (i : Nat) :=
  decide (i<bank.val.size) && Single.B18Actual.TenSingleWitness.fast (bank.val.getD i default) identityFrame fs

def receipt (src : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) (v : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.View) :=
  let target:=Ports.B18Actual.TenBarePorts.viewed r v
  let fs:=Ports.B18Actual.TenBarePorts.faceRows 5 target
  (candidates target.steps).any (valid fs) && DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.mounted src fs r.steps v

def detects (s : Fin 10) (r : Fans.B18Actual.FanChart.Ring) :=
  let src:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.completeRows (Fans.B18Actual.FanChart.word r) (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare s 5))
  r.ear.isNone && (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.views 5 s).any (receipt src r)

noncomputable section
theorem at_table {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    {src : List (List Nat)} (A : K9.Shell.B18Actual.NineSource.Table V hb src) {r : Fans.B18Actual.FanChart.Ring} {v : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.View}
    (ok : receipt src r v=true) : False:=by
  let fs:=Ports.B18Actual.TenBarePorts.faceRows 5 (Ports.B18Actual.TenBarePorts.viewed r v)
  obtain ⟨anyPrice,mount⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨i,_,accepted⟩:=List.any_eq_true.mp anyPrice
  obtain ⟨bounded,rods⟩:=Bool.and_eq_true_iff.mp accepted
  have small:i<bank.val.size:=of_decide_eq_true bounded
  obtain ⟨F⟩:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.frame A mount
  exact Single.B18Actual.TenSingleWitness.paid F.measure V.radius_nonneg (V.rho_lt.trans radius_lt_upperRadius).le
    bank.val[i] identityFrame (bank.property ⟨i,small⟩)
    (by rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem small,Option.getD_some] at rods; exact rods)

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram

theorem original (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (a : T.a=4) (b : T.b=4) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (on : c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b)
    (center : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    detects c.left (Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag)=false:=by
  let W:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
  let r:=Planar.B18Actual.MeasuredRing.measured W T.tag
  have bare:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare_center T.a T.b (Or.inr ⟨a,b⟩) c on
  rw [a] at bare
  have subst:DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare c.left 5)=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y:=
    (congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center bare).symm.trans center
  obtain ⟨A⟩:=Planar.Mesh.B18Actual.RawMesh.table M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge
  have rows:Planar.Mesh.B18Actual.RawMesh.rows (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M T.P T.ten T.whole T.x T.y)=
      DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.completeRows (Fans.B18Actual.FanChart.word r) (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare c.left 5)):=by
    change DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.completeRows W (Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)=_
    exact congrArg₂ DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.completeRows T.read subst.symm
  rw [rows] at A
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨_,found⟩:=Bool.and_eq_true_iff.mp hit
  obtain ⟨v,_,actual⟩:=List.any_eq_true.mp found
  exact at_table A actual

end
end DiskCovering.N30.Lower.B18.K10.Bare.Area.B18Actual.TenBareArea
