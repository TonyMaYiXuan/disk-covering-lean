module

public import DiskCovering.N30.Lower.B18.K10.Caps.Double.Data
public import DiskCovering.N30.Lower.B18.K10.Bare.Frames
public import DiskCovering.N30.Lower.B18.K10.Scalar.Domain

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Caps.Double.B18Actual.TenCapDouble
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry

def shelf (start : Fin 10) (back : Bool) (v : Fin 10) : Fin 10:=if back then start-v else start+v
def width (r : Fans.B18Actual.FanChart.Ring) (v : Bare.B18Actual.TenBare.View) :=
  List.ofFn (fun i : Fin 10=>r.steps.getD (shelf v.start v.back i).val 0)
def cutOffset (r : Fans.B18Actual.FanChart.Ring) (v : Bare.B18Actual.TenBare.View) :=
  let origin:=(Bare.B18Actual.TenBare.owner0 r.steps v).val
  let cut:=Fans.B18Actual.FanChart.origin r
  if v.back then (18+origin-(cut+2)%18)%18 else (cut+18-origin)%18
def model (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (v : Bare.B18Actual.TenBare.View) :=
  let names:=(List.range 12).map (fun i=>Bare.B18Actual.TenBare.vertex r.steps v (36+i))
  ((Planar.Mesh.B18Actual.RawMesh.rows C).map (fun t=>(t.map (fun x=>36+names.idxOf x)).mergeSort (·≤·))).mergeSort (·≤·)
def table (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (v : Bare.B18Actual.TenBare.View) :=
  let w:=width r v
  let cut:=cutOffset r v
  let endAt:=fun k=>(w.take (k+1)).sum
  let hub:=fun j=>((List.range 10).find? (fun k=>decide (j<endAt k))).getD 10
  let outer:=(List.range 18).map fun j=>
    if j=cut then [18+j,18+(j+1)%18,18+(j+2)%18]
    else if j=cut+1 then [36+hub j,18+cut,18+(j+1)%18]
    else [36+hub j,18+j,18+(j+1)%18]
  let inner:=(List.range 10).map (fun k=>[36+k,36+(k+1)%10,18+(endAt k)%18])
  outer++inner++model C r v
def views := (List.finRange 10).flatMap (fun s=>[false,true].map (fun b=>(⟨s,b,false⟩:Bare.B18Actual.TenBare.View)))
def used (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (src : List (List Nat)) (v : Bare.B18Actual.TenBare.View) :=
  let tgt:=table C r v
  let ids:=chosen (width r v) (cutOffset r v)
  ids.any (fun j=>Planar.Phases.B18Actual.PhasePaths.attaches tgt (books j)) && Bare.B18Actual.TenBare.mounted src tgt r.steps v
def blocked (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) :=
  r.ear.isSome && decide ((r.steps.count 0)=2) &&
    views.any (used C r (Bare.B18Actual.TenBare.completeRows (Fans.B18Actual.FanChart.word r) C))

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem physical (hm : M.diagram.m=30) (C : Finset Tile) (src : C=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    blocked C R=false:=by
  obtain ⟨A⟩:=Planar.Mesh.B18Actual.RawMesh.table M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge
  have same : Planar.Mesh.B18Actual.RawMesh.rows (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M T.P T.ten T.whole T.x T.y)=Bare.B18Actual.TenBare.completeRows (Fans.B18Actual.FanChart.word R) C:=by
    change Bare.B18Actual.TenBare.completeRows W (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)=_
    exact congrArg₂ Bare.B18Actual.TenBare.completeRows T.read src.symm
  rw [same] at A
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨v,_,found⟩:=List.any_eq_true.mp (Bool.and_eq_true_iff.mp yes).2
  obtain ⟨on,mount⟩:=Bool.and_eq_true_iff.mp found
  obtain ⟨j,_,pay⟩:=List.any_eq_true.mp on
  obtain ⟨F⟩:=Bare.B18Actual.TenBare.frame A mount
  exact Planar.Phases.B18Actual.PhasePaths.excluded (V:=D) F atlas.val known (books j) (paid j) pay

end
end DiskCovering.N30.Lower.B18.K10.Caps.Double.B18Actual.TenCapDouble
