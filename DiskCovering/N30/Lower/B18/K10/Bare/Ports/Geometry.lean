module

public import DiskCovering.N30.Lower.B18.K10.Bare.Frames
public import DiskCovering.N30.Lower.B18.K10.Bare.Ports.Catalog

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePorts
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile

def digits (r : Fans.B18Actual.FanChart.Ring) (v : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.View) := List.ofFn (fun i : Fin 10=>
  r.steps.getD (B17.Whole.Nine.NineAnnulus.Prices.shift v.start v.back i).val 0)
def tag (r : Fans.B18Actual.FanChart.Ring) (v : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.View) := r.ear.map fun (j,o)=>
  let t:=Fin.ofNat 10 j
  let k:=if v.back then v.start-t else t-v.start
  (k.val,if v.back then r.steps.getD j 0-2-o else o)
def viewed (r : Fans.B18Actual.FanChart.Ring) (v : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.View) : Fans.B18Actual.FanChart.Ring := ⟨digits r v,tag r v⟩
def own (j : Nat) :=18+j%18

def faceRows (p : Nat) (r : Fans.B18Actual.FanChart.Ring) : List (List Nat) :=
  let w:=r.steps
  let shells:=List.range 10
  let rim:=fun i=>36+i%10
  let out:=shells.flatMap fun i=>(List.range (w.getD i 0)).map fun t=>
    let v:=(w.take i).sum+t
    if r.ear=some (i,t) then [own v,own (v+1),own (v+2)]
    else if t>0 ∧ r.ear=some (i,t-1) then [rim i,own (v-1),own (v+1)]
    else [rim i,own v,own (v+1)]
  out ++ shells.map (fun i=>[rim i,rim (i+1),own ((w.take (i+1)).sum)]) ++
    shells.map (fun i=>[rim i,rim (i+1),if i<p then 46 else 47]) ++ [[36,46,47],[rim p,46,47]]

def mode (r : Fans.B18Actual.FanChart.Ring) : Nat := if r.steps.count 0=1 ∧ r.ear.isNone then 0 else if r.ear.isNone then 1 else 2

def receipt (src : List (List Nat)) (p : Nat) (r : Fans.B18Actual.FanChart.Ring) (v : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.View) :=
  let g:=viewed r v
  let i:=select (mode g) p g.steps (Fans.B18Actual.FanChart.origin g)
  if h : i<book.val.size then
    DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.mounted src (faceRows p g) r.steps v &&
      Planar.Phases.B18Actual.PhaseSites.attaches (faceRows p g) (book.val.get ⟨i,h⟩)
  else false

def detects (s : Fin 10) (p : Nat) (r : Fans.B18Actual.FanChart.Ring) :=
  let src:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.completeRows (Fans.B18Actual.FanChart.word r) (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare s p))
  (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.views p s).any (receipt src p r)

noncomputable section
theorem at_table {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    {src : List (List Nat)} (A : K9.Shell.B18Actual.NineSource.Table V hb src) (p : Nat)
    (r : Fans.B18Actual.FanChart.Ring) (v : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.View) (good : receipt src p r v=true) : False:=by
  let g:=viewed r v
  let i:=select (mode g) p g.steps (Fans.B18Actual.FanChart.origin g)
  dsimp only [receipt] at good
  by_cases bound : i<book.val.size
  · rw [dite_eq_left bound] at good
    obtain ⟨original,path⟩:=Bool.and_eq_true_iff.mp good
    obtain ⟨lift⟩:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.frame A original
    exact Planar.Phases.B18Actual.PhaseSites.excluded (V:=V) lift sampling.val sampling.property grid _
      (book.property ⟨i,bound⟩) path
  · rw [dite_eq_right bound] at good
    exact Bool.false_ne_true good

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram

theorem original (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (alt : (T.a=3 ∧ T.b=5) ∨ (T.a=4 ∧ T.b=4)) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (on : c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b)
    (center : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    detects c.left (T.a+1) (Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag)=false:=by
  let W:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
  let r:=Planar.B18Actual.MeasuredRing.measured W T.tag
  let p:=T.a+1
  have bare:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare_center T.a T.b alt c on
  have catalog:DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare c.left p)=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y:=
    ((congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center bare).symm.trans center)
  obtain ⟨A⟩:=Planar.Mesh.B18Actual.RawMesh.table M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge
  have table:Planar.Mesh.B18Actual.RawMesh.rows (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M T.P T.ten T.whole T.x T.y)=
      DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.completeRows (Fans.B18Actual.FanChart.word r) (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare c.left p)):=by
    change DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.completeRows W (Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)=_
    rw [catalog]
    exact congrArg (fun u => DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.completeRows u _) T.read
  rw [table] at A
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨v,_,paid⟩:=List.any_eq_true.mp hit
  exact at_table A p r v paid

end
end DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePorts
