module

public import DiskCovering.N30.Lower.B18.K10.Bare.Ports.Geometry
public import DiskCovering.N30.Lower.B18.K10.Bare.Eight.Catalog
public import DiskCovering.N30.Lower.B18.K10.Bare.ZeroWords
meta import DiskCovering.N30.Lower.B18.K10.Bare.ZeroWords
meta import DiskCovering.N30.Lower.B18.K10.Bare.Eight.Catalog

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Eight.B18Actual.TenBareEight
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open scoped BigOperators

def receipt (src : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) (v : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.View) :=
  let g:=Ports.B18Actual.TenBarePorts.viewed r v
  let i:=select (g.steps.idxOf 3)
  decide (g.steps.getD 1 0=0 ∧ g.steps.getD 5 0=1 ∧ i<book.val.size) &&
    DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.mounted src (Ports.B18Actual.TenBarePorts.faceRows 5 g) r.steps v &&
    if h:i<book.val.size then Planar.Phases.B18Actual.PhaseSites.attaches (Ports.B18Actual.TenBarePorts.faceRows 5 g) (book.val.get ⟨i,h⟩) else false

def detects (s : Fin 10) (r : Fans.B18Actual.FanChart.Ring) :=
  let src:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.completeRows (Fans.B18Actual.FanChart.word r) (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare s 5))
  (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.views 5 s).any (receipt src r)

def form (s : Fin 10) (w : List Nat) := decide (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareZeroWords.nThree w=1 ∧
  ∃z : Fin 10,w.getD z.val 0=0 ∧ z≠s ∧ z≠s+5 ∧
    ∀p : Fin 10,p=s ∨ p=s+5 → p≠z+1 → p≠z-1 → w.getD p.val 0≤1)

def cleared (s : Fin 10) (w : List Nat) := !form s w || detects s ⟨w,none⟩

set_option maxRecDepth 300000 in
private theorem roots (s : Fin 10) : Equal.B18Actual.TenBareEqualWords.explore (cleared s) 10 18 []=true:=by
  revert s; native_decide

noncomputable section

theorem at_table {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    {src : List (List Nat)} (A : K9.Shell.B18Actual.NineSource.Table V hb src)
    (r : Fans.B18Actual.FanChart.Ring) (v : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.View) (good : receipt src r v=true) : False:=by
  obtain ⟨h,attached⟩:=Bool.and_eq_true_iff.mp good
  obtain ⟨index,mount⟩:=Bool.and_eq_true_iff.mp h
  let g:=Ports.B18Actual.TenBarePorts.viewed r v
  let i:=select (g.steps.idxOf 3)
  have bound:i<book.val.size:=(of_decide_eq_true index).2.2
  obtain ⟨frame⟩:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.frame A mount
  exact Planar.Phases.B18Actual.PhaseSites.excluded (V:=V) frame sampling.val sampling.property grid _
    (book.property ⟨i,bound⟩) (by rw [dite_eq_left bound] at attached;exact attached)

variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem original (hm : M.diagram.m=30) (a : T.a=4) (b : T.b=4) (zero : ears D=0)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (on : c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (triple : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply.tripleCount W=1) (z : Fin 10) (empty : ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) z=0)
    (left : z≠c.left) (right : z≠c.right)
    (opposite : ∀p : Fin 10,p=c.left ∨ p=c.right → p≠z+1 → p≠z-1 → ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) p≤1) : False:=by
  let alt : (T.a=3 ∧ T.b=5) ∨ (T.a=4 ∧ T.b=4):=Or.inr ⟨a,b⟩
  have bare:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare_center T.a T.b alt c on
  have port:c.right=c.left+5:=by simpa [DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare,a] using congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code.right bare
  have source : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare c.left 5)=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y:=by
    simpa [a] using (congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center bare).symm.trans src
  have shape:form c.left ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps)=true:=by
    apply decide_eq_true
    rw [←port]
    exact ⟨(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareZeroWords.count M T zero).trans triple,z,(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareZeroWords.width M T zero z).symm.trans empty,
      left,right,fun p which l r=> (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareZeroWords.width M T zero p) ▸ opposite p which l r⟩
  have small:=(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareZeroWords.facts M T hb hm alt zero).1
  obtain ⟨len,total,_⟩:=Planar.B18Actual.MeasuredRing.budget M T.P T.ten T.whole hb hm T.ears_max T.tag
  have tested:=Equal.B18Actual.TenBareEqualWords.covers (cleared c.left) [] ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps) small (by rw [len,total]; exact roots c.left)
  have hit:detects c.left R=true:=by
    have h:detects c.left ⟨((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps),none⟩=true:=by simpa [cleared,shape] using tested
    simpa only [Planar.B18Actual.MeasuredRing.measured,T.tag_ear.mpr zero] using h
  obtain ⟨v,_,proof⟩:=List.any_eq_true.mp hit
  obtain ⟨table⟩:=Planar.Mesh.B18Actual.RawMesh.table M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge
  have eq:Planar.Mesh.B18Actual.RawMesh.rows (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M T.P T.ten T.whole T.x T.y)=
    DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.completeRows (Fans.B18Actual.FanChart.word R) (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare c.left 5)):=by
    change DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.completeRows W (Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)=_
    rw [source]
    conv_lhs => rw [T.read]
  rw [eq] at table
  exact at_table table R v proof

end
end DiskCovering.N30.Lower.B18.K10.Bare.Eight.B18Actual.TenBareEight
