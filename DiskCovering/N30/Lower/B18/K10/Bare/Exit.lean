module

public import DiskCovering.N30.Lower.B18.K10.Bare.Frames
public import DiskCovering.N30.Lower.B18.K10.Bare.Book
meta import DiskCovering.N30.Lower.B18.K10.Bare.Frames
meta import DiskCovering.N30.Lower.B18.K10.Bare.Book

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile

def pattern (k : Nat) :=
  let t:=labels.getD k (0,0,0)
  rows t.1 0 (Fin.ofNat 10 t.2.1) (Fin.ofNat 10 t.2.2)
def localIndex (v : View) (i : Fin 10) := if v.back then v.start-i else i-v.start
def position (p : Nat) (v : View) (i j : Fin 10) : Nat :=
  let a:=(localIndex v i).val
  let b:=(localIndex v j).val
  labels.toList.idxOf (p,min a b,max a b)
def agrees (s i j : Fin 10) (p : Nat) (v : View) :=
  let k:=position p v i j
  decide (k<49) && mounted (rows p s i j) (pattern k) (deficit i j) v
def install (p : Nat) (s i j : Fin 10) := (views p s).any (agrees s i j p)

private theorem small (s : Fin 10) : ∀i j : Fin 10,install 4 s i j=true:=by
  revert s; native_decide
private theorem equal (s : Fin 10) : ∀i j : Fin 10,install 5 s i j=true:=by
  revert s; native_decide
private theorem attaches : ∀k : Fin book.val.size,Planar.Phases.B18Actual.PhaseSites.attaches (pattern k.val) (book.val.get k)=true:=by native_decide

noncomputable section
theorem at_table {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    (p : Nat) (s i j : Fin 10) (room : p=4 ∨ p=5) (A : K9.Shell.B18Actual.NineSource.Table V hb (rows p s i j)) : False:=by
  have hit : install p s i j=true:=by rcases room with rfl|rfl;exact small s i j;exact equal s i j
  obtain ⟨v,_,ok⟩:=List.any_eq_true.mp hit
  obtain ⟨bound,safe⟩:=Bool.and_eq_true_iff.mp ok
  let k:=position p v i j
  have valid : k<49:=of_decide_eq_true bound
  have inBook : k<book.val.size:=by rw [count.2];exact valid
  obtain ⟨F⟩:=frame A safe
  have attached:=attaches ⟨k,inBook⟩
  exact Planar.Phases.B18Actual.PhaseSites.excluded (V:=V) F sampling.val sampling.property grid _ (book.property ⟨k,inBook⟩) attached

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
theorem excluded (hm : M.diagram.m=30) (hb : M.diagram.B=18) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M)
    (tag : (T.a=3 ∧ T.b=5) ∨ (T.a=4 ∧ T.b=4)) (noEar : ears D=0)
    (short : ∀i,DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.steps (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) i≤2) : False:=by
  let W:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
  let w:=(Planar.B18Actual.MeasuredRing.measured W none).steps
  have tag0:=T.tag_ear.mpr noEar
  have same:=T.read
  rw [tag0] at same
  have read : W=Fans.B18Actual.FanChart.word ⟨w,none⟩:=same
  obtain ⟨n,t,_⟩:=Planar.B18Actual.MeasuredRing.budget M T.P T.ten T.whole hb hm T.ears_max none
  have cap : ∀k∈w,k≤2:=by
    intro k mem
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem
    exact short i
  obtain ⟨i,j,loss⟩:=two_losses w n t cap
  have eqW : W=Fans.B18Actual.FanChart.word ⟨deficit i j,none⟩:=by rw [read,←loss]
  obtain ⟨c,belongs,original⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  let s:=c.left
  have built : c=bare s (T.a+1):=bare_center T.a T.b tag c belongs
  have centerEq:=((congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center built).symm.trans original)
  have identifier : Planar.Mesh.B18Actual.RawMesh.rows (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M T.P T.ten T.whole T.x T.y)=rows (T.a+1) s i j:=by
    change completeRows W (Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)=_
    rw [eqW,←centerEq]
    rfl
  obtain ⟨A⟩:=Planar.Mesh.B18Actual.RawMesh.table M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge
  rw [identifier] at A
  exact at_table (V:=D) (T.a+1) s i j (by rcases tag with h|h <;> omega) A

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare
