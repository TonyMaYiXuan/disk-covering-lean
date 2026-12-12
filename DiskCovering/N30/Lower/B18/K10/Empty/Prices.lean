module

public import DiskCovering.N30.Lower.B18.K10.Empty.Pay
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Empty.B18Actual.TenEmptyPrices
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarBudget Stars.B18Actual.TenStarGeometry

structure Profile where
  site : Std.HashMap Nat (Int×Nat)
  edge : Std.HashMap Nat Int
  deriving Inhabited

def siteEntry : StateT Exact.Certificate.CompactStream.Cursor Option (Nat×(Int×Nat)):=do
  return (←Exact.Certificate.CompactStream.readNat,←Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readNat)
def read : StateT Exact.Certificate.CompactStream.Cursor Option Profile:=do
  let v←Exact.Certificate.CompactStream.readList siteEntry
  let w←Exact.Certificate.CompactStream.readList Grades.B18Actual.TenGradeExit.readEntry
  return ⟨v.foldl (fun h (i,n)=>h.insert i n) {},w.foldl (fun h (i,n)=>h.insert i n) {}⟩
def stage (W : Word) (C : Finset Tile) : Site→Nat
  | .inl _=>3
  | .inr (.inr false)=>1
  | .inr (.inr true)=>2
  | .inr (.inl s)=>if W.width s=0 then 4+(C.filter (fun t=>shell s∈t)).card else 0
def fee (W : Word) (C : Finset Tile) (s : Profile) (i : Interior) : Stars.B18Actual.TenStarBudget.Price:=
  let val:=s.site.getD (stage W C (.inr i)) (0,0)
  let k:=Stars.B18Actual.TenStarZero.key (region C W) i
  ⟨val.1,val.2,(val.2*B17.FullStars.FullStarPolygon.coefficient k+99999)/100000⟩
def field (W : Word) (C : Finset Tile) (s : Profile) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.Field:=
  let d:=stage W C
  ⟨d,fun e a b=>
    let ends:=Grades.B18Actual.TenGradeExit.endpoint e d
    let key:=((ends.getD 0 0*16+ends.getD 1 0)*16+a)*16+b
    s.edge.getD key 0⟩
def check (C : Finset Tile) (W : Word) (s : Profile) :=
  DiskCovering.N30.Lower.B18.K10.Empty.B18Actual.TenEmptyPay.blocked C W (fee W C s) (field W C s)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => originalWord M T.P T.ten T.whole
include hb in
theorem original (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (s : Profile) : check C W s=false:=DiskCovering.N30.Lower.B18.K10.Empty.B18Actual.TenEmptyPay.original M T hb hm C src (fee W C s) (field W C s)
end
end DiskCovering.N30.Lower.B18.K10.Empty.B18Actual.TenEmptyPrices
