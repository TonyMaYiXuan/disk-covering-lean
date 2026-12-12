module

public import DiskCovering.N30.Lower.B18.K10.Bare.Deep.Data
public import DiskCovering.N30.Lower.B18.K10.Bare.Bill

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Deep.B18Actual.TenBareDeepPrice
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open K9.Shell.Ears.TwoEars.Fan TwoEars.Fan DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade DiskCovering.N30.Lower.B18.K10.Bare.Deep.B18Actual.TenBareDeepData
open scoped Classical BigOperators

def grade (s : Fin 10) (reverse : Bool) : Site→Nat
  | .inl _=>12
  | .inr (.inl j)=>if reverse then (s-j).val else (j-s).val
  | .inr (.inr false)=>10
  | .inr (.inr true)=>11

def field (r : Row) (s : Fin 10) (reverse : Bool) : Field:=
  let g:=grade s reverse
  ⟨g,fun e a b=>
    let ends:=Grades.B18Actual.TenGradeExit.endpoint e g
    let k:=((ends.getD 0 0*13+ends.getD 1 0)*169+13*a+b)
    (r.transfers.lookup k).getD 0⟩

def tariff (r : Row) : Ears.B18Actual.TenEarCenter.Tariff:=⟨45000,r.first,r.second,r.port,false,{}⟩
def ports (r : Row) (s : Fin 10) : Finset (Fin 10):=if r.port=0 then ∅ else {s}
def quote (r : Row) (s : Fin 10) (rev : Bool) (C : Finset Tile) (W : Word) (square : ℚ) :=
  Ears.B18Actual.TenEarDeep.quoteWith C W (tariff r) (ports r s) (field r s rev) r.diagonal square

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole

theorem inside (hb : M.diagram.B=18) (hm : M.diagram.m=30) (C : Finset Tile)
    (physical : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) (j : Fin 8)
    (s : Fin 10) (rev : Bool) (square v : ℚ)
    (distance : TwoEars.Fan.Zero.sideSq D T.x T.y≤(square:ℝ)) (paid : quote (rows j) s rev C W square=some v) :
    Ears.B18Actual.TenEarCenter.inside M 0.45≤(v:ℝ):=by
  have cost:=Ears.B18Actual.TenEarDeep.boundWith M T hb hm C physical (tariff (rows j)) (ports (rows j) s)
    (field (rows j) s rev) (rows j).diagonal square v distance paid
  norm_num only [tariff] at cost
  rw [show (0.45:ℝ)=9/20 by norm_num]
  exact cost

end
end DiskCovering.N30.Lower.B18.K10.Bare.Deep.B18Actual.TenBareDeepPrice
