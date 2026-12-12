module

public import DiskCovering.N30.Lower.B18.K10.Caps.Chain.Exit
meta import DiskCovering.N30.Lower.B18.K10.Caps.Chain.Exit

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapFourSteps
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Chain.B18Actual.TenCapChainRates DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain
open scoped BigOperators

def budget : ℚ:=Stars.B18Actual.TenStarZero.floor 809000-18*1.5968+1.2462
def size (i : Fin 2) : Nat:=if i=0 then 4 else 3
set_option maxRecDepth 300000 in
theorem complete (i : Fin 2) : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 2 (size i)).checkAll (fun c=>
    (ceiling (four i) (Pairs.B18Actual.TenPairPlan.whole (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c))).any (fun v=>decide (v<budget)))=true:=by
  revert i; native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
include hb in
theorem original (hm : M.diagram.m=30) (a : T.a=2) (b : T.b=3 ∨ T.b=4) (s : Fin 10) : steps W s≠4:=by
  intro hit
  obtain ⟨i,sz⟩ : ∃i : Fin 2,T.b=size i:=b.elim (fun h=>⟨1,h⟩) (fun h=>⟨0,h⟩)
  obtain ⟨c,on,src⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  rw [a,sz] at on
  have ok:=(Finset.checkAll_eq_true _ _).mp (complete i) c on
  cases bill:ceiling (four i) (Pairs.B18Actual.TenPairPlan.whole (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)) with
  | none=>simp [bill] at ok
  | some q=>
    have high:(four i).high=2000:=by fin_cases i <;> rfl
    have dist:=Chain.B18Actual.TenCapChainExit.range M T hb hm
    have price:=Chain.B18Actual.TenCapChainPhysical.original M T hb hm _ src (four i) (by rw [high];convert dist using 1; norm_num) q bill
    have p:(four i).p=50000:=by fin_cases i <;> rfl
    rw [p] at price
    have cap:q<budget:=of_decide_eq_true (by simpa [bill] using ok)
    have cap':(q:ℝ)<(budget:ℝ):=by exact_mod_cast cap
    have atS:Degrees.B18Actual.TenDegreeScore.earned W s=12462:=by simp only [Degrees.B18Actual.TenDegreeScore.earned,ite_eq_left hit]
    have term:=Finset.single_le_sum (f:=Degrees.B18Actual.TenDegreeScore.earned W) (fun i _=>Nat.zero_le _) (Finset.mem_univ s)
    change Degrees.B18Actual.TenDegreeScore.earned W s≤Degrees.B18Actual.TenDegreeScore.score W at term
    rw [atS] at term
    have lower : (12462:ℝ)≤Degrees.B18Actual.TenDegreeScore.score W:=by exact_mod_cast term
    have acc:=Ears.B18Actual.TenEarCenterGate.double_lower M T hb
    unfold Ears.B18Actual.TenEarCenterGate.doubleBound at acc
    unfold budget at cap'
    push_cast at acc cap'
    norm_num at price
    linarith only [price,cap',acc,lower]

end
end DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapFourSteps
