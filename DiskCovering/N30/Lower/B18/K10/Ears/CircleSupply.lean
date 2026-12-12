module

public import DiskCovering.N30.Lower.B18.K10.Bare.Supply
public import DiskCovering.N30.Lower.B18.K10.Ears.DeepGate
meta import DiskCovering.N30.Lower.B18.K10.Bare.Circles.Bounds
meta import DiskCovering.N30.Lower.B18.K10.Bare.Supply
meta import DiskCovering.N30.Lower.B18.K10.Ears.DeepGate

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCircleSupply
open Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg length_vsub_triangle vsub)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17.OneDeep B17.OneDeep.Eleven Bare.B18Actual.TenBareCircles Bare.Circles.B18Actual.TenBareCircleBounds Bare.B18Actual.TenBareDemand Bare.B18Actual.TenBareSupply
open scoped BigOperators

def row : Spec:=(true,1240,1586,0)
def target : ℚ:=43/2000
set_option maxRecDepth 200000 in
theorem paid : ∀i : Fin 250,target<demand row i:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram

theorem distance {v : ℝ} (nonnegative : 0≤v) (sep : v^2≤TwoEars.Fan.Zero.sideSq D T.x T.y) :
    v≤near M T+far M T:=by
  have radius : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have chord : v≤length (vsub (M.diagram.center T.x) (M.diagram.center T.y))/upperRadius:=
    (sq_le_sq₀ nonnegative (div_nonneg (length_nonneg _) radius.le)).mp sep
  have both:=length_vsub_triangle (M.diagram.center T.x) (0,0) (M.diagram.center T.y)
  rw [length_vsub_zero,length_zero_vsub] at both
  have total : Bare.B18Actual.TenBareSupply.near M T+far M T=x M T+y M T:=by
    unfold Bare.B18Actual.TenBareSupply.near far
    rcases le_total (x M T) (y M T) with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,add_comm]
  rw [total,x,y,scaled_length,scaled_length,←add_div]
  exact chord.trans (div_le_div_of_nonneg_right both radius.le)

def activeSupply (j : Fin 10) :=
  (Bare.Circles.B18Actual.TenBareCircleData.single.map fun (q,w)=>(w:ℝ)/1000000*∑i∈active (some j),arc (unit q) (shell M T i)).sum

include hb in
/-- All five test circles see the very same deep pair and the very same
omitted shell. The shell can be omitted even if it receives a face. -/
theorem original (hm : M.diagram.m=30) (j : Fin 10)
    (separated : (1.24:ℝ)^2≤TwoEars.Fan.Zero.sideSq D T.x T.y)
    (lo : 1.586≤shell M T j) (hi : shell M T j≤5) : (target:ℝ)<activeSupply M T j:=by
  obtain ⟨nonneg,nearby,ord,lim⟩:=radii M T hb hm
  obtain ⟨i,low,high⟩:=interval nonneg nearby
  have separation:=distance M T (by norm_num : 0≤(1.24:ℝ)) separated
  have result : (target:ℝ)<(demand row i:ℝ):=by exact_mod_cast paid i
  apply result.trans_le
  have step (q : Nat) (p : 0<q) (h : q≤1125) :
      (take row i q:ℝ)≤∑u∈active (some j),arc (unit q) (shell M T u):=by
    apply le_trans _ (charge M T hb (some j) p h hm)
    apply pay q nonneg ord lim low high (by convert separation using 1; norm_num [row,unit])
    exact Or.inr ⟨shell M T j,by decide,rfl,by convert lo using 1; norm_num [row,unit],hi⟩
  simp only [Bare.B18Actual.TenBareDemand.demand,profile,activeSupply,Bare.Circles.B18Actual.TenBareCircleData.single,
    show row.1=true from rfl,ite_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  push_cast
  linarith only [step 900 (by decide) (by decide),step 950 (by decide) (by decide),
    step 1000 (by decide) (by decide),step 1050 (by decide) (by decide),step 1100 (by decide) (by decide)]

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCircleSupply
