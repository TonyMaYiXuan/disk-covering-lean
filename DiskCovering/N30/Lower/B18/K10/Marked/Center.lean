module

public import DiskCovering.N30.Lower.B18.K10.Ears.WordGain
public import DiskCovering.N30.Lower.B18.K10.Ears.DeepGate
public import DiskCovering.N30.Lower.B18.K10.Ears.CircleSupply

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedCenter
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Ears.B18Actual.TenEarCenterGate
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole

include hb in
theorem original (hm : M.diagram.m=30) (C : Finset Tile)
    (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) (one : ears D=1)
    (plain : Ears.B18Actual.TenEarOriginal.Book false) (cut : Ears.B18Actual.TenEarOriginal.Book true) :
    blocked C W T.b (Ears.B18Actual.TenEarWordGain.lower W)=false:=
  physical M T hb hm C src _ (Ears.B18Actual.TenEarWordGain.physical M T.P T.ten T.whole hb one plain cut)

include hb in
theorem distance (hm : M.diagram.m=30) (C : Finset Tile)
    (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) (one : ears D=1)
    (plain : Ears.B18Actual.TenEarOriginal.Book false) (cut : Ears.B18Actual.TenEarOriginal.Book true)
    (hit : Ears.B18Actual.TenEarDeepGate.separated C W T.b (Ears.B18Actual.TenEarWordGain.lower W)=true) :
    (Ears.B18Actual.TenEarDeepGate.maxSq T.b:ℝ)<TwoEars.Fan.Zero.sideSq D T.x T.y:=
  Ears.B18Actual.TenEarDeepGate.physical M T hb hm C src _ (Ears.B18Actual.TenEarWordGain.physical M T.P T.ten T.whole hb one plain cut) hit

include hb in
theorem five_circles (hm : M.diagram.m=30) (C : Finset Tile)
    (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) (one : ears D=1)
    (plain : Ears.B18Actual.TenEarOriginal.Book false) (cut : Ears.B18Actual.TenEarOriginal.Book true)
    (hit : Ears.B18Actual.TenEarDeepGate.separated C W T.b (Ears.B18Actual.TenEarWordGain.lower W)=true)
    (j : Fin 10) : (Ears.B18Actual.TenEarCircleSupply.target:ℝ)<Ears.B18Actual.TenEarCircleSupply.activeSupply M T j:=by
  have far:=distance M T hb hm C src one plain cut hit
  have sep : (1.24:ℝ)^2≤TwoEars.Fan.Zero.sideSq D T.x T.y:=by
    by_cases b:T.b=3
    · simpa [Ears.B18Actual.TenEarDeepGate.maxSq,b] using far.le
    · apply le_trans (by norm_num : (1.24:ℝ)^2≤(1.30:ℝ)^2)
      simpa [Ears.B18Actual.TenEarDeepGate.maxSq,b] using far.le
  have low:=B17.OneDeep.Eleven.shell_lower M T.P (shellIdx M T.P T.ten j)
  have scale:=B17.OneDeep.Eleven.u_pos
  have raw:=M.diagram.radial_wall (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.site M T.P T.ten j)
  have upper : length (M.diagram.center (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.site M T.P T.ten j))≤1:=by
    apply (sq_le_sq₀ (length_nonneg _) zero_le_one).mp
    rw [length_sq,one_pow]
    linarith only [raw,sq_nonneg M.diagram.rho]
  apply Ears.B18Actual.TenEarCircleSupply.original M T hb hm j sep
  · apply le_trans _ low
    norm_num [B17.OneDeep.Eleven.A,upperRadius,upperRadiusQ]
  · unfold Bare.B18Actual.TenBareSupply.shell
    rw [B17.OneDeep.Eleven.scaled_length]
    apply (div_le_iff₀ scale).mpr
    apply upper.trans
    norm_num [upperRadius,upperRadiusQ]

end
end DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedCenter
