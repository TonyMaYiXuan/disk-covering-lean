module

public import DiskCovering.N30.Lower.B18.K10.Ears.CircleSupply
public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Mass
public import DiskCovering.N30.Lower.B18.K10.Ears.Books
public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Book
meta import DiskCovering.N30.Lower.B18.K10.Bare.Demand
meta import DiskCovering.N30.Lower.B18.K10.Ears.CircleSupply
meta import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Mass
meta import DiskCovering.N30.Lower.B18.K10.Ears.Books
meta import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Book

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSingleSupply
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17.OneDeep B17.OneDeep.Eleven DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareCircles Circles.B18Actual.TenBareCircleBounds DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareDemand DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSupply
open scoped BigOperators

def intermediateRow : Spec:=(true,1550,1586,57)
set_option maxRecDepth 200000 in
theorem intermediatePaid (i : Fin 250) : (0.057:ℚ)<demand intermediateRow i:=by revert i; native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "ds" => TwoEars.Fan.Zero.sideSq D T.x T.y
include hb in
/-- All five test circles see the very same deep pair and the very same
omitted shell. The shell can be omitted even if it receives a face. -/
theorem intermediate (hm : M.diagram.m=30) (j : Fin 10)
    (separated : (1.55:ℝ)^2≤TwoEars.Fan.Zero.sideSq D T.x T.y)
    (lo : 1.586≤shell M T j) (hi : shell M T j≤5) : (0.057:ℝ)<Ears.B18Actual.TenEarCircleSupply.activeSupply M T j:=by
  obtain ⟨nonneg,nearby,ord,lim⟩:=radii M T hb hm
  obtain ⟨i,low,high⟩:=interval nonneg nearby
  have separation:=Ears.B18Actual.TenEarCircleSupply.distance M T (by norm_num : 0≤(1.55:ℝ)) separated
  have result : (0.057:ℝ)<(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareDemand.demand intermediateRow i:ℝ):=
    (by norm_num : (0.057:ℝ)=((0.057:ℚ):ℝ)).trans_lt (by exact_mod_cast intermediatePaid i)
  apply result.trans_le
  have step (q : Nat) (p : 0<q) (h : q≤1125) :
      (take intermediateRow i q:ℝ)≤∑u∈active (some j),arc (unit q) (shell M T u):=by
    apply le_trans _ (charge M T hb (some j) p h hm)
    apply pay q nonneg ord lim low high (by convert separation using 1; norm_num [intermediateRow,unit])
    exact Or.inr ⟨shell M T j,by decide,rfl,by convert lo using 1; norm_num [intermediateRow,unit],hi⟩
  simp only [DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareDemand.demand,profile,Ears.B18Actual.TenEarCircleSupply.activeSupply,Circles.B18Actual.TenBareCircleData.single,
    show intermediateRow.1=true from rfl,ite_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  push_cast
  linarith only [step 900 (by decide) (by decide),step 950 (by decide) (by decide),
    step 1000 (by decide) (by decide),step 1050 (by decide) (by decide),step 1100 (by decide) (by decide)]

theorem shell_bounds (j : Fin 10) : 1.586≤shell M T j ∧ shell M T j≤5:=by
  have low:=B17.OneDeep.Eleven.shell_lower M T.P (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.shellIdx M T.P T.ten j)
  have raw:=M.diagram.radial_wall (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.site M T.P T.ten j)
  have upper : length (M.diagram.center (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.site M T.P T.ten j))≤1:=by
    apply (sq_le_sq₀ (length_nonneg _) zero_le_one).mp
    rw [length_sq,one_pow];linarith only [raw,sq_nonneg M.diagram.rho]
  constructor
  · apply le_trans _ low
    norm_num [B17.OneDeep.Eleven.A,upperRadius,upperRadiusQ]
  · unfold shell
    rw [scaled_length]
    exact (div_le_iff₀ u_pos).mpr (upper.trans (by norm_num [upperRadius,upperRadiusQ]))

include hb in
theorem original (hm : M.diagram.m=30) (one : ears D=1) (r : Fin 23)
    (single : (Circles.B18Actual.TenBareCircleData.rows r).1=true) (j : Option (Fin 10))
    (receives : ∀i∈active j,0<((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i)
    (separated : (unit (Circles.B18Actual.TenBareCircleData.rows r).2.1:ℝ)^2≤ds)
    (slot : ((Circles.B18Actual.TenBareCircleData.rows r).2.2.1=0 ∧ j=none) ∨ ∃i,(Circles.B18Actual.TenBareCircleData.rows r).2.2.1≠0 ∧ j=some i ∧
        (unit (Circles.B18Actual.TenBareCircleData.rows r).2.2.1:ℝ)≤shell M T i ∧ shell M T i≤5) :
    8.30*(2*Real.pi)-16*1.65146-2.3345+(unit (Circles.B18Actual.TenBareCircleData.rows r).2.2.2:ℝ)-(active j).card/5000<
      Ears.B18Actual.TenEarCenter.inside M 0.45:=by
  have circle:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSupply.actual M T hb r j hm
    (Ears.B18Actual.TenEarCircleSupply.distance M T (by dsimp [unit];positivity) separated) slot
  have val:supplied M T r j=ShellGeometry.B18Actual.TenShellMass.supply M T (active j):=by
    simp only [supplied,ShellGeometry.B18Actual.TenShellMass.supply,profile,single,ite_true]
  rw [val] at circle
  have mass:=ShellGeometry.B18Actual.TenShellMass.original M T hb one Ears.B18Actual.TenEarBooks.plain Ears.B18Actual.TenEarBooks.marked ShellGeometry.B18Actual.TenShellBook.all (active j) receives
  rw [show (9/20 : ℝ) = 0.45 by norm_num] at mass
  linarith only [circle,mass]

include hb in
theorem middle (hm : M.diagram.m=30) (one : ears D=1) (j : Fin 10) (receives : ∀i∈active (some j),0<((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i)
    (separated : (1.55:ℝ)^2≤ds) :
    8.30*(2*Real.pi)-16*1.65146-2.3345+0.057-9/5000<Ears.B18Actual.TenEarCenter.inside M 0.45:=by
  obtain ⟨lo,hi⟩:=shell_bounds M T j
  have circle:=intermediate M T hb hm j separated lo hi
  change (0.057:ℝ)<ShellGeometry.B18Actual.TenShellMass.supply M T (active (some j)) at circle
  have mass:=ShellGeometry.B18Actual.TenShellMass.original M T hb one Ears.B18Actual.TenEarBooks.plain Ears.B18Actual.TenEarBooks.marked ShellGeometry.B18Actual.TenShellBook.all (active (some j)) receives
  rw [show (9/20 : ℝ) = 0.45 by norm_num] at mass
  have card:(active (some j)).card=9:=by simp [active]
  rw [card] at mass
  linarith only [circle,mass]
end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSingleSupply
