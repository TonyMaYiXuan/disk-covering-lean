module

public import DiskCovering.N30.Lower.B18.K10.Marked.ZeroSlots
public import DiskCovering.N30.Lower.B18.K10.Bare.Exit
public import DiskCovering.N30.Lower.B18.K10.Bare.Ports.Two
public import DiskCovering.N30.Lower.B18.K10.Bare.Equal.Single

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareMarkedExit
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open Fixed.B18Actual.TenBareFixedPlan DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSupply
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18) (hm : M.diagram.m=30)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole

include hb hm in
theorem minimum_score (alt : (T.a=3 ∧ T.b=5) ∨ (T.a=4 ∧ T.b=4)) : 2374≤Degrees.B18Actual.TenDegreeScore.score W:=by
  by_cases zero:ears D=0
  · by_contra! cheap
    apply DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.excluded M hm hb T alt zero
    intro i
    have laws:=Planar.B18Actual.MeasuredRing.budget M T.P T.ten T.whole hb hm T.ears_max T.tag
    have capped:=laws.2.2 (steps W i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have part:=Finset.single_le_sum (f:=Degrees.B18Actual.TenDegreeScore.earned W) (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
    change Degrees.B18Actual.TenDegreeScore.earned W i≤Degrees.B18Actual.TenDegreeScore.score W at part
    by_contra! wide
    have high:2374≤Degrees.B18Actual.TenDegreeScore.earned W i:=by
      unfold Degrees.B18Actual.TenDegreeScore.earned
      dsimp only
      split_ifs <;> omega
    omega
  · have few:=T.ears_max
    have h:=Marked.B18Actual.TenMarkedZero.ear_gain M T (by omega : ears D=1)
    omega

include hb hm in
theorem unequal_nonport (a : T.a=3) (b : T.b=5)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (on : c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (s : Fin 10) (empty : ((originalWord M T.P T.ten T.whole).width) s=0) : s=c.left ∨ s=c.right:=
  Marked.B18Actual.TenMarkedZeroSlots.short_long M T hb hm a b c on src s empty (minimum_score M T hb hm (Or.inl ⟨a,b⟩))

include hb hm in
theorem equal_marked (a : T.a=4) (b : T.b=4) (one : ears D=1) : False:=by
  obtain ⟨c,on,src⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  have tag: (T.a=3 ∧ T.b=5) ∨ (T.a=4 ∧ T.b=4):=Or.inr ⟨a,b⟩
  have layout:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare_center T.a T.b tag c on
  have place:base 5 c.left=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y:=by
    simpa [base,a] using ((congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center layout).symm.trans src)
  have port:c.right=frame c.left 5 true:=by
    simpa [frame,DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare,a] using congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code.right layout
  have sides (i : Fin 10) (l : i≠c.left) (r : i≠c.right) : 0<((originalWord M T.P T.ten T.whole).width) i:=by
    by_contra! empty
    exact (Marked.B18Actual.TenMarkedZeroSlots.bare M T hb hm one a b c on src i (by omega)).elim l r
  by_cases z0:((originalWord M T.P T.ten T.whole).width) c.left=0
  · by_cases z1:((originalWord M T.P T.ten T.whole).width) c.right=0
    · exact Ports.B18Actual.TenBareTwoPorts.original M T hb hm tag c on src z0 z1 sides
    · apply Equal.B18Actual.TenBareEqualSingle.single M T hb hm one c.left false place (by simpa [frame] using z0)
      intro i hi
      have l:i≠c.left:=by simpa [active,frame] using hi
      by_cases r:i=c.right
      · subst i;omega
      · exact sides i l r
  · by_cases z1:((originalWord M T.P T.ten T.whole).width) c.right=0
    · apply Equal.B18Actual.TenBareEqualSingle.single M T hb hm one c.left true place (by simpa only [←port] using z1)
      intro i hi
      have r:i≠c.right:=by simpa [active,←port] using hi
      by_cases l:i=c.left
      · subst i;omega
      · exact sides i l r
    · apply Equal.B18Actual.TenBareEqualSingle.positive M T hb hm a b one
      intro i
      by_cases l:i=c.left
      · subst i;omega
      by_cases r:i=c.right
      · subst i;omega
      exact sides i l r

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareMarkedExit
