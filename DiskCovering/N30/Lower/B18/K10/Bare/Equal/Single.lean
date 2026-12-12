module

public import DiskCovering.N30.Lower.B18.K10.Bare.Fixed
public import DiskCovering.N30.Lower.B18.K10.Bare.SingleSupply

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Equal.B18Actual.TenBareEqualSingle
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Fixed.B18Actual.TenBareFixedPlan DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSingleSupply Circles.B18Actual.TenBareCircleBounds DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSupply
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18) (hm : M.diagram.m=30)
local notation "D" => M.diagram
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "d" => TwoEars.Fan.Zero.sideSq D T.x T.y
local notation "A" => Ears.B18Actual.TenEarCenter.inside M (0.45)
local notation "C" => Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y
local notation "B0" => (8.30*(2*Real.pi)-16*1.65146-2.3345)

include hb hm in
theorem center (a : T.a=4) (b : T.b=4) : ∃s : Fin 10,base 5 s=C:=by
  obtain ⟨c,on,eq⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  have same:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare_center T.a T.b (Or.inr ⟨a,b⟩) c on
  exact ⟨c.left,by simpa [base,a] using ((congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center same).symm.trans eq)⟩

include hb hm in
theorem upper (s : Fin 10) (src : base 5 s=C) :
    A≤22.46980712+0.377*d ∧ A≤23.56564256:=by
  have first:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed.physical M T hb hm 3 s false src (Or.inl (by decide))
  have last:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed.physical M T hb hm 5 s false src (Or.inl (by decide))
  norm_num [Deep.B18Actual.TenBareDeepData.rows] at first last
  constructor <;> linarith only [first,last]

include hb hm in
theorem port_upper (s : Fin 10) (back : Bool) (src : base 5 s=C) (zero : ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) (frame s 5 back)=0) :
    A+0.2432*(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed.legMin M T (frame s 5 back))^2≤24.33022569 ∧ A≤23.52151946:=by
  have u:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed.physical M T hb hm 6 s back src (Or.inr zero)
  have v:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed.physical M T hb hm 7 s back src (Or.inr zero)
  norm_num [Deep.B18Actual.TenBareDeepData.rows] at u v
  constructor <;> linarith only [u,v]

include hb hm in
theorem positive (a : T.a=4) (b : T.b=4) (one : ears D=1) (all : ∀i,0<((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i) : False:=by
  obtain ⟨s,src⟩:=center M T hb hm a b
  obtain ⟨u,v⟩:=upper M T hb hm s src
  have basic:B0≤A:=by
    have bp:=Ears.B18Actual.TenEarOuter.physical M T.P T.whole hb one
    change (7.85+0.45)*(2*Real.pi)-16*1.65146-2.3345≤A at bp
    linarith only [bp]
  have π:=Real.pi_gt_d6
  by_cases small:d≤(1.55:ℝ)^2
  · linarith only [basic,u,small,π]
  have sep:(1.38:ℝ)^2≤d:=by linarith only [lt_of_not_ge small]
  have r5 : Circles.B18Actual.TenBareCircleData.rows 5=(true,1380,0,290):=by decide +kernel
  have gross:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSingleSupply.original M T hb hm one 5 (by decide) none (fun i _=>all i) (by convert sep using 1; norm_num [r5,unit]) (Or.inl ⟨rfl,rfl⟩)
  have n:(active (none:Option (Fin 10))).card=10:=by simp [active]
  rw [n] at gross
  norm_num [r5,unit] at gross
  linarith only [gross,v,π]

include hb hm in
theorem single (one : ears D=1) (s : Fin 10) (back : Bool) (src : base 5 s=C)
    (zero : ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) (frame s 5 back)=0) (all : ∀i∈active (some (frame s 5 back)),0<((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i) : False:=by
  let z:=frame s 5 back
  obtain ⟨up,_⟩:=upper M T hb hm s src
  obtain ⟨u,v⟩:=port_upper M T hb hm s back src zero
  have π:=Real.pi_gt_d6
  have basic:B0≤A:=by
    have bp:=Ears.B18Actual.TenEarOuter.physical M T.P T.whole hb one
    change (7.85+0.45)*(2*Real.pi)-16*1.65146-2.3345≤A at bp
    linarith only [bp]
  by_cases short:d≤(1.55:ℝ)^2
  · linarith only [up,basic,π,short]
  by_cases mid:d≤(1.59:ℝ)^2
  · have earned:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSingleSupply.middle M T hb hm one z all (le_of_lt (lt_of_not_ge short))
    linarith only [earned,up,π,mid]
  have far:(1.59:ℝ)^2≤d:=le_of_lt (lt_of_not_ge mid)
  obtain ⟨lo,hi⟩:=shell_bounds M T z
  have refund (k : ℝ) (K : k≤1/upperRadius-1-shell M T z) (pos : 0≤k) :
      k^2≤(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed.legMin M T z)^2:=pow_le_pow_left₀ pos (K.trans (le_max_right _ _)) 2
  have n:(active (some z)).card=9:=by simp [active]
  have r1 : Circles.B18Actual.TenBareCircleData.rows 1=(true,1590,1586,65):=by decide +kernel
  have r2 : Circles.B18Actual.TenBareCircleData.rows 2=(true,1590,1685,111):=by decide +kernel
  have r3 : Circles.B18Actual.TenBareCircleData.rows 3=(true,1590,1740,137):=by decide +kernel
  by_cases l:shell M T z≤1.685
  · have mass:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSingleSupply.original M T hb hm one 1 (by decide) (some z) all (by convert far using 1; norm_num [r1,unit])
      (Or.inr ⟨z,by decide,rfl,by convert lo using 1; norm_num [r1,unit],hi⟩)
    rw [n] at mass
    norm_num [r1,unit] at mass
    have gain:=refund (1/upperRadius-1-1.685) (by linarith only [l]) (by norm_num [upperRadius,upperRadiusQ])
    norm_num [upperRadius,upperRadiusQ] at gain
    dsimp only [z] at gain
    linarith only [mass,gain,u,π]
  by_cases h:shell M T z≤1.74
  · have mass:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSingleSupply.original M T hb hm one 2 (by decide) (some z) all (by convert far using 1; norm_num [r2,unit])
      (Or.inr ⟨z,by decide,rfl,by convert (le_of_not_ge l) using 1; norm_num [r2,unit],hi⟩)
    rw [n] at mass
    norm_num [r2,unit] at mass
    have gain:=refund (1/upperRadius-1-1.74) (by linarith only [h]) (by norm_num [upperRadius,upperRadiusQ])
    norm_num [upperRadius,upperRadiusQ] at gain
    dsimp only [z] at gain
    linarith only [mass,gain,u,π]
  · have mass:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSingleSupply.original M T hb hm one 3 (by decide) (some z) all (by convert far using 1; norm_num [r3,unit])
      (Or.inr ⟨z,by decide,rfl,by convert (le_of_not_ge h) using 1; norm_num [r3,unit],hi⟩)
    rw [n] at mass
    norm_num [r3,unit] at mass
    linarith only [mass,v,π]

end
end DiskCovering.N30.Lower.B18.K10.Bare.Equal.B18Actual.TenBareEqualSingle
