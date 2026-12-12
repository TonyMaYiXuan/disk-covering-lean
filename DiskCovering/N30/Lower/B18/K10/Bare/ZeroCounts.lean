module

public import DiskCovering.N30.Lower.B18.K10.Bare.Equal.Single
public import DiskCovering.N30.Lower.B18.K10.Bare.FullSupply

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareZeroCounts
open Root (upperRadius upperRadiusQ)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Fixed.B18Actual.TenBareFixedPlan DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply Circles.B18Actual.TenBareCircleBounds DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSupply
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18) (hm : M.diagram.m=30)
local notation "D" => M.diagram
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "d" => TwoEars.Fan.Zero.sideSq D T.x T.y
local notation "A" => Ears.B18Actual.TenEarCenter.inside M 0.45
local notation "C" => Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y
local notation "baseFee" => (7.65*(2*Real.pi)-18*1.415)
local notation "count" => DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply.tripleCount W

include hb in
theorem basic (zero : ears D=0) : baseFee+0.198*(count:ℝ)≤A:=by
  have paid:=received M T hb zero ∅ (by simp)
  simpa only [exchange,Finset.sum_empty,add_zero] using paid

include hb hm in
theorem full_circle (zero : ears D=0) (all : ∀i,0<((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i)
    (r : Fin 23) (u g : Nat) (row : Circles.B18Actual.TenBareCircleData.rows r=(false,u,0,g))
    (sep : (unit u:ℝ)^2≤d) : baseFee+(unit g:ℝ)+0.198*(count:ℝ)<A:=by
  have h:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply.original M T hb hm zero r (by rw [row]) none (fun i _=>all i)
    (by simpa [row] using sep) (Or.inl ⟨by rw [row],rfl⟩)
  simpa only [row] using h

include hb hm in
theorem port_circle (zero : ears D=0) (z : Fin 10) (all : ∀i∈active (some z),0<((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i)
    (r : Fin 23) (u v g : Nat) (row : Circles.B18Actual.TenBareCircleData.rows r=(false,u,v,g)) (pos : v≠0)
    (sep : (unit u:ℝ)^2≤d) (near : (unit v:ℝ)≤shell M T z) :
    baseFee+(unit g:ℝ)+0.198*(count:ℝ)<A:=by
  obtain ⟨_,hi⟩:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSingleSupply.shell_bounds M T z
  have h:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply.original M T hb hm zero r (by rw [row]) (some z) all
    (by simpa [row] using sep) (Or.inr ⟨z,by simpa [row] using pos,rfl,by simpa [row] using near,hi⟩)
  simpa only [row] using h

include hb hm in
theorem unequal_positive (s : Fin 10) (src : base 4 s=C) (zero : ears D=0)
    (all : ∀i,0<((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i) (many : 1≤count) : False:=by
  have lower:=basic M T hb zero
  have π:=Real.pi_gt_d6
  have k:(1:ℝ)≤(count:ℝ):=by exact_mod_cast many
  have v:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed.physical M T hb hm 0 s false src (Or.inl (by decide))
  norm_num [Deep.B18Actual.TenBareDeepData.rows] at v
  have u:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed.physical M T hb hm 1 s false src (Or.inl (by decide))
  norm_num [Deep.B18Actual.TenBareDeepData.rows] at u
  by_cases one:d≤1
  · linarith only [lower,u,one,π,k]
  by_cases a150:d≤(1.50:ℝ)^2
  · have earned:=full_circle M T hb hm zero all 8 1000 189 (by decide)
      (by norm_num [unit] ; linarith only [one])
    norm_num [unit] at earned
    linarith only [earned,u,a150,π,k]
  have earned:=full_circle M T hb hm zero all 9 1500 309 (by decide)
    (by norm_num [unit] ; linarith only [a150])
  norm_num [unit] at earned
  linarith only [earned,v,π,k]

include hb hm in
theorem unequal_port (s : Fin 10) (src : base 4 s=C) (zero : ears D=0)
    (back : Bool) (inactive : ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) (frame s 4 back)=0)
    (all : ∀i∈active (some (frame s 4 back)),0<((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i) (many : 2≤count) : False:=by
  have lower:=basic M T hb zero
  have π:=Real.pi_gt_d6
  have k:(2:ℝ)≤(count:ℝ):=by exact_mod_cast many
  have u:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed.physical M T hb hm 1 s false src (Or.inl (by decide))
  norm_num [Deep.B18Actual.TenBareDeepData.rows] at u
  have v:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed.physical M T hb hm 2 s back src (Or.inr inactive)
  norm_num [Deep.B18Actual.TenBareDeepData.rows] at v
  let z:=frame s 4 back
  obtain ⟨lo,_⟩:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSingleSupply.shell_bounds M T z
  by_cases a150:d≤(1.50:ℝ)^2
  · linarith only [lower,u,a150,π,k]
  have earned:=port_circle M T hb hm zero z all 14 1500 1586 45 (by decide) (by decide)
    (by norm_num [unit] ; linarith only [a150]) (by norm_num [unit] ; linarith only [lo])
  norm_num [unit] at earned
  linarith only [earned,v,π,k]

include hb hm in
theorem equal_positive (s : Fin 10) (src : base 5 s=C) (zero : ears D=0)
    (all : ∀i,0<((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i) (many : 3≤count) : False:=by
  have lower:=basic M T hb zero
  have π:=Real.pi_gt_d6
  have k:(3:ℝ)≤(count:ℝ):=by exact_mod_cast many
  have u:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed.physical M T hb hm 3 s false src (Or.inl (by decide))
  norm_num [Deep.B18Actual.TenBareDeepData.rows] at u
  have v:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed.physical M T hb hm 4 s false src (Or.inl (by decide))
  norm_num [Deep.B18Actual.TenBareDeepData.rows] at v
  have x:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed.physical M T hb hm 5 s false src (Or.inl (by decide))
  norm_num [Deep.B18Actual.TenBareDeepData.rows] at x
  by_cases one:d≤1
  · linarith only [lower,u,one,π,k]
  by_cases a150:d≤(1.50:ℝ)^2
  · have earned:=full_circle M T hb hm zero all 8 1000 189 (by decide)
      (by norm_num [unit] ; linarith only [one])
    norm_num [unit] at earned
    linarith only [earned,u,a150,π,k]
  by_cases a160:d≤(1.60:ℝ)^2
  · have earned:=full_circle M T hb hm zero all 9 1500 309 (by decide)
      (by norm_num [unit] ; linarith only [a150])
    norm_num [unit] at earned
    linarith only [earned,u,a160,π,k]
  by_cases a168:d≤(1.68:ℝ)^2
  · have earned:=full_circle M T hb hm zero all 10 1600 343 (by decide)
      (by norm_num [unit] ; linarith only [a160])
    norm_num [unit] at earned
    linarith only [earned,v,a168,π,k]
  by_cases a172:d≤(1.72:ℝ)^2
  · have earned:=full_circle M T hb hm zero all 11 1680 370 (by decide)
      (by norm_num [unit] ; linarith only [a168])
    norm_num [unit] at earned
    linarith only [earned,v,a172,π,k]
  by_cases a174:d≤(1.74:ℝ)^2
  · have earned:=full_circle M T hb hm zero all 12 1720 374 (by decide)
      (by norm_num [unit] ; linarith only [a172])
    norm_num [unit] at earned
    linarith only [earned,v,a174,π,k]
  have earned:=full_circle M T hb hm zero all 13 1740 377 (by decide)
    (by norm_num [unit] ; linarith only [a174])
  norm_num [unit] at earned
  linarith only [earned,x,π,k]

include hb hm in
theorem equal_port (s : Fin 10) (src : base 5 s=C) (zero : ears D=0)
    (back : Bool) (inactive : ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) (frame s 5 back)=0)
    (all : ∀i∈active (some (frame s 5 back)),0<((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i) (many : 4≤count) : False:=by
  have lower:=basic M T hb zero
  have π:=Real.pi_gt_d6
  have k:(4:ℝ)≤(count:ℝ):=by exact_mod_cast many
  have u:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed.physical M T hb hm 3 s false src (Or.inl (by decide))
  norm_num [Deep.B18Actual.TenBareDeepData.rows] at u
  have v:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed.physical M T hb hm 4 s false src (Or.inl (by decide))
  norm_num [Deep.B18Actual.TenBareDeepData.rows] at v
  let z:=frame s 5 back
  obtain ⟨lo,hi⟩:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSingleSupply.shell_bounds M T z
  obtain ⟨refund,flat⟩:=Equal.B18Actual.TenBareEqualSingle.port_upper M T hb hm s back src inactive
  have leg (c : ℝ) (small : shell M T z≤c) (pos : 0≤1/upperRadius-1-c) :
      (1/upperRadius-1-c)^2≤(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed.legMin M T z)^2:=
    pow_le_pow_left₀ pos ((show 1/upperRadius-1-c≤1/upperRadius-1-shell M T z by linarith only [small]).trans (le_max_right _ _)) 2
  by_cases one:d≤1
  · linarith only [lower,u,one,π,k]
  by_cases a156:d≤(1.56:ℝ)^2
  · have earned:=port_circle M T hb hm zero z all 15 1000 1586 14 (by decide) (by decide)
      (by norm_num [unit] ; linarith only [one]) (by norm_num [unit] ; linarith only [lo])
    norm_num [unit] at earned
    linarith only [earned,u,a156,π,k]
  by_cases a160:d≤(1.60:ℝ)^2
  · have earned:=port_circle M T hb hm zero z all 16 1560 1586 55 (by decide) (by decide)
      (by norm_num [unit] ; linarith only [a156]) (by norm_num [unit] ; linarith only [lo])
    norm_num [unit] at earned
    linarith only [earned,u,a160,π,k]
  by_cases a162:d≤(1.62:ℝ)^2
  · have earned:=port_circle M T hb hm zero z all 17 1600 1586 64 (by decide) (by decide)
      (by norm_num [unit] ; linarith only [a160]) (by norm_num [unit] ; linarith only [lo])
    norm_num [unit] at earned
    linarith only [earned,v,a162,π,k]
  by_cases h18:shell M T z≤1.66
  · have earned:=port_circle M T hb hm zero z all 18 1620 1586 68 (by decide) (by decide)
      (by norm_num [unit] ; linarith only [a162]) (by norm_num [unit] ; linarith only [lo])
    norm_num [unit] at earned
    have legBound:=leg 1.66 h18 (by norm_num [upperRadius,upperRadiusQ])
    norm_num [upperRadius,upperRadiusQ] at legBound
    dsimp only [z] at legBound
    linarith only [earned,refund,legBound,π,k]
  by_cases h19:shell M T z≤1.70
  · have earned:=port_circle M T hb hm zero z all 19 1620 1660 94 (by decide) (by decide)
      (by norm_num [unit] ; linarith only [a162]) (by norm_num [unit] ; linarith only [h18])
    norm_num [unit] at earned
    have legBound:=leg 1.70 h19 (by norm_num [upperRadius,upperRadiusQ])
    norm_num [upperRadius,upperRadiusQ] at legBound
    dsimp only [z] at legBound
    linarith only [earned,refund,legBound,π,k]
  by_cases h20:shell M T z≤1.72
  · have earned:=port_circle M T hb hm zero z all 20 1620 1700 111 (by decide) (by decide)
      (by norm_num [unit] ; linarith only [a162]) (by norm_num [unit] ; linarith only [h19])
    norm_num [unit] at earned
    have legBound:=leg 1.72 h20 (by norm_num [upperRadius,upperRadiusQ])
    norm_num [upperRadius,upperRadiusQ] at legBound
    dsimp only [z] at legBound
    linarith only [earned,refund,legBound,π,k]
  by_cases h21:shell M T z≤1.75
  · have earned:=port_circle M T hb hm zero z all 21 1620 1720 124 (by decide) (by decide)
      (by norm_num [unit] ; linarith only [a162]) (by norm_num [unit] ; linarith only [h20])
    norm_num [unit] at earned
    have legBound:=leg 1.75 h21 (by norm_num [upperRadius,upperRadiusQ])
    norm_num [upperRadius,upperRadiusQ] at legBound
    dsimp only [z] at legBound
    linarith only [earned,refund,legBound,π,k]
  have earned:=port_circle M T hb hm zero z all 22 1620 1750 139 (by decide) (by decide)
    (by norm_num [unit] ; linarith only [a162]) (by norm_num [unit] ; linarith only [h21])
  norm_num [unit] at earned
  linarith only [earned,flat,π,k]

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareZeroCounts
