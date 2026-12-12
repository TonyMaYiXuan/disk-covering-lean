module

public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialSupport
public import DiskCovering.N28.Lower.B17.OneEar.Grid

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length length_le_of_sq_le)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount

open Minimality.ThreeFan (L sine_at)
open B16.OwnerCaps.Radial (rad)
open Minimality.OwnerEdgeTax (A)
noncomputable section

private theorem cell_at {m : ℝ} (hm : 1-upperRadius≤m) (hm' : m≤1) :
    ∃ i : Cell,(left i.val:ℝ)≤m ∧ m≤(left (i.val+1):ℝ) :=by
  let u:=(m-(1-upperRadius))*1024/upperRadius
  have hU : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  obtain ⟨i,il,ir⟩:=Geometry.Wheel.RegularWheel.exists_grid_cell 1024 (by decide) u
    (by dsimp [u]; exact div_nonneg (by linarith) hU.le)
    ((div_le_iff₀ hU).mpr (by norm_num only [Nat.cast_ofNat]; nlinarith only [hm']))
  change (i.val:ℝ)≤(m-(1-upperRadius))*1024/upperRadius at il
  change (m-(1-upperRadius))*1024/upperRadius≤(i.val:ℝ)+1 at ir
  have l:=(le_div_iff₀ hU).mp il
  have h:=(div_le_iff₀ hU).mp ir
  refine ⟨i,?_⟩
  norm_num [left,upperRadius,upperRadiusQ] at l h ⊢
  constructor <;> linarith only [l,h]

theorem cells {d : Fin 28→Point} {C : BoundaryCycle d} (hn : NormalizedCover d upperRadius) (j : Fin C.count) :
    ∃ i : Cell,(r i:ℝ)≤rad C j ∧ rad C j≤(R i:ℝ) ∧
      DiskCovering.Energy.SupportCapacity.UnitCircleFootprint.halfAngle upperRadius (d (C.owner j))≤(S i:ℝ) :=by
  have hU : 0<upperRadius :=by norm_num [upperRadius,upperRadiusQ]
  have pos:=Classification.OwnerJensen.owner_bounds C hn hU (by norm_num [upperRadius,upperRadiusQ]) j
  have hl:=boundary_center_far hn.covering (C.owner_boundary j)
  have hr : length (d (C.owner j))≤1:=length_le_of_sq_le (by norm_num)
    (by nlinarith [hn.radial_wall (C.owner j),sq_nonneg upperRadius])
  obtain ⟨i,l,h⟩:=cell_at hl hr
  obtain ⟨_,iL,iR,s0,s1,ok⟩:=valid_radius i
  have iLR := (Rat.cast_le (K := ℝ)).2 iL
  have iRR := (Rat.cast_le (K := ℝ)).2 iR
  push_cast at iLR iRR
  refine ⟨i, (le_div_iff₀ hU).mpr (iLR.trans l),
    (div_le_iff₀ hU).mpr (h.trans iRR), ?_⟩
  exact Classification.SupportPrice.angle_in_box _ _ _ _ l h pos.1 s0 (s1.trans (by norm_num)) ok

theorem regular_price (v : ℚ) {d : Fin 28→Point} {C : BoundaryCycle d} (hn : NormalizedCover d upperRadius)
    (a : Fin C.count) (f : VoronoiFace d)
    (side : (C.owner a,C.owner (C.next a))∈Minimality.TwoSideCapacity.sides f)
    (i j : Cell) (ri : (r i:ℝ)≤rad C a ∧ rad C a≤(R i:ℝ))
    (rj : (r j:ℝ)≤rad C (C.next a) ∧ rad C (C.next a)≤(R j:ℝ))
    (h : Minimality.OwnerEdgeTax.delta C a≤(width i j:ℝ)) :
    (B18.K8.EightShell.Price.edgeBox v (r i) (r j) (R i) (R j) (width i j) (tangent i j):ℝ)≤Minimality.TwoSideCapacity.ownerCost C a+A-Minimality.TwoSideCapacity.value f-
      (v:ℝ)*Minimality.OwnerEdgeTax.delta C a :=by
  obtain ⟨ip,_,_,_,is,_⟩:=valid_radius i
  obtain ⟨jp,_,_,_,js,_⟩:=valid_radius j
  apply B18.K8.EightShell.Price.regular_box v (r i) (r j) (R i) (R j) (width i j) (tangent i j)
    hn a f side ri rj h _ (by exact_mod_cast ip) (by exact_mod_cast jp)
  have bound := (Rat.cast_le (K := ℝ)).2
    (show width i j ≤ 1/2 by unfold width; linarith only [is, js])
  push_cast at bound
  exact bound

theorem regular {d : Fin 28→Point} {C : BoundaryCycle d} (hn : NormalizedCover d upperRadius)
    (a : Fin C.count) (f : VoronoiFace d)
    (side : (C.owner a,C.owner (C.next a))∈Minimality.TwoSideCapacity.sides f)
    (i j : Cell) (ri : (r i:ℝ)≤rad C a ∧ rad C a≤(R i:ℝ))
    (rj : (r j:ℝ)≤rad C (C.next a) ∧ rad C (C.next a)≤(R j:ℝ))
    (h : Minimality.OwnerEdgeTax.delta C a≤(width i j:ℝ)) :
    (edge i j:ℝ)≤Minimality.TwoSideCapacity.ownerCost C a+A-Minimality.TwoSideCapacity.value f-
      (p:ℝ)*Minimality.OwnerEdgeTax.delta C a :=regular_price p hn a f side i j ri rj h

theorem trig_at {x : ℝ} (x0 : 0≤x) (x1 : x≤5/4) :
    ∃ a : Angle,(t a:ℝ)≤x ∧ x≤(next a:ℝ) :=by
  obtain ⟨i,lo,hi⟩:=Geometry.Wheel.RegularWheel.exists_grid_cell 2048 (by decide) (8192*x/5)
    (by positivity) (by linarith only [x1])
  exact ⟨i,by unfold t; push_cast; linarith only [lo],by unfold next; push_cast; linarith only [hi]⟩

theorem sin_upper {x : ℝ} (hx : 0≤x) (xt : x≤1) :
    Real.sin x≤x-x^3/6+x^5/120 :=by
  have h:=DiskCovering.Energy.Analytic.TrigonometricQuartic.seventh_error (Real.pi/2) (-x)
  have sn : Real.cos (Real.pi/2 + -x)=Real.sin x:=by rw [Real.cos_add]; simp
  have poly : DiskCovering.Energy.Analytic.TrigonometricQuartic.cosineSeventh (Real.pi/2) (-x)=x-x^3/6+x^5/120-x^7/5040:=by
    simp only [DiskCovering.Energy.Analytic.TrigonometricQuartic.cosineSeventh,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,one_mul]
    ring
  rw [sn,poly,abs_neg,abs_of_nonneg hx] at h
  have p : x^7*x≤x^7*8:=mul_le_mul_of_nonneg_left (by linarith only [xt]) (pow_nonneg hx 7)
  linarith only [(abs_le.mp h).2,show x^8≤8*x^7 by simpa only [pow_succ x 7,mul_comm] using p]

theorem fee_le_general (leg : DiskCovering.N28.Lower.B17.FourCut.Leg) (z₁ z₂ : ℚ)
    (lk : ((idx z₁).val:ℚ)≤600*z₁)
    (hk : (idx z₂).val=2400 ∨ 600*z₂<(idx z₂).val+1)
    (ll : (z₁:ℝ)≤leg.squared) (hh : leg.squared≤(z₂:ℝ)) :
    (legFee z₁ z₂:ℝ)≤A-leg.area :=by
  obtain ⟨k,l,h,u,v⟩:=DiskCovering.N28.Lower.B17.FourCut.box leg.nonneg leg.cap
  have tx:=DiskCovering.N28.Lower.B17.FourCut.tax_le leg leg k (by linarith only [u]) (by linarith only [v])
  have lk' : (((idx z₁).val:Nat):ℝ)≤600*(z₁:ℝ):=by exact_mod_cast lk
  have left : idx z₁≤k:=by
    by_contra! e
    have bn : (k.val:ℝ)+1≤(idx z₁).val:=by exact_mod_cast (show k.val+1≤_ from e)
    linarith only [lk',ll,h,bn]
  have right : k ≤ idx z₂ := by
    rcases hk with last|lt
    · apply Fin.le_iff_val_le_val.mpr; rw [last]; have := k.isLt; omega
    · have upper : 600*(z₂:ℝ)<((idx z₂).val:ℝ)+1:=by exact_mod_cast lt
      by_contra! e
      have bn : ((idx z₂).val:ℝ)+1≤k.val:=by exact_mod_cast (show (idx z₂).val+1≤_ from e)
      linarith only [l,hh,upper,bn]
  have rising : Monotone rise:=Fin.monotone_iff_le_succ.mpr (fun i=>(step_tax i).1)
  have falling : Monotone (fun i : DiskCovering.N28.Lower.B17.FourCut.Slab=>-fall i):=Fin.monotone_iff_le_succ.mpr (fun i=>neg_le_neg (step_tax i).2)
  have lo : 2*(rise (idx z₁):ℝ)≤(DiskCovering.N28.Lower.B17.FourCut.tax k:ℝ):=by
    exact_mod_cast (mul_le_mul_of_nonneg_left (rising left) (by decide : (0:ℚ)≤2)).trans (below_tax k).1
  have dec : fall (idx z₂)≤fall k:=neg_le_neg_iff.mp (falling right)
  have hi : 2*(fall (idx z₂):ℝ)≤(DiskCovering.N28.Lower.B17.FourCut.tax k:ℝ):=by
    exact_mod_cast (mul_le_mul_of_nonneg_left dec (by decide : (0:ℚ)≤2)).trans (below_tax k).2
  unfold legFee; push_cast; exact max_le (by linarith only [lo,tx]) (by linarith only [hi,tx])

private theorem slots (z : ℚ) (z0 : 0≤z) :
    ((idx z).val:ℚ)≤600*z ∧ ((idx z).val=2400 ∨ 600*z<(idx z).val+1) :=by
  let m:=(600*z).floor.toNat
  have non : (0:ℤ) ≤ (600*z).floor :=
    Int.floor_nonneg.mpr (mul_nonneg (by norm_num : (0 : ℚ) ≤ 600) z0)
  have same : (m:ℤ)=(600*z).floor:=Int.toNat_of_nonneg non
  have cast : (m:ℚ)=((600*z).floor:ℚ):=by exact_mod_cast same
  have lo : (m:ℚ)≤600*z:=by rw [cast]; exact Int.floor_le _
  have hi : 600*z<(m:ℚ)+1:=by rw [cast]; exact Int.lt_floor_add_one _
  have val : (idx z).val=min 2400 m:=rfl
  rw [val]
  refine ⟨(show ((min 2400 m:Nat):ℚ)≤(m:ℚ) by exact_mod_cast min_le_right 2400 m).trans lo,?_⟩
  by_cases h:2400≤m
  · exact Or.inl (min_eq_left h)
  · exact Or.inr (by rw [min_eq_right (le_of_not_ge h)]; exact hi)

/-- Any pair of rational radius intervals may be used. The cut leg is the
same genuine triangle on both sides of the interval estimate. -/
theorem box_envelope (leg : DiskCovering.N28.Lower.B17.FourCut.Leg) (mr Mr nr Nr : ℚ) {u v x : ℝ}
    (l0 : (0:ℝ)≤mr) (r0 : (0:ℝ)≤nr)
    (l : (mr:ℝ)≤u) (h : u≤(Mr:ℝ)) (k : (nr:ℝ)≤v) (g : v≤(Nr:ℝ))
    (x0 : 0≤x) (x1 : x≤5/4)
    (chord : leg.squared=(u-v)^2+4*(u*v)*(Real.sin (x/2))^2) :
    ∃ a : Angle,(t a:ℝ)≤x ∧ x≤(next a:ℝ) ∧
      (lowerBox mr Mr nr Nr a:ℝ)≤leg.squared ∧ leg.squared≤(upperBox mr Mr nr Nr a:ℝ) ∧
      (legFee (lowerBox mr Mr nr Nr a) (upperBox mr Mr nr Nr a):ℝ)≤A-leg.area ∧
      (mr:ℝ)*nr*sn a/2≤u*v*Real.sin x/2 :=by
  obtain ⟨a,al,ah⟩:=trig_at x0 x1
  have areaL:=mul_le_mul l k r0 (l0.trans l)
  have areaH:=mul_le_mul h g (r0.trans k) ((l0.trans l).trans h)
  have dl : (minDiff mr Mr nr Nr:ℝ)≤|u-v|:=by
    unfold minDiff; push_cast
    exact max_le (abs_nonneg _) (max_le (by linarith only [l,g,le_abs_self (u-v)])
      (by linarith only [k,h,neg_le_abs (u-v)]))
  have dh : |u-v|≤(maxDiff mr Mr nr Nr:ℝ):=by
    unfold maxDiff; push_cast
    have h₁:=le_max_left ((Mr:ℝ)-nr) ((Nr:ℝ)-mr)
    have h₂:=le_max_right ((Mr:ℝ)-nr) ((Nr:ℝ)-mr)
    exact abs_le.mpr ⟨by linarith only [h₂,l,g],by linarith only [h₁,k,h]⟩
  have d0:(0:ℝ)≤(minDiff mr Mr nr Nr:ℝ):=by exact_mod_cast (le_max_left (0:ℚ) _)
  have dl2:=pow_le_pow_left₀ d0 dl 2
  have dh2:=pow_le_pow_left₀ (abs_nonneg _) dh 2
  rw [sq_abs] at dl2 dh2
  obtain ⟨sl,sb,hl,hb,qh,vv⟩:=trig a
  have t0:(0:ℝ)≤t a:=by unfold t; positivity
  have sine : (sn a:ℝ)≤Real.sin x:=(by exact_mod_cast sb : (sn a:ℝ)≤(L (t a):ℝ)).trans (sine_at t0 al x1)
  have loSin : (half a:ℝ)≤Real.sin (x/2):=(by exact_mod_cast hb : (half a:ℝ)≤(L (t a/2):ℝ)).trans
    (sine_at (by push_cast; linarith only [t0]) (by push_cast; linarith only [al]) (by linarith only [x0,x1]))
  have hiAngle := (Rat.cast_le (K := ℝ)).2 vv
  push_cast at hiAngle
  have upSin : Real.sin (x/2)≤Real.sin ((next a:ℝ)/2):=Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [x0,Real.pi_pos]) (by linarith only [hiAngle,Real.pi_gt_three]) (by linarith only [ah])
  have poly :=sin_upper (show 0≤(next a:ℝ)/2 by linarith only [ah,x0]) (by linarith only [hiAngle])
  have hcap : (next a:ℝ)/2-((next a:ℝ)/2)^3/6+((next a:ℝ)/2)^5/120≤(high a:ℝ):=by
    unfold quintic at qh; exact_mod_cast qh
  have half0 : (0:ℝ)≤(half a:ℝ):=by exact_mod_cast hl
  have sn0 : (0:ℝ)≤(sn a:ℝ):=by exact_mod_cast sl
  have z₁:=mul_le_mul areaL (pow_le_pow_left₀ half0 loSin 2) (sq_nonneg _) (mul_nonneg (l0.trans l) (r0.trans k))
  have z₂:=mul_le_mul areaH (pow_le_pow_left₀ (half0.trans loSin) (upSin.trans (poly.trans hcap)) 2)
    (sq_nonneg _) (mul_nonneg ((l0.trans l).trans h) ((r0.trans k).trans g))
  have zl' : (lowerBox mr Mr nr Nr a:ℝ)≤leg.squared:=by unfold lowerBox; push_cast; nlinarith only [dl2,z₁,chord]
  have zh' : leg.squared≤(upperBox mr Mr nr Nr a:ℝ):=by unfold upperBox; push_cast; nlinarith only [dh2,z₂,chord]
  have low0 : (0:ℚ)≤lowerBox mr Mr nr Nr a:=by
    have ml : (0:ℚ)≤mr:=by exact_mod_cast l0
    have nl : (0:ℚ)≤nr:=by exact_mod_cast r0
    unfold lowerBox; positivity
  have up0 : (0:ℚ)≤upperBox mr Mr nr Nr a:=by
    have mh : (0:ℚ)≤Mr:=by exact_mod_cast (l0.trans l).trans h
    have nh : (0:ℚ)≤Nr:=by exact_mod_cast (r0.trans k).trans g
    unfold upperBox; positivity
  have fee:=fee_le_general leg _ _ (slots _ low0).1 (slots _ up0).2 zl' zh'
  have sm:=mul_le_mul areaL sine sn0 (mul_nonneg (l0.trans l) (r0.trans k))
  exact ⟨a,al,ah,zl',zh',fee,by linarith only [sm]⟩

theorem scalar (i j : Cell) (leg : DiskCovering.N28.Lower.B17.FourCut.Leg) {u v x : ℝ}
    (ru : (r i:ℝ)≤u ∧ u≤(R i:ℝ)) (rv : (r j:ℝ)≤v ∧ v≤(R j:ℝ))
    (x0 : 0≤x) (x1 : x≤5/4) (xc : x≤(S i:ℝ)+S j+456/1000)
    (chord : leg.squared=(u-v)^2+4*(u*v)*(Real.sin (x/2))^2) :
    36*A-36/25 < (V 7 i:ℝ)+(V 8 j:ℝ)+u*v*Real.sin x/2+
      (A-leg.area)+(p:ℝ)*(2*Real.pi-x) :=by
  obtain ⟨b,l₀,r₀,bl,bu,bs,cl,cu,ce,θ⟩:=select i j
  have l : (lowL b:ℝ)≤u:= (by exact_mod_cast bl : (lowL b:ℝ)≤r i).trans ru.1
  have h : u≤(highL b:ℝ):=ru.2.trans (by exact_mod_cast bu)
  have k : (lowR b:ℝ)≤v:= (by exact_mod_cast cl : (lowR b:ℝ)≤r j).trans rv.1
  have g : v≤(highR b:ℝ):=rv.2.trans (by exact_mod_cast cu)
  have l0:(0:ℝ)≤lowL b:=by exact_mod_cast l₀
  have r0:(0:ℝ)≤lowR b:=by exact_mod_cast r₀
  obtain ⟨a,al,ah,zl',zh',tax,snm⟩:=box_envelope leg _ _ _ _ l0 r0 l h k g x0 x1 chord
  change (zl b a:ℝ)≤leg.squared at zl'
  change (fee b a:ℝ)≤A-leg.area at tax
  rcases accepted b a with outside|impossible|⟨lb,hb',margin⟩
  · have qt := (Rat.cast_le (K := ℝ)).2 θ
    push_cast at qt
    have dead : (cap b:ℝ)<(t a:ℝ):=by exact_mod_cast outside
    linarith only [dead,qt,xc,al]
  · have dead : (4:ℝ)<(zl b a:ℝ):=by exact_mod_cast impossible
    linarith only [leg.cap,zl',dead]
  have cash := (Rat.cast_lt (K := ℝ)).2 margin
  push_cast at cash
  have up : A≤(B16.OwnerCaps.Radial.Grid.upperA:ℝ):= B16.OwnerCaps.Radial.A_hi
  have l7 : (seven b:ℝ)≤V 7 i:=by exact_mod_cast bs
  have l8 : (eight b:ℝ)≤V 8 j:=by exact_mod_cast ce
  have angleSaving : (p : ℝ) * (2 * (3141592/10^6) - (next a : ℝ)) ≤
      (p : ℝ) * (2 * Real.pi - x) :=
    mul_le_mul_of_nonneg_left (by linarith only [Real.pi_gt_d6, ah])
      (by unfold p; norm_num)
  linarith only [cash,tax,snm,l7,l8,up,angleSaving]

end
end DiskCovering.N28.Lower.B17.OneEar
