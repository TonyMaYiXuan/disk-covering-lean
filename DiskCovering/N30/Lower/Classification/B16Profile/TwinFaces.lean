module

public import DiskCovering.N30.Lower.Classification.B16Profile.DeepGraph
meta import DiskCovering.N30.Lower.Classification.B16Profile.DeepGraph

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Twin
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.StarAngleSupport
open DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell
open scoped BigOperators Classical
noncomputable section

def ordinary : Terms :=
  let c:=2*upperRadiusQ^2
  ⟨1.554,1.235,c*11.523,c*(2.6615-intercept 1.554 1.235)⟩

def tariff : B17Profile.Switch.SeventeenProfile.Tariff := ⟨11.523,3.287,0.664⟩

private theorem ordinary_check : DiskCovering.N30.Lower.Classification.OwnerChordPrice.check (DiskCovering.N30.Lower.Classification.BoundaryFacePrices.price ordinary) 18 0 (1/2)=true := by native_decide

private theorem selected_check : B17Profile.Switch.SeventeenProfile.check (t:=tariff) 22 true ⟨0,2048,0,2048⟩=true := by native_decide

private theorem inside_check : DiskCovering.N30.Lower.B16.StarAngleSupport.check 0.664 2.0861 21 0 3.141593=true := by native_decide

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem plain (hU : D.rho<upperRadius) (i : Fin D.B) :
    area (face D i) upperRadius+11.523*DiskCovering.N30.Lower.Classification.ShortCaps.edgeTurn D i ≤ DiskCovering.N30.Lower.Classification.ShortCaps.edgeCross D i/(2*upperRadius^2)+2.6615 := by
  let f:=face D i
  let e:=sqDist (D.center (D.boundary.owner i)) (D.center (D.boundary.owner (D.boundary.next i)))
  let b:ℝ:=coefficient ordinary.s ordinary.u
  let a:ℝ:=intercept ordinary.s ordinary.u
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have r:=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D
  have priceBound:=DiskCovering.N30.Lower.Classification.OwnerChordPrice.physical D hU (DiskCovering.N30.Lower.Classification.BoundaryFacePrices.price ordinary) ordinary_check
    (by norm_num [DiskCovering.N30.Lower.Classification.BoundaryFacePrices.price, ordinary, upperRadiusQ, coefficient])
    (by norm_num [DiskCovering.N30.Lower.Classification.BoundaryFacePrices.price, ordinary, upperRadiusQ, coefficient]) i
  have m : ((DiskCovering.N30.Lower.Classification.BoundaryFacePrices.price ordinary).m:ℝ)=2*upperRadius^2*11.523:=by norm_num [DiskCovering.N30.Lower.Classification.BoundaryFacePrices.price,ordinary,upperRadius,upperRadiusQ]
  have q : ((DiskCovering.N30.Lower.Classification.BoundaryFacePrices.price ordinary).q:ℝ)=2*upperRadius^2*(2.6615-a):=by
    norm_num [DiskCovering.N30.Lower.Classification.BoundaryFacePrices.price,ordinary,a,intercept,upperRadius,upperRadiusQ]
  rw [m,q] at priceBound
  change (2*upperRadius^2*11.523)*DiskCovering.N30.Lower.Classification.ShortCaps.edgeTurn D i-2*upperRadius^2*(2.6615-a)≤DiskCovering.N30.Lower.Classification.ShortCaps.edgeCross D i-2*b*e at priceBound
  have B:=face_cap D i ordinary (by norm_num [ordinary]) (by norm_num [ordinary])
  change (2*D.rho^2)*area f D.rho≤2*a*D.rho^2+2*b*e at B
  have same : (2*upperRadius^2)*area f upperRadius=(2*D.rho^2)*area f D.rho:=by
    unfold area; field_simp [U.ne',r.ne']
  have pos : 0≤2*a:=by norm_num [a,ordinary,intercept]
  have le:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.radius_nonneg hU.le 2) pos
  apply (mul_le_mul_iff_right₀ (show 0<2*upperRadius^2 by positivity)).mp
  simp only [mul_add,mul_div_cancel₀ _ (by positivity : 2*upperRadius^2≠0)]
  nlinarith only [same,B,le,priceBound]

theorem outer (hU : D.rho<upperRadius) (Y : Finset (Fin D.m)) (sub : Y⊆Q D)
    (i : Fin D.B) (hi : face D i∈layer D (Q D) 1) :
    area (face D i) upperRadius+0.664*sector D Y (face D i)+11.523*DiskCovering.N30.Lower.Classification.ShortCaps.edgeTurn D i≤DiskCovering.N30.Lower.Classification.ShortCaps.edgeCross D i/(2*upperRadius^2)+
      (if receives D Y (face D i) then 3.287 else 2.6615) := by
  let f:=face D i
  by_cases h : receives D Y f
  · obtain ⟨z,hz⟩:=show (f.val∩Y).Nonempty from h
    have H:=(Finset.mem_filter.mp hi).2
    have eq : f.val∩Y=f.val∩Q D := Finset.eq_of_subset_of_card_le (Finset.inter_subset_inter_left sub) (by
      rw [H]; exact Finset.card_pos.mpr ⟨z,hz⟩)
    have sect : sector D Y f=sector D (Q D) f:=by rw [sector_on D Y,sector_on D (Q D),eq]
    obtain ⟨p,q,ne⟩:=boundary_labels D i
    have ch:=chord_of_pair D H ne p q (out D _) (out D _) upperRadius
    have fb:=one_face D 0.664 (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le hi
    rw [ch] at fb
    have paid:=B17Profile.Switch.SeventeenProfile.affine_of_check tariff (by norm_num [tariff]) (by norm_num [tariff]) selected_check (B17Profile.Switch.SeventeenProfile.physical D i hU).some
    have px : 11.523*DiskCovering.N30.Lower.Classification.ShortCaps.edgeTurn D i-3.287≤DiskCovering.N30.Lower.Classification.ShortCaps.edgeCross D i/(2*upperRadius^2)-chordCapacity 0.664 (B17Profile.Switch.SeventeenProfile.chord D i) := by
      convert paid using 1 <;> norm_num [tariff,DiskCovering.N30.Lower.Classification.ShortCaps.edgeTurn,DiskCovering.N30.Lower.Classification.ShortCaps.edgeCross,B17Profile.Switch.SeventeenProfile.chord]
    change area f upperRadius+0.664*sector D (Q D) f≤chordCapacity 0.664 (B17Profile.Switch.SeventeenProfile.chord D i) at fb
    change area f upperRadius+0.664*sector D Y f+_≤_+(if receives D Y f then _ else _)
    rw [ite_eq_left h,sect]; linarith only [fb,px]
  · have empty : f.val∩Y=∅:=Finset.not_nonempty_iff_eq_empty.mp h
    have sect : sector D Y f=0:=by rw [sector_on,empty,Finset.sum_empty]
    change area f upperRadius+0.664*sector D Y f+_≤_+(if receives D Y f then _ else _)
    simpa only [ite_eq_right h,sect,mul_zero,add_zero] using plain D hU i

theorem inside (hU : D.rho<upperRadius) (Y : Finset (Fin D.m)) (z : Fin D.m) (f : D.Face)
    (unique : ∀ x∈f.val∩Y,∀ y∈f.val∩Y,x=y)
    (separate : z∈f.val → ¬receives D Y f) :
    area f upperRadius+0.664*sector D Y f+(if f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center z then DiskCovering.N30.Lower.B16.TwoFiveStars.tax D.rho f else 0) ≤
      1.29904+(if receives D Y f then 0.78706 else 0) := by
  have pr:=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D
  have scale : area f upperRadius≤area f D.rho:=div_le_div_of_nonneg_left (abs_nonneg _)
    (by positivity) (by have hh:=pow_le_pow_left₀ D.radius_nonneg hU.le 2; linarith only [hh])
  rw [sector_on]
  by_cases h : receives D Y f
  · obtain ⟨y,hy⟩:=show (f.val∩Y).Nonempty from h
    have e : f.val∩Y={y}:=by
      ext x; simp only [Finset.mem_singleton]; exact ⟨fun hm=>unique x hm y hy,fun eq=>eq.symm ▸ hy⟩
    have off : f∉DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center z:=fun hit=>separate ((mem_star _ _).mp hit) h
    rw [e,Finset.sum_singleton,ite_eq_left h,ite_eq_right off,add_zero]
    have mem:=(Finset.mem_inter.mp hy).1
    have dom:=angle_domain mem
    have hx : ((0:ℚ):ℝ)≤angleAt y f ∧ angleAt y f≤((3.141593:ℚ):ℝ) := by
      norm_num; exact ⟨dom.1,by linarith [dom.2,Real.pi_lt_d6]⟩
    have J:=DiskCovering.N30.Lower.B16.StarAngleSupport.check_sound 21 inside_check hx
    norm_num at J
    linarith only [scale,face_bound D.normalizedCover pr f mem,J]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty,ite_eq_right h]
    have t:=DiskCovering.N30.Lower.B16.TwoFiveStars.tax_nonneg D.normalizedCover pr f
    have mx : DiskCovering.N30.Lower.B16.TwoFiveStars.maximumArea≤1.29904:=by
      have s : Real.sqrt 3≤1.732052:=by nlinarith only [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
      unfold DiskCovering.N30.Lower.B16.TwoFiveStars.maximumArea; linarith
    unfold DiskCovering.N30.Lower.B16.TwoFiveStars.tax at *
    split_ifs <;> linarith only [t,scale,mx]

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Twin
