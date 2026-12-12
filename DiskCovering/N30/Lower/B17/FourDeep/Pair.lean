module

public import DiskCovering.N30.Lower.B17.OneDeep.Nine.Prices
meta import DiskCovering.N30.Lower.B17.OneDeep.Nine.Prices

@[expose] public section

namespace DiskCovering.N30.Lower.B17.FourDeep
open DiskCovering.Geometry.Basic (length length_nonneg vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier
open B16.StarAngleSupport B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget OneDeep.Nine
open scoped BigOperators
noncomputable section

set_option maxRecDepth 2000 in
theorem supports {x : ℝ} (hx : x∈Set.Icc 0 Real.pi) :
    faceSupport x+(5/8)*x≤2.0342 ∧ 2*faceSupport x+(5/8)*x≤3.2914 := by
  have dom : ((0:ℚ):ℝ)≤x ∧ x≤((13/4:ℚ):ℝ):=by
    norm_num;exact ⟨hx.1,by linarith only [hx.2,Real.pi_lt_d2]⟩
  have a:=check_sound (k:=5/8) (cap:=2.0342) 20 (a:=0) (b:=13/4) (x:=x) (by native_decide) dom
  have b:=check_sound (k:=5/16) (cap:=1.6457) 20 (a:=0) (b:=13/4) (x:=x) (by native_decide) dom
  norm_num at a b
  exact ⟨by linarith only [a],by linarith only [b]⟩

private theorem flat_branch {x : ℝ} (lo : 0≤x) :
    2*Real.sin x+(5/8)*(Real.pi-x)≤3.2914 := by
  by_cases a : x≤0.96
  · linarith only [Real.sin_le lo,a,Real.pi_lt_d6]
  by_cases h : 1.1≤x
  · linarith only [Real.sin_le_one x,h,Real.pi_lt_d6]
  have one : Real.sin 1≤0.842:=by
    have ok:=Exact.Interval.RationalTrig.sinRadianBounds_sound (1:ℚ) (84/100) (842/1000) (by native_decide)
    norm_num at ok
    linarith only [ok.2]
  have diff:= (Real.abs_sin_sub_sin_le x 1).trans (show |x-1|≤0.1 by
    apply abs_le.mpr;constructor <;> linarith only [a,h])
  linarith only [(abs_le.mp diff).2,one,a,Real.pi_lt_d6]

theorem pairs {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity (5/8) d+chordCapacity 0 d≤3.2914 := by
  let x:=Real.arcsin d
  have lo : 0≤x:=Real.arcsin_nonneg.mpr d0
  have h:=supports (x:=x) ⟨lo,by dsimp only [x];linarith only [Real.arcsin_le_pi_div_two d,Real.pi_pos]⟩
  have sa : Real.sin x=d:=Real.sin_arcsin (by linarith only [d0]) d1
  have ca : Real.cos x=Real.sqrt (1-d^2):=Real.cos_arcsin _
  have dc:=mul_nonneg d0 (Real.sqrt_nonneg (1-d^2))
  have zero : chordCapacity 0 d=d*(1+Real.sqrt (1-d^2)):=by
    simp only [chordCapacity,zero_mul,add_zero]
    exact max_eq_left (by nlinarith only [dc])
  rw [zero,←le_sub_iff_add_le,chordCapacity]
  apply max_le
  · have n:=h.2
    rw [faceSupport,sa,ca] at n
    dsimp only [x] at n
    linarith only [n]
  · have n:=flat_branch lo
    rw [sa] at n
    dsimp only [x] at n
    linarith only [n]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {z : Fin D.m}

theorem paired (dz : z∈deepSites D.center) (f : OneDeep.Nine.Star D z) :
    area f.val D.rho+(5/8)*angleAt z f.val+area (mate D dz f) D.rho≤3.2914:=by
  let g:=mate D dz f
  let a:=other f 0
  let b:=other f 1
  let d:=length (vsub (D.center b) (D.center a))/(2*D.rho)
  have pos:=Classification.OwnerAreaBudget.positive_radius D
  obtain ⟨_,ag,bg⟩:=across_mate D dz f
  obtain ⟨v,vg,va,vb⟩:=face_exists_third_label g a b
  have l:=triangle_at D D.rho pos le_rfl f.val f.property (other_mem f 0) (other_mem f 1)
    (other_ne f 0) (other_ne f 1) (other_distinct f) (5/8)
  have r:=triangle_at D D.rho pos le_rfl g vg ag bg va.symm vb.symm (other_distinct f) 0
  have le:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods g bg) (D.witness_rods g ag)
  change length (vsub (D.center b) (D.center a))≤2*D.rho at le
  have both:=pairs (d:=d) (div_nonneg (length_nonneg _) (by positivity))
    ((div_le_one (by positivity)).mpr le)
  change area f.val D.rho+(5/8)*angleAt z f.val≤chordCapacity (5/8) d at l
  change area g D.rho+0*angleAt v g≤chordCapacity 0 d at r
  linarith only [l,r,both]

end
end DiskCovering.N30.Lower.B17.FourDeep
