module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.SquaredAngles
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.SquaredAngles

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Unequal
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile B16.StarFaceGeometry DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

def schedule : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.SquaredAngles.Fees:=⟨0.72,0.48,0.255,0.18,2.2697⟩
abbrev tree:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.SquaredAngles.tree schedule

theorem central_checked : tree 36 true 0 3.1416 0 3.1416=true:=by native_decide

theorem angle_bill {x y : ℝ} (x0 : 0≤x) (y0 : 0≤y) (total : x+y≤Real.pi) :
    2*Real.sin x*Real.sin y*Real.sin (x+y)+0.72*x+0.48*y-
      0.255*(Real.sin x)^2-0.18*(Real.sin y)^2≤2.2697:=by
  simpa only [schedule,Rat.cast_ofScientific] using
    DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.SquaredAngles.angle_bill schedule (by norm_num [schedule]) (by norm_num [schedule]) (by norm_num [schedule]) (by norm_num [schedule]) central_checked x0 y0 total

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem center (hU : D.rho<upperRadius) (f : D.Face) {x y z : Fin D.m} (xf : x∈f.val) (yf : y∈f.val)
    (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    area f upperRadius+0.72*angleAt x f+0.48*angleAt y f-
      0.06375*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D z y-0.045*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D x z≤2.2697:=by
  obtain ⟨r,r0,r1,total,ar,zy,zx,_⟩:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.circle_data D hU f xf yf zf xy xz yz
  let a:=angleAt x f;let b:=angleAt y f;let c:=angleAt z f
  have X:=angle_domain xf;have Y:=angle_domain yf;have Z:=angle_domain zf
  have cap:=angle_bill X.1 Y.1 (by linarith only [total,Z.1])
  rw [show angleAt x f+angleAt y f=Real.pi-angleAt z f by linarith only [total],Real.sin_pi_sub] at cap
  have small : 0.72*a+0.48*b≤2.2697:=by dsimp only [a,b];linarith only [total,Y.1,Z.1,Real.pi_lt_d6]
  have rr : r^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ r0 r1 2
  have L:=mul_le_mul_of_nonneg_left small (sub_nonneg.mpr rr)
  have H:=mul_le_mul_of_nonneg_left cap (sq_nonneg r)
  dsimp only [a,b] at L
  nlinarith only [L,H,ar,zy,zx]

/-- In the side triangle the edge opposite the third label carries the positive
square deducted at the same two named sites on the central DDD. -/
theorem side_at (p w k cap : ℚ) (h0 : 0≤p) (hk : 0≤k)
    (cert : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.faceTree p w 0 k cap 36 true 0 3.1416 0 3.1416=true) (hU : D.rho<upperRadius)
    (f : D.Face) {x y : Fin D.m} (xy : x≠y) (xf : x∈f.val) (yf : y∈f.val) :
    area f upperRadius+(p:ℝ)*angleAt x f+(w:ℝ)*angleAt y f+(k:ℝ)*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D y x≤(cap:ℝ):=by
  obtain ⟨z,zf,zx,zy⟩:=face_exists_third_label f x y
  obtain ⟨r,r0,r1,total,ar,_,_,rod⟩:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.circle_data D hU f xf yf zf xy zx.symm zy.symm
  have X:=angle_domain xf;have Y:=angle_domain yf;have Z:=angle_domain zf
  have cert':=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.supported p w 0 k cap h0 le_rfl hk cert X.1 Y.1 (by linarith only [total,Z.1])
  rw [show angleAt x f+angleAt y f=Real.pi-angleAt z f by linarith only [total],Real.sin_pi_sub] at cert'
  norm_num only [Rat.cast_zero,zero_mul,mul_zero,add_zero] at cert'
  have rr : r^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ r0 r1 2
  have A:=Real.sin_nonneg_of_nonneg_of_le_pi X.1 X.2
  have B:=Real.sin_nonneg_of_nonneg_of_le_pi Y.1 Y.2
  have C:=Real.sin_nonneg_of_nonneg_of_le_pi Z.1 Z.2
  have amount:=mul_le_mul_of_nonneg_right rr (mul_nonneg (mul_nonneg A B) C)
  have edge:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right rr (mul_nonneg (Rat.cast_nonneg.mpr hk) (sq_nonneg (Real.sin (angleAt z f))))) (by norm_num : (0:ℝ)≤4)
  rw [ar, rod]
  linarith only [cert',amount,edge]

theorem side (p k cap : ℚ) (h0 : 0≤p) (hk : 0≤k)
    (cert : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.faceTree p 0 0 k cap 36 true 0 3.1416 0 3.1416=true) (hU : D.rho<upperRadius)
    (f : D.Face) {x y : Fin D.m} (xy : x≠y) (xf : x∈f.val) (yf : y∈f.val) :
    area f upperRadius+(p:ℝ)*angleAt x f+(k:ℝ)*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D y x≤(cap:ℝ):=by
  simpa only [Rat.cast_zero,zero_mul,add_zero] using side_at D p 0 k cap h0 hk cert hU f xy xf yf

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Unequal
