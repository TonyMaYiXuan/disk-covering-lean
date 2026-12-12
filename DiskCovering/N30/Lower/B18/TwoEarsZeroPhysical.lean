module

public import DiskCovering.N30.Lower.B18.TwoEarsZeroRay

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq length_vsub_swap vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.Basic.VectorAngle
open DiskCovering.N30.Lower.B18.TwoEars.Endpoints
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def radius (i : Fin D.B):=length (D.center (O D i))/upperRadius

theorem band (hU : D.rho<upperRadius) (i : Fin D.B) :
    ∃k : Fin 8,(low k:ℝ)≤radius D i ∧ radius D i≤(high k:ℝ) ∧ (allowance k:ℝ)≤value D i:=by
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have qi : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)=1/upperRadius:=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ]
  have e : radius D i=(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*length (D.center (O D i)):=by rw [radius,qi];ring
  have bound : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤radius D i:=by
    rw [radius,le_div_iff₀ ur,qi]
    have ar : (1/upperRadius-1)*upperRadius=1-upperRadius:=by field_simp [ur.ne']
    rw [ar]
    exact (sub_le_sub_left hU.le 1).trans (boundary_center_far D.covering (D.boundary.owner_boundary i))
  have norm : length (D.center (O D i))≤1:=(sq_le_sq₀ (length_nonneg _) (by norm_num)).mp (by
    rw [length_sq];nlinarith only [D.radial_wall (O D i),sq_nonneg D.rho])
  have rad5 : radius D i≤5:=by
    rw [radius,div_le_iff₀ ur]
    exact norm.trans (by norm_num [upperRadius,upperRadiusQ])
  obtain ⟨k,l,u⟩:=DiskCovering.N30.Lower.B18.TwoEars.Endpoints.range bound rad5
  have square:=pow_le_pow_left₀ (show 0≤radius D i from div_nonneg (length_nonneg _) ur.le) u 2
  rw [e,mul_pow,length_sq] at square
  have fee:=DiskCovering.N30.Lower.B18.TwoEars.Endpoints.antitone thresholds square
  rw [←Rat.cast_pow,DiskCovering.N30.Lower.B18.TwoEars.Endpoints.embed] at fee
  exact ⟨k,l,u,fee⟩

theorem ray (hU : D.rho<upperRadius) (i j : Fin D.B) (t : ℝ) (eq : t=angle (D.center (O D i)) (D.center (O D j)))
    (det : cross (D.center (O D i)) (D.center (O D j))≠0)
    (width : 0.064≤t ∧ t≤0.5654) (small : radius D i≤3.76)
    (rod : length (vsub (D.center (O D j)) (D.center (O D i)))≤2*upperRadius) :
    let a:=D.center (O D i)
    let b:=D.center (O D j)
    1.19+9.5*t≤|cross a b|/(2*upperRadius^2)+1.25*eta D i j+(length (vsub b a)/upperRadius)^2/3+value D j:=by
  let c:=D.center (O D i)
  let b:=D.center (O D j)
  obtain ⟨k,xl,xu,_⟩:=band D hU i
  obtain ⟨s,yl,_,paidY⟩:=band D hU j
  have lowF (k : Fin 8) : floorR≤low k:=by fin_cases k <;> norm_num [floorR,low,Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  have sm : radius D i≤(large k:ℝ):=by rw [large,Rat.cast_min,Rat.cast_ofScientific];exact le_min xu small
  obtain ⟨S,X,Y,leg⟩:=located_angles c b det (eq ▸ width.2)
    ((Rat.cast_le.mpr (lowF k)).trans xl) ((Rat.cast_le.mpr (lowF s)).trans yl) rod
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have low : (floorR:ℝ)≤length c/upperRadius:=(Rat.cast_le.mpr (lowF k)).trans xl
  have hc : 0<length c:=(mul_pos (by norm_num [floorR] : 0<(floorR:ℝ)) ur).trans_le ((le_div_iff₀ ur).mp low)
  have hs:=Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤angle c b/2 by linarith only [(angle_mem_Icc c b).1])
    (by linarith only [(angle_mem_Icc c b).2,Real.pi_pos])
  have dist:=Classification.EightRim.chord (q:=b) hc
  rw [length_vsub_swap c b] at dist
  have poly:=pow_le_pow_left₀ (mul_nonneg (add_nonneg (length_nonneg _) (length_nonneg _)) hs) dist 2
  have quad:=mul_nonneg (sq_nonneg (length c-length b)) (sq_nonneg (Real.sin (angle c b/2)))
  have chord : 4*S.x*S.y*(Real.sin (angle c b/2))^2≤S.rod^2:=by
    rw [X,Y,leg]
    rw [div_pow]
    calc
      _=(4*length c*length b*(Real.sin (angle c b/2))^2)/upperRadius^2:=by ring
      _≤_:=div_le_div_of_nonneg_right (by nlinarith only [poly,quad]) (sq_nonneg _)
  have report:=paid S k s (X.symm ▸ xl) (X.symm ▸ sm) (Y.symm ▸ yl) (eq ▸ width.1) chord
  rw [leg,←eq] at report
  dsimp only [eta] at *
  linarith only [report,paidY]

end
end DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero
