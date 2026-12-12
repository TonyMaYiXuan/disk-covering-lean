module

public import DiskCovering.N30.Lower.B17.OneDeep.ElevenStar
public import DiskCovering.N30.Lower.Classification.EighteenEar.Separation
public import DiskCovering.Geometry.Wheel.RelativeLiftAngle
public import DiskCovering.Energy.Analytic.RadialEndpointCapacity
public import DiskCovering.N30.Lower.Classification.TwoFanSupportAngles

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.Eleven
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length vsmul)
open DiskCovering.Geometry.Radial (length_vsmul_nonneg sqDist_swap)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.N30.Lower.Classification Classification.PhysicalRim Classification.TwoFanFootprints
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi Energy.Analytic.TriangleCapacity Energy.Analytic.RadialEndpointCapacity
open scoped BigOperators Classical
noncomputable section

/-- Concentric endpoint price in radians. Both inputs retain their original site labels. -/
def endpointFee (o t : ℝ) : ℝ :=
  if (o-1)^2≤t^2-1 then Real.arcsin (1/t) else Real.arccos (cosine (o-1) t)

private theorem cosine_mono {u v t : ℝ} (ut : 0<u) (tt : 0<t) (uv : u≤v)
    (side : t^2-1≤u^2) : cosine u t≤cosine v t := by
  have vt:=ut.trans_le uv
  have factor : 0≤u*v-t^2+1 := by nlinarith only [side,mul_le_mul_of_nonneg_left uv ut.le]
  have non:=mul_nonneg (sub_nonneg.mpr uv) factor
  unfold cosine
  apply (div_le_div_iff₀ (show 0<2*t*u by positivity) (show 0<2*t*v by positivity)).mpr
  nlinarith only [mul_nonneg (show 0≤2*t by positivity) non]

private theorem fee_one {o : ℝ} {S W : Point} (far : 1<o-1) (shell : 1<length S)
    (wall : o-1≤length W) (rod : sqDist W S≤1^2) :
    DiskCovering.Geometry.Basic.VectorAngle.angle S W≤endpointFee o (length S) := by
  let t:=length S
  have ht : 0<t:=by linarith only [shell]
  have hw : 0<length W:=by linarith only [wall,far]
  unfold endpointFee
  split_ifs with side
  · exact rod_angle_cap (by norm_num) shell rod
  · have hi:=cosine_rod (by norm_num : (0:ℝ)<1) hw ht (by rwa [sqDist_swap] : sqDist S W≤1^2)
    simp only [div_one] at hi
    have h:=cosine_mono (t:=t) (by linarith only [far]) ht wall (le_of_not_ge side)
    rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm]
    exact Real.arccos_le_arccos (h.trans hi)

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

def rad (i : Fin P.size) : ℝ := length (scaledSite M.diagram (P.vertex i))
def outer (i : Fin P.size) : ℝ := length (scaledSite M.diagram (P.support i))

theorem rim_angle_fee (i : Fin P.size) :
    DiskCovering.Geometry.Basic.VectorAngle.angle (M.diagram.center (P.vertex i)) (M.diagram.center (P.vertex (finRotate P.size i)))≤endpointFee (outer M P i) (rad M P i)+
      endpointFee (outer M P i) (rad M P (finRotate P.size i)) := by
  let D:=M.diagram
  let g:=upperRadius⁻¹
  have gp : 0<g:=inv_pos.mpr u_pos
  let W:=vsmul g (carrier P i)
  let o:=outer M P i
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have scale : g*upperRadius=1:=inv_mul_cancel₀ u_pos.ne'
  have ofar : 1<o-1 := by
    dsimp only [o,outer]
    rw [scaled_length]
    have h:=boundary_center_far D.covering (P.support_outer i)
    have bound : 2<length (D.center (P.support i))/upperRadius := (lt_div_iff₀ u_pos).mpr (by
      have a : upperRadius<1/3:=by norm_num [upperRadius,upperRadiusQ]
      linarith only [h,hU,a])
    linarith only [bound]
  have wall : o-1≤length W:=by
    have h:=witness_radial D P i
    rw [owner_id] at h
    change length (vsmul g (D.center (P.support i)))-1≤length (vsmul g (carrier P i))
    rw [length_vsmul_nonneg g _ gp.le,length_vsmul_nonneg g _ gp.le]
    nlinarith only [scale,mul_le_mul_of_nonneg_left h gp.le,mul_le_mul_of_nonneg_left hU.le gp.le]
  have legs:=carrier_rods D P i
  have cap:=pow_le_pow_left₀ D.radius_nonneg hU.le 2
  have leg (k : Fin P.size) (hr : sqDist (carrier P i) (D.center (P.vertex k))≤D.rho^2) :
      DiskCovering.Geometry.Basic.VectorAngle.angle (scaledSite D (P.vertex k)) W≤endpointFee o (rad M P k) := by
    have low:=shell_lower M P k
    have A1 : 1<A:=by norm_num [A,upperRadius,upperRadiusQ]
    apply fee_one ofar (A1.trans_le low) wall
    change sqDist (vsmul g _) (vsmul g _)≤1^2
    rw [sqDist_scale]
    calc _ ≤ g^2*upperRadius^2 := mul_le_mul_of_nonneg_left (hr.trans cap) (sq_nonneg _)
         _ = _ := by rw [←mul_pow,scale]
  let j:=finRotate P.size i
  have lo (k : Fin P.size) : 0<length (D.center (P.vertex k)) := by
    have h:=shell_lower M P k
    rw [scaled_length] at h
    have a : 0<A := by norm_num [A,upperRadius,upperRadiusQ]
    exact (div_pos_iff_of_pos_right u_pos).mp (a.trans_le h)
  have geom:=Classification.EighteenEar.triangle (scaledSite D (P.vertex i)) W (scaledSite D (P.vertex j))
  rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm W (scaledSite D (P.vertex j))] at geom
  have same : DiskCovering.Geometry.Basic.VectorAngle.angle (scaledSite D (P.vertex i)) (scaledSite D (P.vertex j))=
      DiskCovering.Geometry.Basic.VectorAngle.angle (D.center (P.vertex i)) (D.center (P.vertex j)) :=
    DiskCovering.Geometry.Wheel.RelativeLiftAngle.angle_smul gp gp (lo i) (lo j)
  rw [same] at geom
  exact geom.trans (add_le_add (leg i legs.1) (leg j legs.2.1))

theorem rim_fee (i : Fin P.size) :
    Classification.TwoFanSupportAngles.turn P i≤endpointFee (outer M P i) (rad M P i)+
      endpointFee (outer M P i) (rad M P (finRotate P.size i)) := by
  have start:=le_abs_self (Classification.TwoFanSupportAngles.turn P i)
  rw [Classification.TwoFanSupportAngles.turn,DiskCovering.Geometry.Basic.SignedAngle.abs_value] at start
  exact start.trans (rim_angle_fee M P i)

theorem rim_total (hw : (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1) :
    2*Real.pi≤∑ i,(endpointFee (outer M P i) (rad M P i)+
      endpointFee (outer M P i) (rad M P (finRotate P.size i))) := by
  rw [←Classification.TwoFanSupportAngles.total P (M.diagram.rho_lt.trans radius_lt_upperRadius) hw]
  exact Finset.sum_le_sum fun i _=>rim_fee M P i

end
end DiskCovering.N30.Lower.B17.OneDeep.Eleven
