module

public import DiskCovering.N30.Lower.Classification.TwoFanFootprints
public import DiskCovering.N30.Lower.Classification.TwoFan.RadialCost

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_vsmul)
open DiskCovering.Geometry.Basic (length sqDist_eq vsmul)

open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification.TwoFanFootprints DiskCovering.N30.Lower.Classification.TwoFanProjection TwoFan.Prices.Radial
open DiskCovering.N30.Lower.Classification.PhysicalRim DiskCovering.Geometry.Wheel.PolarChordDistance
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem scale_identity : (Q:ℝ)*upperRadius=1 := by norm_num [Q,upperRadius,upperRadiusQ]

theorem sixth_owner (hU : D.rho<upperRadius) (i : Fin D.B) :
    (M:ℝ) + load (D.halfArc i) ≤ (Q:ℝ)*length (D.center (D.boundary.owner i)) := by
  let a:=D.halfArc i
  have ha : 0≤a := (D.halfArc_pos i).le
  have hc : a ≤ (apertureCap : ℝ) := by
    change D.halfArc i ≤ (apertureCap : ℝ)
    rw [show (apertureCap : ℝ) = 0.219806 by norm_num [apertureCap]]
    exact half_cap D hU i
  have hs : 0≤Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha
    ((D.halfArc_lt_pi_div_six i).trans_le (by linarith [Real.pi_pos])).le
  have hq : 0<(Q:ℝ) := by norm_num [Q]
  have hv : Real.sin a≤upperRadius := (D.halfArc_sine_le i).trans hU.le
  have hv₂ := pow_le_pow_left₀ hs hv 2
  have he : (Q:ℝ)^2*upperRadius^2=1 := by rw [←mul_pow,scale_identity]; norm_num
  have hr : 0≤1-((Q:ℝ)*Real.sin a)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hv₂ (sq_nonneg (Q:ℝ)),he]
  have rt : Real.sqrt (1-((Q:ℝ)*Real.sin a)^2)=
      (Q:ℝ)*Real.sqrt (upperRadius^2-(Real.sin a)^2) := by
    rw [show 1-((Q:ℝ)*Real.sin a)^2 = (Q:ℝ)^2*(upperRadius^2-(Real.sin a)^2) by
      linear_combination -he, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hq.le]
  have hpoly := radial_polynomial a ha hc hr
  rw [rt] at hpoly
  have hbase := outer_root D hU i
  have hu : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hlow := (div_le_div_iff_of_pos_right hu).mp hbase
  change Real.cos a-Real.sqrt (upperRadius^2-(Real.sin a)^2) ≤ _ at hlow
  linarith only [hpoly,mul_le_mul_of_nonneg_left hlow hq.le]

variable {B : Finset (Fin D.m)} (P : Data D.center B)

def sizeAt (i : Fin P.size) := (Q:ℝ)*length (carrier P i)
def excess (i : Fin P.size) := sizeAt D P i - L
def aperture (i : Fin P.size) := D.halfArc (owner D P i)

theorem excess_lower (hU : D.rho<upperRadius) (i : Fin P.size) :
    load (aperture D P i) ≤ excess D P i := by
  have h₁ := sixth_owner D hU (owner D P i)
  have hq : 0≤(Q:ℝ) := by norm_num [Q]
  have h₂ := mul_le_mul_of_nonneg_left (witness_radial D P i) hq
  have h₃ := mul_le_mul_of_nonneg_left hU.le hq
  rw [scale_identity] at h₃
  have hML : (M:ℝ)-1=L := by simp [M,L]; ring
  dsimp [aperture,excess,sizeAt]
  linarith only [h₁,h₂,h₃,hML]

/-- One unit leg gives a radial excess proportional to its angular deviation
from the owner's ray. All lengths in this lemma are measured in units of U. -/
private theorem radial_leg {o t θ : ℝ} (ho : 0≤o) (ht : o-1≤t)
    (hleg : o^2+t^2-2*o*t*Real.cos θ ≤ 1) :
    o*(o-1)*(1-Real.cos θ) ≤ t-(o-1) := by
  have hm := mul_le_mul_of_nonneg_left ht ho
  have h₁ := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (Real.cos_le_one θ))
  nlinarith only [hleg,sq_nonneg (t-(o-1)),h₁]

/-- This bound holds on the full signed nine-shell interval, including a reversed step. -/
private theorem angle_loss {g : ℝ} (hg : |g|≤(397/500 : ℝ)) :
    49/400*g^2 ≤ 1-Real.cos (g/2) := by
  let x:=|g|/4
  have hx : 0≤x := by dsimp [x]; positivity
  have hX : x≤1/5 := by dsimp [x]; linarith
  have hsq := pow_le_pow_left₀ hx hX 2
  have hsin : 99/100*x ≤ Real.sin x := by
    nlinarith only [Real.sin_ge_sub_cube hx,mul_le_mul_of_nonneg_left hsq hx,hx]
  have hpow := pow_le_pow_left₀ (show 0≤99/100*x by positivity) hsin 2
  have hcos := Real.cos_two_mul' x
  have hcir := Real.sin_sq_add_cos_sq x
  have hxg : x^2 = g^2 / 16 := by norm_num [x, div_pow]
  have he : Real.cos (2*x)=Real.cos (g/2) := by
    rw [show 2*x=|g/2| by simp [x,abs_div]; ring,Real.cos_abs]
  rw [he] at hcos
  nlinarith only [hpow,hcos,hcir,hxg,sq_nonneg g]

private theorem angle_pair {θ g : ℝ} (hg : |g|≤(397/500 : ℝ)) :
    49/200*g^2 ≤ (1-Real.cos θ)+(1-Real.cos (θ+g)) := by
  have hpos : 0≤Real.cos (g/2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [(abs_le.mp hg).1,Real.pi_gt_three],by linarith [(abs_le.mp hg).2,Real.pi_gt_three]⟩
  have h := Real.cos_add_cos (θ+g) θ
  rw [show (θ+g-θ)/2=g/2 by ring] at h
  nlinarith only [h,angle_loss hg,mul_le_mul_of_nonneg_right (Real.cos_le_one ((θ+g+θ)/2)) hpos]

private theorem leg_polar_bound {w c : Point} {t ψ : ℝ}
    (hw : w=polarPoint (length w) t) (hc : c=polarPoint (length c) ψ)
    {r : ℝ} (hu : r≤upperRadius) (hr : 0≤r) (hd : sqDist w c≤r^2) :
    ((Q:ℝ)*length c)^2+((Q:ℝ)*length w)^2 -
      2*((Q:ℝ)*length c)*((Q:ℝ)*length w)*Real.cos (t-ψ)≤1 := by
  have e : sqDist w c = (length w)^2+(length c)^2-2*(length w*length c*Real.cos (t-ψ)) := calc
    _ = sqDist (polarPoint (length w) t) (polarPoint (length c) ψ) := congrArg₂ sqDist hw hc
    _ = _ := by rw [sqDist_eq,sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint,
      show ψ-t=-(t-ψ) by ring,Real.cos_neg]
  have H := mul_le_mul_of_nonneg_left (hd.trans (pow_le_pow_left₀ hr hu 2)) (sq_nonneg (Q:ℝ))
  rw [←mul_pow,scale_identity] at H
  nlinarith only [H,congrArg (fun y : ℝ => (Q:ℝ)^2*y) e]

/-- The repeated support is the same unprojected owner. The two subsidies use
a single amount from its real arc, as required by the radial price. -/
theorem pair_excess (_hk : P.size=9) (hU : D.rho<upperRadius) (i : Fin P.size)
    (hpair : owner D P i=owner D P (finRotate P.size i)) :
    let j := finRotate P.size i
    let g := DiskCovering.Geometry.Basic.SignedAngle.value (carrier P i) (carrier P j)
    (49/200)*(M:ℝ)*(L:ℝ)*g^2 ≤
      excess D P i-load (aperture D P i)+(excess D P j-load (aperture D P j)) := by
  let j := finRotate P.size i
  let w := carrier P i
  let v := carrier P j
  let c := D.center (D.boundary.owner (owner D P i))
  let o := (Q:ℝ)*length c
  let g := DiskCovering.Geometry.Basic.SignedAngle.value w v
  have hq : 0<(Q:ℝ) := by norm_num [Q]
  have hM : 0<(M:ℝ) := by norm_num [M,Q]
  have hL : 0<(L:ℝ) := by norm_num [L,Q]
  have hML : (M:ℝ)-1=L := by simp [M,L]; ring
  have ha : (M:ℝ)+load (aperture D P i) ≤ o := sixth_owner D hU (owner D P i)
  have hload : 0≤load (aperture D P i) := by unfold load; positivity
  have hom : (M:ℝ)≤o := by linarith
  have ho := hM.trans_le hom
  have hci : 0<length c := (mul_pos_iff_of_pos_left hq).mp ho
  have hwi : 0<length w := by
    have hh := carrier_radius D P i
    have hsmall : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
    linarith only [hh,hU,hsmall]
  obtain ⟨φ,_,hw⟩ := DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking.exists_phase hwi
  obtain ⟨ψ,_,hc⟩ := DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking.exists_phase hci
  have hv : v=polarPoint (length v) (φ+g) := DiskCovering.Geometry.Basic.SignedAngle.second_endpoint_phase hwi hw
  have hc₁ : c=D.center (P.support i) := congrArg D.center (owner_id D P i)
  have hc₂ : c=D.center (P.support j) := by dsimp only [c]; rw [hpair,owner_id]
  have rod₁ := (carrier_rods D P i).2.2
  have rod₂ := (carrier_rods D P j).2.2
  rw [←hc₁] at rod₁
  rw [←hc₂] at rod₂
  have hstep := mul_le_mul_of_nonneg_left hU.le hq.le
  rw [scale_identity] at hstep
  have h₁ : o-1≤sizeAt D P i := by
    have h := mul_le_mul_of_nonneg_left (witness_radial D P i) hq.le
    dsimp only [sizeAt,o,c]
    linarith only [h,hstep]
  have h₂ : o-1≤sizeAt D P j := by
    have h := mul_le_mul_of_nonneg_left (witness_radial D P j) hq.le
    dsimp only [sizeAt,o,c]
    rw [hpair]
    linarith only [h,hstep]
  have hfirst := radial_leg ho.le h₁ (leg_polar_bound hw hc hU.le D.radius_nonneg rod₁)
  have hlast := radial_leg ho.le h₂ (leg_polar_bound hv hc hU.le D.radius_nonneg rod₂)
  have heq : φ+g-ψ=(φ-ψ)+g := by ring
  rw [heq] at hlast
  have hg : |g| ≤ (397 / 500 : ℝ) := by
    have bound := DiskCovering.N30.Lower.Classification.TwoFanProjection.angle_cap P hU i
    change |g| ≤ (TwoFan.Prices.cap : ℝ) at bound
    simpa only [TwoFan.Prices.cap, Rat.cast_div, Rat.cast_ofNat] using bound
  have hwgt : (M:ℝ)*(L:ℝ) ≤ o*(o-1) := mul_le_mul hom (by linarith) hL.le ho.le
  have hp := mul_le_mul_of_nonneg_left (angle_pair (θ:=φ-ψ) hg)
    (show 0≤o*(o-1) by linarith only [hwgt,mul_nonneg hM.le hL.le])
  have hm := mul_le_mul_of_nonneg_right hwgt (sq_nonneg g)
  have harr : aperture D P j=aperture D P i := congrArg D.halfArc hpair.symm
  change _ ≤ excess D P i-load (aperture D P i)+(excess D P j-load (aperture D P j))
  rw [harr]
  dsimp only [excess]
  nlinarith only [hfirst,hlast,hp,hm,ha,hML]

theorem unprojected_nodes (hk : P.size=9) (b : Fin P.size) {F : FaceTable}
    (hU : D.rho<upperRadius) (H : Marking P hk b F) :
    ∃ (z : Fin 31→Point) (φ : ℝ), (∀ i, z (TwoFan.Prices.anchorNode i) =
      polarPoint (sizeAt D P (DiskCovering.N30.Lower.Classification.TwoFanTours.index hk b i))
        (φ+Energy.Graph.Exact.CyclicAngleTransport.anglePrefix (gap P hk b) i)) ∧
      ∀ e, sqDist (z (TwoFan.Prices.rod F e).1) (z (TwoFan.Prices.rod F e).2)≤1 := by
  have step {u v : Point} (h : sqDist u v≤D.rho^2) :
      sqDist (vsmul (Q:ℝ) u) (vsmul (Q:ℝ) v) ≤ 1 := by
    rw [sqDist_vsmul]
    have H := mul_le_mul_of_nonneg_left
      (h.trans (pow_le_pow_left₀ D.radius_nonneg hU.le 2)) (sq_nonneg (Q:ℝ))
    rwa [←mul_pow,scale_identity,one_pow] at H
  obtain ⟨z,hz,hrod⟩ := node_data P hk b H (vsmul (Q:ℝ)) 1 step
  obtain ⟨φ,hφ⟩ := raw_phases P hk b hU
  refine ⟨z,φ,fun i => ?_,hrod⟩
  rw [hz i,hφ i]
  ext <;> dsimp [sizeAt,vsmul,polarPoint,raw] <;> ring

end
end DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry
