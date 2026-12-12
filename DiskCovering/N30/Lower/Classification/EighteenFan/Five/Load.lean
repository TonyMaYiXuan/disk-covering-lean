module

public import DiskCovering.N30.Lower.Classification.EighteenEar.Footprint
public import DiskCovering.N30.Lower.Classification.EighteenFan.Angles

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Five
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open TwoFan.Prices.Radial DiskCovering.N30.Lower.Classification.TwoFanRadialGeometry DiskCovering.N30.Lower.Classification.TwoFanFootprints DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators
def poly {α : Type*} [Field α] (x : α) :=
  8.22*x^2+51.5*x^4+540*x^6+6950*x^8+100000*x^10
def deriv {α : Type*} [Field α] (x : α) :=
  16.44*x+206*x^3+3240*x^5+55600*x^7+1000000*x^9

theorem tan_le {v a : ℝ} (hv : 0≤v) (ha : 0≤a) : poly v+deriv v*(a-v)≤poly a := by
  have E : poly a-poly v-deriv v*(a-v)=(a-v)^2*
      (8.22+51.5*(a^2+2*a*v+3*v^2)+540*(a^4+2*a^3*v+3*a^2*v^2+4*a*v^3+5*v^4)+
       6950*(a^6+2*a^5*v+3*a^4*v^2+4*a^3*v^3+5*a^2*v^4+6*a*v^5+7*v^6)+
       100000*(a^8+2*a^7*v+3*a^6*v^2+4*a^5*v^3+5*a^4*v^4+6*a^3*v^5+7*a^2*v^6+8*a*v^7+9*v^8)):=by unfold poly deriv;ring
  exact sub_nonneg.mp (by rw [show poly a-(poly v+deriv v*(a-v))=poly a-poly v-deriv v*(a-v) by ring,E];positivity)

def intercept10 {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] (k μ v : α) :=
  k*(poly v-v*deriv v)+min 0 (k*deriv v-μ)*0.219806

theorem support (k μ v a : ℝ) (hk : 0≤k) (hv : 0≤v) (ha : 0≤a) (hA : a≤0.219806) :
    μ*a+intercept10 k μ v≤k*poly a := by
  have h:=mul_le_mul_of_nonneg_left (tan_le hv ha) hk
  unfold intercept10
  rcases le_total 0 (k*deriv v-μ) with hp|hn
  · rw [min_eq_left hp];nlinarith only [h,mul_nonneg hp ha]
  · rw [min_eq_right hn];nlinarith only [h,mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hA)]

theorem radial_lower {a : ℝ} (ha : 0≤a) (hA : a≤0.219806) :
    poly a≤DiskCovering.N30.Lower.Classification.EighteenEar.radial a-(M:ℝ) := by
  let q:=(Q:ℝ)
  let p:=1-q*a^2/2-poly a
  have q0 : 0≤q:=by norm_num [q,Q]
  have sma : 0≤a-a^3/6:=by nlinarith only [ha,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hA 2) ha]
  have sin2:=pow_le_pow_left₀ sma (Real.sin_ge_sub_cube ha) 2
  have bound : a^2-a^4/3≤(Real.sin a)^2:=by nlinarith only [sin2,sq_nonneg (a^3)]
  have cap (k : ℕ) := pow_le_pow_left₀ ha hA k
  have p0 : 0≤p:=by
    dsimp [p,poly,q,Q]
    push_cast
    nlinarith only [cap 2,cap 4,cap 6,cap 8,cap 10]
  have square : 0≤p^2-1+q^2*(a^2-a^4/3):=by
    dsimp [p,poly,q,Q]
    push_cast
    ring_nf; positivity
  have radical : Real.sqrt (1-(q*Real.sin a)^2)≤p:=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨p0,?_⟩
    nlinarith only [square,mul_le_mul_of_nonneg_left bound (sq_nonneg q)]
  have co:=mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=a)) q0
  change poly a≤q*Real.cos a-Real.sqrt (1-(q*Real.sin a)^2)-(M:ℝ)
  have eqM : (M:ℝ)=q-1:=by simp [q,M]
  dsimp only [p] at radical
  linarith only [radical,co,eqM]

theorem actual {n : ℕ} {r : ℝ} (D : RadialStrictVoronoiCover n r) {B : Finset (Fin D.m)}
    (P : Data D.center B) (hU : D.rho<upperRadius) (i : Fin P.size) :
    poly (aperture D P i)≤excess D P i := by
  have h:=radial_lower (D.halfArc_pos (owner D P i)).le (half_cap D hU _)
  have rt:=DiskCovering.N30.Lower.Classification.EighteenEar.physical_radius D hU (owner D P i)
  have q0 : 0≤(Q:ℝ):=by norm_num [Q]
  have rod:=mul_le_mul_of_nonneg_left (witness_radial D P i) q0
  have rad:=mul_le_mul_of_nonneg_left hU.le q0
  rw [scale_identity] at rad
  have const : (M:ℝ)-1=L:=by simp [M,L];ring
  dsimp only [aperture,excess,sizeAt]
  linarith only [rt,h,rod,rad,const]

end DiskCovering.N30.Lower.Classification.EighteenFan.Five
