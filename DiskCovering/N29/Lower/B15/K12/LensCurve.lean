module

public import DiskCovering.N29.Lower.B15.TwoStepEndpoint

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Lens
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open Geometry.Circle (mirror)
open Set DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
noncomputable section

private noncomputable def baseD (d rate x : ℝ) := rate-d^2/(8*(Real.sin (x/2))^2)

private theorem base_derivs (d k x : ℝ) (sinNe : Real.sin (x/2)≠0) :
    HasDerivAt (curve d k) (baseD d k x) x ∧
    HasDerivAt (baseD d k) (d^2*Real.cos (x/2)/(8*(Real.sin (x/2))^3)) x := by
  have h : HasDerivAt (fun y : ℝ => y/2) (1/2) x := (hasDerivAt_id x).div_const 2
  have si := (Real.hasDerivAt_sin (x/2)).comp x h
  have co := (Real.hasDerivAt_cos (x/2)).comp x h
  have arg := ((co.div si sinNe).const_mul (d^2/4)).add ((hasDerivAt_id x).const_mul k)
  have sq := (si.pow 2).const_mul 8
  have first := (hasDerivAt_const x (d^2)).div sq (by simp [sinNe])
  have circle := congrArg (fun t : ℝ => d^2*t) (Real.sin_sq_add_cos_sq (x/2))
  constructor
  · convert arg using 1 <;> first | rfl | (dsimp [baseD,curve]; field_simp [sinNe]; nlinarith only [circle])
  · convert (hasDerivAt_const x k).sub first using 1 <;> first | rfl | (dsimp [baseD];field_simp [sinNe];ring)


def boosted (d k J x : ℝ) := curve d k x+J*Real.sin x
private def slope (d k J x : ℝ) := baseD d k x+J*Real.cos x

private theorem derivs (d k J x : ℝ) (sinNe : Real.sin (x/2)≠0) :
    HasDerivAt (boosted d k J) (slope d k J x) x ∧
    HasDerivAt (slope d k J) (d^2*Real.cos (x/2)/(8*(Real.sin (x/2))^3)-J*Real.sin x) x := by
  obtain ⟨a,b⟩ := base_derivs d k x sinNe
  refine ⟨a.add ((Real.hasDerivAt_sin x).const_mul J), ?_⟩
  change HasDerivAt (baseD d k + fun y => J * Real.cos y) _ x
  simpa only [mul_neg,sub_eq_add_neg] using b.add ((Real.hasDerivAt_cos x).const_mul J)

theorem convex (d k J : ℝ) (nn : 0≤J) (small : 16*J≤d^2) {lo hi : ℝ} (l : 0<lo) (h : hi≤Real.pi) :
    ConvexOn ℝ (Icc lo hi) (boosted d k J) := by
  have pos {x : ℝ} (hx : x∈Icc lo hi) : 0<Real.sin (x/2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith only [l,hx.1]) (by linarith only [hx.2,h,Real.pi_pos])
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (fun x hx =>
    ((derivs d k J x (pos hx).ne').1.continuousAt).continuousWithinAt)
    (fun x hx=>((derivs d k J x (pos (interior_subset hx)).ne').1).hasDerivWithinAt)
    (fun x hx=>((derivs d k J x (pos (interior_subset hx)).ne').2).hasDerivWithinAt)
  intro x hx
  have span := interior_subset hx
  have cs : 0≤Real.cos (x/2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [l,span.1,Real.pi_pos],by linarith only [span.2,h]⟩
  have sn := pos span
  have fourth : (Real.sin (x/2))^4 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ sn.le (Real.sin_le_one _) 4
  have coefficient := (mul_le_mul_of_nonneg_left fourth (show 0≤16*J by positivity)).trans (by simpa using small)
  have times := mul_le_mul_of_nonneg_right coefficient cs
  apply sub_nonneg.mpr
  apply (le_div_iff₀ (by positivity : 0<8*(Real.sin (x/2))^3)).mpr
  have twice : Real.sin x=2*Real.sin (x/2)*Real.cos (x/2) := by
    convert Real.sin_two_mul (x/2) using 2; ring
  rw [twice]; nlinarith only [times]

private theorem half_identity (x : ℝ) (range : x∈Ioo (0:ℝ) Real.pi) (d : ℝ) :
    d^2/4*(Real.cos (x/2)/Real.sin (x/2))=d^2*(1+Real.cos x)/(4*Real.sin x) := by
  let h := x/2
  have sinH : 0<Real.sin h := Real.sin_pos_of_pos_of_lt_pi (by dsimp [h];linarith only [range.1]) (by dsimp [h];linarith only [range.2,Real.pi_pos])
  have sinX := Real.sin_pos_of_pos_of_lt_pi range.1 range.2
  have si : Real.sin x=2*Real.sin h*Real.cos h := by rw [← Real.sin_two_mul,show 2*h=x by dsimp [h];ring]
  have co : Real.cos x=2*(Real.cos h)^2-1 := by rw [← Real.cos_two_mul,show 2*h=x by dsimp [h];ring]
  change d^2/4*(Real.cos h/Real.sin h)=_
  field_simp [sinH.ne',sinX.ne']
  rw [si,co];ring

theorem endpoint {d R β : ℝ} (dp : 0<d) (_r0 : 0≤R) (r1 : R≤1) (br : β∈Ioo (0:ℝ) Real.pi)
    (side : d=2*R*Real.sin β) (k J : ℝ) (nn : 0≤J) (small : 16*J≤d^2) :
    R^2*(Real.sin (2*β)/2+Real.sin β)+k*β+J*Real.sin β≤apexCap d k+J*(d/2) := by
  let φ := Real.arcsin (d/2)
  have sinβ := Real.sin_pos_of_pos_of_lt_pi br.1 br.2
  have dsmall : d/2≤Real.sin β := by nlinarith only [side,mul_le_mul_of_nonneg_right r1 sinβ.le]
  have unit := dsmall.trans (Real.sin_le_one _)
  have sφ : Real.sin φ=d/2 := Real.sin_arcsin (by linarith only [dp]) unit
  have φpos : 0<φ := by
    by_contra fail
    have nz : φ=0 := le_antisymm (le_of_not_gt fail) (by dsimp [φ];simpa using Real.arcsin_le_arcsin (show 0≤d/2 by linarith))
    rw [nz,Real.sin_zero] at sφ;linarith only [dp,sφ]
  have φhalf : φ≤Real.pi/2 := Real.arcsin_le_pi_div_two _
  have lower {x : ℝ} (xr : x∈Ioo (0:ℝ) Real.pi) (ds : d/2≤Real.sin x) : φ≤x := by
    by_cases hh : x≤Real.pi/2
    · have h := Real.arcsin_le_arcsin ds
      rwa [Real.arcsin_sin (by linarith only [xr.1,Real.pi_pos]) hh] at h
    · exact φhalf.trans (le_of_not_ge hh)
  have left := lower br dsmall
  have mirror : Real.pi-β∈Ioo (0:ℝ) Real.pi := ⟨by linarith only [br.2],by linarith only [br.1]⟩
  have right := lower mirror (by rwa [Real.sin_pi_sub])
  have interval : β∈Icc φ (Real.pi-φ) := ⟨left,by linarith only [right]⟩
  have h := interval_max interval (convex d k J nn small φpos (by linarith only [φpos]))
  have price : curve d k β=R^2*(Real.sin (2*β)/2+Real.sin β)+k*β := by
    unfold curve;rw [half_identity _ br,Real.sin_two_mul,side];field_simp [sinβ.ne'];ring
  have range : φ∈Ioo (0:ℝ) Real.pi := ⟨φpos,by linarith only [φhalf,Real.pi_pos]⟩
  have range' : Real.pi-φ∈Ioo (0:ℝ) Real.pi := ⟨by linarith only [range.2],by linarith only [φpos]⟩
  have dpos : d≠0 := dp.ne'
  unfold boosted at h
  rw [price,curve,half_identity _ range,curve,half_identity _ range',Real.cos_pi_sub,Real.sin_pi_sub,sφ] at h
  unfold apexCap
  rw [←max_add_add_right]
  convert h using 2 <;> field_simp [dpos] <;> ring

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Lens
