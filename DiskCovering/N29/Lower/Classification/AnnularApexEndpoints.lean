module

public import DiskCovering.N29.Lower.Classification.AnnularTriangle
public import DiskCovering.Energy.Analytic.SignedCircleTangent

@[expose] public section

/-! Exact continuous SOO capacity behind the original gate-5 squared-chord
lookup, including both the acute and obtuse possible apex endpoints. -/
namespace DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter
open Geometry.Basic (blend)
open Geometry.Circle (mirror)
open Set DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle

noncomputable def curve (d rate x : ℝ) := d^2/4*(Real.cos (x/2)/Real.sin (x/2))+rate*x
private noncomputable def derivCurve (d rate x : ℝ) := rate-d^2/(8*(Real.sin (x/2))^2)

private theorem calculus (d k x : ℝ) (sinNe : Real.sin (x/2)≠0) :
    HasDerivAt (curve d k) (derivCurve d k x) x ∧
    HasDerivAt (derivCurve d k) (d^2*Real.cos (x/2)/(8*(Real.sin (x/2))^3)) x := by
  have h : HasDerivAt (fun y : ℝ => y/2) (1/2) x := (hasDerivAt_id x).div_const 2
  have si := (Real.hasDerivAt_sin (x/2)).comp x h
  have co := (Real.hasDerivAt_cos (x/2)).comp x h
  have arg := ((co.div si sinNe).const_mul (d^2/4)).add ((hasDerivAt_id x).const_mul k)
  have sq := (si.pow 2).const_mul 8
  have first := (hasDerivAt_const x (d^2)).div sq (by simp [sinNe])
  have circle := congrArg (fun t : ℝ => d^2*t) (Real.sin_sq_add_cos_sq (x/2))
  constructor
  · convert arg using 1 <;> first | rfl | (dsimp [derivCurve,curve]; field_simp [sinNe]; nlinarith only [circle])
  · convert (hasDerivAt_const x k).sub first using 1 <;> first | rfl | (dsimp [derivCurve];field_simp [sinNe];ring)

theorem chord_convex (d k : ℝ) {lo hi : ℝ} (positive : 0<lo) (top : hi≤Real.pi) :
    ConvexOn ℝ (Icc lo hi) (curve d k) := by
  have pos {x : ℝ} (hx : x∈Icc lo hi) : 0<Real.sin (x/2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith only [positive,hx.1]) (by linarith only [hx.2,top,Real.pi_pos])
  have smooth : ContinuousOn (curve d k) (Icc lo hi) := fun x hx =>
    ((calculus d k x (pos hx).ne').1.continuousAt).continuousWithinAt
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) smooth
    (fun x hx => ((calculus d k x (pos (interior_subset hx)).ne').1).hasDerivWithinAt)
    (fun x hx => ((calculus d k x (pos (interior_subset hx)).ne').2).hasDerivWithinAt)
  intro x hx
  have span := interior_subset hx
  have co : 0≤Real.cos (x/2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [positive,span.1,Real.pi_pos],by linarith only [span.2,top]⟩
  have si := pos span
  positivity

theorem interval_max {f : ℝ→ℝ} {a b x : ℝ} (closed : x∈Icc a b) (cvx : ConvexOn ℝ (Icc a b) f) :
    f x≤max (f a) (f b) := by
  by_cases eq : a=b
  · have xa : x=a := by linarith only [closed.1,closed.2,eq]
    rw [xa];exact le_max_left _ _
  have diff : 0<b-a := sub_pos.mpr (lt_of_le_of_ne (closed.1.trans closed.2) eq)
  let t := (x-a)/(b-a)
  have tlo : 0≤t := div_nonneg (sub_nonneg.mpr closed.1) diff.le
  have thi : t≤1 := (div_le_one diff).mpr (by linarith only [closed.2])
  have blend : (1-t)*a+t*b=x := by dsimp [t];field_simp [diff.ne'];ring
  have both := cvx.2 (show a∈Icc a b from ⟨le_rfl,closed.1.trans closed.2⟩)
    (show b∈Icc a b from ⟨closed.1.trans closed.2,le_rfl⟩) (sub_nonneg.mpr thi) tlo (show (1-t)+t=1 by ring)
  simp only [smul_eq_mul,blend] at both
  linarith only [both,mul_le_mul_of_nonneg_left (le_max_left (f a) (f b)) (sub_nonneg.mpr thi),
    mul_le_mul_of_nonneg_left (le_max_right (f a) (f b)) tlo]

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

/-- The two values used by the original chord bucket. Its square-root
endpoint can be recovered from cos(asin(d/2)). -/
theorem endpoint_cap {d R β k : ℝ} (dp : 0<d) (_r0 : 0≤R) (r1 : R≤1) (br : β∈Ioo (0:ℝ) Real.pi)
    (side : d=2*R*Real.sin β) :
    let φ := Real.arcsin (d/2)
    R^2*(Real.sin (2*β)/2+Real.sin β)+k*β ≤
      max (d*(1+Real.cos φ)/2+k*φ) (d*(1-Real.cos φ)/2+k*(Real.pi-φ)) := by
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
  have h := interval_max interval (chord_convex d k φpos (by linarith only [φpos]))
  have price : curve d k β=R^2*(Real.sin (2*β)/2+Real.sin β)+k*β := by
    unfold curve;rw [half_identity _ br,Real.sin_two_mul,side];field_simp [sinβ.ne'];ring
  have range : φ∈Ioo (0:ℝ) Real.pi := ⟨φpos,by linarith only [φhalf,Real.pi_pos]⟩
  have range' : Real.pi-φ∈Ioo (0:ℝ) Real.pi := ⟨by linarith only [range.2],by linarith only [φpos]⟩
  have dpos : d≠0 := dp.ne'
  rw [price,curve,half_identity _ range,curve,half_identity _ range',Real.cos_pi_sub,Real.sin_pi_sub,sφ] at h
  convert h using 2 <;> field_simp [dpos] <;> ring

end DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter
