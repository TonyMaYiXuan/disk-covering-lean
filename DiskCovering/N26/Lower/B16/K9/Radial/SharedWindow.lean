module

public import DiskCovering.N26.Lower.B16.K9.Radial.Ledger
public import DiskCovering.Geometry.Circle.CommonLens

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.N26.Lower.Residual (edge)
open DiskCovering.Geometry.Basic (dot length length_sq length_vsub_swap length_vsub_triangle sqDist_eq sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Residual.Star DiskCovering.N26.Lower.Residual.Star.Envelope DiskCovering.N26.Lower.Residual.Star.Radical DiskCovering.N26.Lower.Residual.Star.RepeatArc DiskCovering.Exact.Interval DiskCovering.N26.Lower.Residual.ShellTurns
open DiskCovering.Geometry.Basic.VectorAngle Energy.SupportCapacity.AngleIncrement DiskCovering.Geometry.Basic.AngleIncrement Energy.Analytic.RadialEndpointCapacity DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

def intervalGap (o t : Bounds) : ℚ := max 0 (max (o.lo-t.hi) (t.lo-o.hi))

/-- The two distinct SSO witnesses lie in the same lens of their shared
owner and shared shell vertex. The squared gap left for them controls their
relative direction. -/
def jointWindow (o t : Bounds) : ℚ :=
  min (radiusCap (o.lo/2))
    (radiusCap (o.lo-1) + arccosUp (1-(4-(intervalGap o t)^2)/(2*(o.lo-1)^2))/2)

private theorem gap_lower {o t : Bounds} {O T : ℝ} (ho : Contains o O) (ht : Contains t T) :
    0≤(intervalGap o t:ℝ) ∧ (intervalGap o t:ℝ)≤|O-T| := by
  simp only [intervalGap,Rat.cast_max,Rat.cast_zero,Rat.cast_sub]
  refine ⟨le_max_left _ _,max_le (abs_nonneg _) (max_le ?_ ?_)⟩
  · exact (sub_le_sub ho.1 ht.2).trans (le_abs_self _)
  · exact (sub_le_sub ht.1 ho.2).trans (by simpa only [abs_sub_comm T O] using le_abs_self (T-O))

private theorem gap_length {o t : Bounds} {O S : Point} (ho : Contains o (length O/workingUpper))
    (ht : Contains t (length S/workingUpper)) : workingUpper*(intervalGap o t:ℝ) ≤ length (vsub O S) := by
  have d := (gap_lower ho ht).2
  have absEq : |length O/workingUpper-length S/workingUpper|=|length O-length S|/workingUpper := by
    rw [←sub_div,abs_div,abs_of_pos workingUpper_pos]
  rw [absEq] at d
  have y := (le_div_iff₀ workingUpper_pos).mp d
  have h := length_vsub_triangle O S (0,0)
  have h' := length_vsub_triangle S O (0,0)
  rw [length_vsub_zero,length_vsub_zero] at h h'
  rw [length_vsub_swap S O] at h'
  have a : |length O-length S|≤length (vsub O S) := abs_le.mpr ⟨by linarith only [h'],by linarith only [h]⟩
  simpa only [mul_comm workingUpper] using y.trans a

private theorem center_low {lo : ℚ} {o w : Point}
    (ho : workingUpper*(lo:ℝ)≤length o) (hw : sqDist w o≤workingUpper^2) :
    workingUpper*((lo:ℝ)-1)≤length w := by
  have h := length_vsub_triangle o w (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap o w] at h
  have bound := length_le_radius_of_sqDist_le workingUpper_pos.le hw
  linarith only [h,bound,ho]

private theorem shell_end {lo : ℚ} (p : 2<lo) {w x : Point}
    (hw : workingUpper*((lo:ℝ)-1)≤length w) (rod : sqDist x w≤workingUpper^2) :
    angle w x≤(radiusCap (lo-1):ℝ) := by
  have ll : (2:ℝ)<lo := by exact_mod_cast p
  have wfar : workingUpper<length w := lt_of_lt_of_le (by nlinarith only [mul_pos workingUpper_pos (sub_pos.mpr ll)]) hw
  have ratio : workingUpper/length w≤1/((lo:ℝ)-1) :=
    (div_le_div_iff₀ (workingUpper_pos.trans wfar) (by linarith)).mpr (by linarith only [hw])
  exact (rod_angle_cap workingUpper_pos.le wfar rod).trans
    ((Real.arcsin_le_arcsin ratio).trans (by simpa only [Rat.cast_sub,Rat.cast_one] using
      (radiusCap_sound (r:=lo-1) (by linarith only [p]))))

private theorem witness_gap {o t : Bounds} {O S w v : Point} (p : 2<o.lo)
    (ho : Contains o (length O/workingUpper)) (ht : Contains t (length S/workingUpper))
    (wo : sqDist w O≤workingUpper^2) (ws : sqDist w S≤workingUpper^2)
    (vo : sqDist v O≤workingUpper^2) (vs : sqDist v S≤workingUpper^2) :
    angle w v≤(arccosUp (1-(4-(intervalGap o t)^2)/(2*(o.lo-1)^2)):ℝ) := by
  let a := (o.lo:ℝ)-1
  let d : ℝ := intervalGap o t
  have lo : (2:ℝ)<o.lo := by exact_mod_cast p
  have ap : 0<a := by dsimp [a]; linarith
  have dp : 0≤d := (gap_lower ho ht).1
  have own : workingUpper*(o.lo:ℝ)≤length O := by
    simpa only [mul_comm] using (le_div_iff₀ workingUpper_pos).mp ho.1
  have wlow := center_low own wo
  have vlow := center_low own vo
  change workingUpper*a≤length w at wlow
  change workingUpper*a≤length v at vlow
  have base := mul_pos workingUpper_pos ap
  have wp := base.trans_le wlow
  have vp := base.trans_le vlow
  have q := DiskCovering.Geometry.Circle.CommonLens.joint_sq wo ws vo vs
  have ds := mul_self_le_mul_self (mul_nonneg workingUpper_pos.le dp) (gap_length ho ht)
  have dx : length (vsub O S)^2=sqDist O S := length_sq _
  have edge : sqDist w v≤workingUpper^2*(4-d^2) := by nlinarith only [q,ds,dx]
  have pos : 0≤4-d^2 := by
    by_contra! neg
    have nn : 0≤sqDist w v := by change 0≤(w.1-v.1)^2+(w.2-v.2)^2; positivity
    exact nn.not_gt (edge.trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_pos workingUpper_pos) neg))
  have prod := mul_le_mul wlow vlow base.le wp.le
  have gap : 1-(4-d^2)/(2*a^2) ≤ dot w v/(length w*length v) := by
    apply (le_div_iff₀ (mul_pos wp vp)).mpr
    have hzero : 0<2*a^2 := by positivity
    field_simp [ne_of_gt hzero,ap.ne']
    have control := mul_le_mul_of_nonneg_left prod pos
    have diff := mul_le_mul_of_nonneg_left edge (sq_nonneg a)
    rw [sqDist_eq,←length_sq,←length_sq] at diff
    nlinarith only [control,diff,mul_nonneg (sq_nonneg a) (sq_nonneg (length w-length v))]
  unfold angle
  apply arccosUp_sound
  simpa only [Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,a,d] using gap

variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

def twoSteps (i : Fin C.cycle.length) : ℝ :=
  signedIncrement (site C ((finRotate _).symm i)) (site C i)+
  signedIncrement (site C i) (site C (finRotate _ i))

/-- The lifted increments along both true support faces telescope in the
common owner's radius-two disk. -/
theorem window_actual (o : Fin D.B) (i : Fin C.cycle.length)
    (left : ownerLabel C ((finRotate _).symm i)=o) (right : ownerLabel C i=o)
    {box t : Bounds} (bl : 2<box.lo) (ho : Contains box (ownerRadius (D:=D) o))
    (ht : Contains t (shellRadius C i)) :
    twoSteps C i/2≤(jointWindow box t:ℝ) := by
  let O := D.center (D.boundary.owner o)
  let S := site C i
  let prev := (finRotate C.cycle.length).symm i
  let A := site C prev
  let B := site C (finRotate _ i)
  let w := witness C prev
  let v := witness C i
  have hp := three_rods C prev false
  have hq := three_rods C prev true
  have hr := three_rods C i false
  have hs := three_rods C i true
  simp only [shellSlot,Bool.false_eq_true,ite_false,ite_true,prev,Equiv.apply_symm_apply,left,right] at hp hq hr hs
  have wo : sqDist w O≤workingUpper^2 := sqDist_swap _ _ ▸ hp.2
  have vo : sqDist v O≤workingUpper^2 := sqDist_swap _ _ ▸ hr.2
  have ws : sqDist w S≤workingUpper^2 := sqDist_swap _ _ ▸ hq.1
  have vs : sqDist v S≤workingUpper^2 := sqDist_swap _ _ ▸ hr.1
  have locO : Contains box (length O/workingUpper) := by simpa only [ownerRadius,scaled_length,O] using ho
  have locS : Contains t (length S/workingUpper) := by simpa only [shellRadius,site,scaled_length,S] using ht
  have lower : workingUpper*(box.lo:ℝ)≤length O := by
    simpa only [mul_comm] using (le_div_iff₀ workingUpper_pos).mp locO.1
  have low : (2:ℝ)<box.lo := by exact_mod_cast bl
  have far : 2*workingUpper<length O := by nlinarith only [lower,mul_pos workingUpper_pos (sub_pos.mpr low)]
  have rad : (2*workingUpper)^2<sqNorm O := by
    rw [←length_sq]; nlinarith only [mul_self_lt_mul_self (by positivity : 0≤2*workingUpper) far]
  have grant (x : Point) (h : sqDist x O≤workingUpper^2) : sqDist x O≤(2*workingUpper)^2 := by nlinarith only [h,sq_nonneg workingUpper]
  have a : sqDist A O≤(2*workingUpper)^2 := marked_rods C prev left false
  have b : sqDist B O≤(2*workingUpper)^2 := marked_rods C i right true
  have s : sqDist S O≤(2*workingUpper)^2 := marked_rods C i right false
  have wlow := center_low lower wo
  have vlow := center_low lower vo
  have pos := mul_pos workingUpper_pos (show 0<(box.lo:ℝ)-1 by linarith)
  have wp := pos.trans_le wlow
  have vp := pos.trans_le vlow
  have pair : twoSteps C i=signedIncrement A w+signedIncrement w v+signedIncrement v B := by
    change signedIncrement A S+signedIncrement S B=_
    rw [signedIncrement_common_disk rad a s,signedIncrement_common_disk rad s b,
      signedIncrement_common_disk rad a (grant _ wo),signedIncrement_common_disk rad (grant _ wo) (grant _ vo),
      signedIncrement_common_disk rad (grant _ vo) b]; ring
  have direct : twoSteps C i≤2*Real.arcsin (2*workingUpper/length O) := by
    change signedIncrement A S+signedIncrement S B≤_
    rw [signedIncrement_common_disk rad a s,signedIncrement_common_disk rad s b]
    have op := (show 0<2*workingUpper by positivity).trans far
    have l := rod_angle_cap (by positivity : 0≤2*workingUpper) far a
    have r := rod_angle_cap (by positivity : 0≤2*workingUpper) far b
    rw [←abs_signedIncrement op (shell_positive C prev)] at l
    rw [←abs_signedIncrement op (shell_positive C _)] at r
    change |signedIncrement O A|≤_ at l
    change |signedIncrement O B|≤_ at r
    simp only [signedIncrement] at l r
    linarith only [(abs_le.mp l).1,(abs_le.mp r).2]
  have reciprocal : 2*workingUpper/length O≤1/((box.lo:ℝ)/2) :=
    (div_le_div_iff₀ (by linarith only [far,workingUpper_pos]) (by linarith only [low])).mpr (by
      rw [one_mul,show 2*workingUpper*((box.lo:ℝ)/2)=workingUpper*(box.lo:ℝ) by ring]
      exact lower)
  have cone := (Real.arcsin_le_arcsin reciprocal).trans (by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using radiusCap_sound (r:=box.lo/2) (by linarith only [bl]))
  have leftCone := shell_end bl wlow hp.1
  have rightCone := shell_end bl vlow hs.1
  have mid := witness_gap bl locO locS wo ws vo vs
  have aa : signedIncrement A w≤angle A w := signedIncrement_le_angle (shell_positive C prev) wp
  rw [angle_symm A w] at aa
  have ab : signedIncrement w v≤angle w v := signedIncrement_le_angle wp vp
  have ac : signedIncrement v B≤angle v B :=
    signedIncrement_le_angle vp (shell_positive C (finRotate _ i))
  change angle w A≤_ at leftCone
  change angle v B≤_ at rightCone
  simp only [jointWindow,Rat.cast_min,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
  exact le_min (by linarith only [direct,cone]) (by linarith only [aa,ab,ac,mid,leftCone,rightCone,pair])

end
end DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
