module

public import DiskCovering.N26.Lower.B15.Macro.Model
meta import DiskCovering.N26.Lower.B15.Macro.Model

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Exact.Kernels.AreaPrice Exact.Certificate.CompactStream DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ceil_trig :
    DiskCovering.Exact.Interval.RationalTrig.checkSinTurn Candidate.Response.cap 0 (457/1000) = true ∧
    DiskCovering.Exact.Interval.RationalTrig.checkCosTurn Candidate.Response.cap (88/100) 1 = true := by native_decide

noncomputable section
open scoped Classical

def jensenF (c x : ℝ) := Real.sin x+c*(1-Real.cos x)

theorem convex_cost (c : ℝ) (hc : 52/100≤c) : ConvexOn ℝ (Set.Icc 0 (2*Real.pi*(Candidate.Response.cap:ℝ))) (jensenF c) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := fun x => Real.cos x+c*Real.sin x)
    (f'' := fun x => -Real.sin x+c*Real.cos x)
  · unfold jensenF
    fun_prop
  · intro x _
    convert ((Real.hasDerivAt_sin x).add
      (((hasDerivAt_const x (1:ℝ)).sub (Real.hasDerivAt_cos x)).const_mul c)).hasDerivWithinAt using 1
    funext y
    simp [jensenF]
    ring
  · intro x _
    exact ((Real.hasDerivAt_cos x).add ((Real.hasDerivAt_sin x).const_mul c)).hasDerivWithinAt
  · intro x hx
    obtain ⟨hl,hu⟩ := interior_subset hx
    have hcap : 2*Real.pi*(Candidate.Response.cap:ℝ) ≤ Real.pi/2 := by
      norm_num [Candidate.Response.cap]
      linarith [Real.pi_pos]
    have sn := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hcap hu
    have cs := Real.cos_le_cos_of_nonneg_of_le_pi hl (by linarith [Real.pi_pos,hcap]) hu
    have top := (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ ceil_trig.1).2
    have bot := (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ ceil_trig.2).1
    norm_num at top bot
    have hcpos : 0≤c := by linarith
    have pc := mul_le_mul_of_nonneg_left (bot.trans cs) hcpos
    nlinarith only [sn,top,pc,hc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem face_trig :
    DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi (2/15) ⟨406736643075/10^12,1⟩=true ∧
    DiskCovering.Exact.Interval.RationalTrig50.checkSmallCosPi (2/15) ⟨0,913545457643/10^12⟩=true ∧
    DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi (2*Candidate.Response.cap) ⟨456288816604/10^12,1⟩=true ∧
    DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi (2*(1-13*Candidate.Response.cap)) ⟨123210643279/10^12,1⟩=true := by
  native_decide

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R}

theorem hg (cap : R≤workingUpper) (i : Fin D.B) :
    2*D.halfArc i∈Set.Icc 0 (2*Real.pi*(Candidate.Response.cap:ℝ)) := by
  refine ⟨by linarith [D.halfArc_pos i],?_⟩
  rw [(Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)]
  have h := (Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D) (by norm_num [Candidate.Response.cap])
    ((D.rho_lt.trans_le cap).trans_le workingUpper_le_sin_physicalCap) i
  nlinarith only [mul_lt_mul_of_pos_left h Real.pi_pos]

theorem unpriced_lower (cap : R≤workingUpper) :
    (3027482628:ℝ)/10^9 ≤ (∑ i, cross (startPin D i) (startPin D (D.boundary.next i)) / 2) := by
  have total : ∑ i, 2*D.halfArc i = 2*Real.pi := by rw [←Finset.mul_sum,D.halfArc_sum]
  have h := Energy.Analytic.CircleAnchorArea.sineArea_lower_two_pi_concave (fun i => 2*D.halfArc i)
    (cap:=2*Real.pi*(Candidate.Response.cap:ℝ)) 13
    (by norm_num [Candidate.Response.cap]; positivity)
    (by norm_num [Candidate.Response.cap]; linarith [Real.pi_pos])
    (fun i => hg cap i) total
    (by norm_num [Candidate.Response.cap]; linarith [Real.pi_pos])
    (by norm_num [Candidate.Response.cap]; linarith [Real.pi_pos])
  have a := (DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi_sound face_trig.2.2.1).1
  have b := (DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi_sound face_trig.2.2.2).1
  have ar := pin_area D
  unfold Energy.Analytic.CircleAnchorArea.area at ar
  have rem : 2*Real.pi - ((13:ℕ):ℝ)*(2*Real.pi*(Candidate.Response.cap:ℝ)) =
      Real.pi * ((2*(1-13*Candidate.Response.cap):ℚ):ℝ) := by push_cast; ring
  have turn : 2*Real.pi*(Candidate.Response.cap:ℝ) =
      Real.pi * ((2*Candidate.Response.cap:ℚ):ℝ) := by push_cast; ring
  rw [rem,turn] at h
  norm_num [Candidate.Response.cap] at a b h
  simp only [← Finset.sum_div]
  linarith only [ar,h,a,b]

/-- Lower bound with the original circle and any certified convex chord price. -/
theorem priced_lower (cap : R≤workingUpper) (hb : D.B=15) (c : ℝ) (hc : 52/100≤c) :
    (15/2)*((406736643075:ℝ)/10^12+c*(1-913545457643/10^12)) ≤
      (∑ i, cross (startPin D i) (startPin D (D.boundary.next i))/2) +
       c*(∑ i, sqDist (startPin D i) (startPin D (D.boundary.next i))/4) := by
  have hw : (∑ _ : Fin D.B, (1/15:ℝ))=1 := by norm_num [hb]
  have j := (convex_cost c hc).map_sum_le (t:=Finset.univ) (w:=fun _ : Fin D.B => (1/15:ℝ))
    (p:=fun i => 2*D.halfArc i) (fun _ _ => by norm_num) hw (fun i _ => hg cap i)
  simp only [smul_eq_mul,←Finset.mul_sum,D.halfArc_sum] at j
  have sc := (DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi_sound face_trig.1).1
  have cc := (DiskCovering.Exact.Interval.RationalTrig50.checkSmallCosPi_sound face_trig.2.1).2
  rw [show (1/15:ℝ)*(2*Real.pi)=Real.pi*((2/15:ℚ):ℝ) by push_cast; ring] at j
  norm_num at sc cc
  have chord (i : Fin D.B) : sqDist (startPin D i) (startPin D (D.boundary.next i)) =
      2*(1-Real.cos (2*D.halfArc i)) := by
    rw [startPin_next,startPin,boundaryPoint_chord_sq,Real.cos_two_mul_eq_one_sub,(Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)]
    unfold Energy.Analytic.RadialStrictVoronoiCover.arc
    rw [show Real.pi*(D.boundary.turns i.castSucc-D.boundary.turns i.succ)=
      -(Real.pi*(D.boundary.turns i.succ-D.boundary.turns i.castSucc)) by ring,Real.sin_neg]
    ring
  have ar := pin_area D
  unfold Energy.Analytic.CircleAnchorArea.area at ar
  simp_rw [chord]
  simp only [jensenF,Finset.sum_add_distrib,←Finset.mul_sum] at j
  simp only [←Finset.sum_div,←Finset.mul_sum]
  simp only [Rat.cast_div,Rat.cast_ofNat] at j
  have c0 : 0≤c := by linarith
  have ccos := mul_le_mul_of_nonneg_left cc c0
  nlinarith only [ar,j,sc,ccos]

end
end DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical
