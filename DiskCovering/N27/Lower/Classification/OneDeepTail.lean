module

public import DiskCovering.N27.Lower.Classification.OneDeepGeometry
public import DiskCovering.N27.Lower.Classification.SupportPrices

@[expose] public section

/-!
The continuous owner-tail adapter, in the original unit-disk scale.
The source one-deep prices check shell radii only up to 1-U.  Actual owner
blocks permit larger shell radii.  This file proves that their endpoint
angle term and every declared concentric-circle term decrease throughout
that tail.  OneDeepGeometry proves that their actual star-circle footprint
is empty there.  No finite two-dimensional price certificate is asserted.
-/
namespace DiskCovering.N27.Classification.OneDeepTail

open OneDeepGeometry
open scoped BigOperators
noncomputable section

def circleCos (r t : ℝ) : ℝ := (r^2+t^2-upperRadius^2)/(2*r*t)

/-- Arccos already returns zero beyond an empty external circle footprint.
The physical binding below is stated directly as an actual angle bound. -/
def circleHalfCapacity (r t : ℝ) : ℝ := Real.arccos (circleCos r t)

def endpointCapacity (v t : ℝ) : ℝ :=
  if v^2 ≤ t^2-upperRadius^2 then Real.arcsin (upperRadius/t)
  else circleHalfCapacity v t

theorem circleHalfCapacity_symm (r t : ℝ) :
    circleHalfCapacity r t = circleHalfCapacity t r := by
  unfold circleHalfCapacity circleCos
  rw [show r^2+t^2-upperRadius^2 = t^2+r^2-upperRadius^2 by ring,
    show 2*r*t = 2*t*r by ring]

theorem circleCos_mono {r a b : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hab : a ≤ b) (hpeak : r^2-upperRadius^2 ≤ a^2) :
    circleCos r a ≤ circleCos r b := by
  have hb : 0 < b := ha.trans_le hab
  have habSq : a^2 ≤ a*b := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hab)]
  have hprod := mul_nonneg (sub_nonneg.mpr hab)
    (sub_nonneg.mpr (hpeak.trans habSq))
  have hscaled := mul_nonneg (show 0 ≤ 2*r by positivity) hprod
  unfold circleCos
  apply (div_le_div_iff₀ (by positivity : 0 < 2*r*a)
    (by positivity : 0 < 2*r*b)).2
  nlinarith only [hscaled]

theorem circleHalfCapacity_antitone {r a b : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hab : a ≤ b) (hpeak : r^2-upperRadius^2 ≤ a^2) :
    circleHalfCapacity r b ≤ circleHalfCapacity r a :=
  Real.antitone_arccos (circleCos_mono hr ha hab hpeak)

/-- Directly bound a real covered point on a real concentric circle. -/
theorem circleCos_le_of_disk {p c : Point} {r : ℝ} (hr : 0 < r)
    (hc : 0 < length c) (hp : sqNorm p = r^2)
    (hdist : sqDist p c ≤ upperRadius^2) :
    circleCos r (length c) ≤ Real.cos (VectorAngle.angle c p) := by
  have hplen : length p = r := by nlinarith [length_sq p,length_nonneg p]
  have hgram := VectorAngle.gram c p
  rw [hplen] at hgram
  have hd : sqDist p c = r^2+(length c)^2-2*dot c p := by
    rw [sqDist_eq,hp,← length_sq c,dot_comm p c]
  unfold circleCos
  apply (div_le_iff₀ (by positivity : 0 < 2*r*length c)).2
  nlinarith [hd,hgram]

theorem circleHalfCapacity_of_disk {p c : Point} {r : ℝ} (hr : 0 < r)
    (hc : 0 < length c) (hp : sqNorm p = r^2)
    (hdist : sqDist p c ≤ upperRadius^2) :
    VectorAngle.angle c p ≤ circleHalfCapacity r (length c) := by
  have h := Real.antitone_arccos (circleCos_le_of_disk hr hc hp hdist)
  rw [Real.arccos_cos (VectorAngle.angle_mem_Icc c p).1
    (VectorAngle.angle_mem_Icc c p).2] at h
  exact h

theorem radial_arcsin_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.arcsin (upperRadius/b) ≤ Real.arcsin (upperRadius/a) := by
  apply Real.arcsin_le_arcsin
  exact (div_le_div_iff₀ (ha.trans_le hab) ha).2
    (mul_le_mul_of_nonneg_left hab upperRadius_pos.le)

/-- Exact agreement of the two endpoint branches.  The proof uses the
unit-circle identity at their common point, not a continuity assumption. -/
theorem endpoint_junction {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (hsq : t^2 = v^2+upperRadius^2) :
    circleHalfCapacity v t = Real.arcsin (upperRadius/t) := by
  have hvne := ne_of_gt hv
  have htne := ne_of_gt ht
  have hquot0 : 0 ≤ upperRadius/t := div_nonneg upperRadius_pos.le ht.le
  have hquot1 : upperRadius/t ≤ 1 := by
    apply (div_le_iff₀ ht).2
    nlinarith [upperRadius_pos,sq_nonneg v]
  have hnorm : (upperRadius/t)^2+(v/t)^2 = 1 := by
    field_simp [htne]
    nlinarith [hsq]
  have hcircle := Real.sin_sq_add_cos_sq (Real.arcsin (upperRadius/t))
  rw [Real.sin_arcsin (by linarith : -1 ≤ upperRadius/t) hquot1] at hcircle
  have hcos0 := Real.cos_arcsin_nonneg (upperRadius/t)
  have hcos : Real.cos (Real.arcsin (upperRadius/t)) = v/t := by
    nlinarith [div_pos hv ht]
  have hparam : circleCos v t = v/t := by
    calc
      _ = (2*v^2)/(2*v*t) := by
        unfold circleCos
        congr 1
        nlinarith [hsq]
      _ = _ := by field_simp [hvne,htne]
  unfold circleHalfCapacity
  rw [hparam,← hcos]
  exact Real.arccos_cos (Real.arcsin_nonneg.mpr hquot0)
    ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos]))

/-- Both branches of the actual endpoint envelope decrease for t ≥ v.
The mixed branch is joined at sqrt(v²+U²), retaining the common endpoint. -/
theorem endpointCapacity_antitone {v a b : ℝ} (hv : 0 < v)
    (hva : v ≤ a) (hab : a ≤ b) :
    endpointCapacity v b ≤ endpointCapacity v a := by
  have ha : 0 < a := hv.trans_le hva
  have hb : 0 < b := ha.trans_le hab
  have hvasq : v^2 ≤ a^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hva) (add_nonneg hv.le ha.le)]
  have habsq : a^2 ≤ b^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha.le hb.le)]
  by_cases hA : v^2 ≤ a^2-upperRadius^2
  · have hB : v^2 ≤ b^2-upperRadius^2 := by linarith
    rw [endpointCapacity,ite_eq_left hB,endpointCapacity,ite_eq_left hA]
    exact radial_arcsin_antitone ha hab
  · by_cases hB : v^2 ≤ b^2-upperRadius^2
    · rw [endpointCapacity,ite_eq_left hB,endpointCapacity,ite_eq_right hA]
      let t := Real.sqrt (v^2+upperRadius^2)
      have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
      have htSq : t^2 = v^2+upperRadius^2 := Real.sq_sqrt (by positivity)
      have hat : a ≤ t := by nlinarith
      have htb : t ≤ b := by nlinarith
      calc
        _ ≤ Real.arcsin (upperRadius/t) := radial_arcsin_antitone ht htb
        _ = circleHalfCapacity v t := (endpoint_junction hv ht htSq).symm
        _ ≤ _ := circleHalfCapacity_antitone hv ha hat (by nlinarith [sq_nonneg upperRadius])
    · rw [endpointCapacity,ite_eq_right hB,endpointCapacity,ite_eq_right hA]
      exact circleHalfCapacity_antitone hv ha hab (by nlinarith [sq_nonneg upperRadius])

/-- The endpoint envelope bounds the actual angle at an original
face witness.  Only the real witness distance and its true radial lower
bound enter this theorem. -/
theorem endpointCapacity_of_disk {p w : Point} {v : ℝ}
    (hv : 0 < v) (hp : upperRadius < length p) (hw : v ≤ length w)
    (hdist : sqDist p w ≤ upperRadius^2) :
    VectorAngle.angle w p ≤ endpointCapacity v (length p) := by
  have hp0 : 0 < length p := upperRadius_pos.trans hp
  have hw0 : 0 < length w := hv.trans_le hw
  by_cases hbranch : v^2 ≤ (length p)^2-upperRadius^2
  · rw [endpointCapacity,ite_eq_left hbranch]
    have h := SupportPrices.angle_le_arcsin_of_disk upperRadius_pos.le hp
      (by rw [SupportPrices.sqDist_swap]; exact hdist)
    simpa only [VectorAngle.angle_symm p w] using h
  · rw [endpointCapacity,ite_eq_right hbranch]
    have hmono := circleCos_mono hp0 hv hw (le_of_lt (lt_of_not_ge hbranch))
    have hactual := circleCos_le_of_disk hp0 hw0 (length_sq p).symm hdist
    have h := Real.antitone_arccos (hmono.trans hactual)
    rw [Real.arccos_cos (VectorAngle.angle_mem_Icc w p).1
      (VectorAngle.angle_mem_Icc w p).2] at h
    change VectorAngle.angle w p ≤ circleHalfCapacity (length p) v at h
    simpa only [circleHalfCapacity_symm (length p) v] using h

/-- This one rational inequality covers every test-circle radius used in
the four source price tables: their largest scaled radius is 17/5. -/
theorem paper_test_radius_peak {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ (17/5)*upperRadius) :
    r^2-upperRadius^2 < tailRadius^2 := by
  have hbound : ((17/5)*upperRadius)^2-upperRadius^2 < tailRadius^2 := by
    norm_num [tailRadius,upperRadius,upperRadiusQ]
  have hsq : r^2 ≤ ((17/5)*upperRadius)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr)
      (show 0 ≤ (17/5)*upperRadius+r by linarith [upperRadius_pos,hr0])]
  linarith

theorem circleHalfCapacity_tail {r t : ℝ} (hr0 : 0 < r)
    (hr : r ≤ (17/5)*upperRadius) (ht : tailRadius ≤ t) :
    circleHalfCapacity r t ≤ circleHalfCapacity r tailRadius :=
  circleHalfCapacity_antitone hr0 (by
    norm_num [tailRadius,upperRadius,upperRadiusQ]) ht (paper_test_radius_peak hr0 hr).le

theorem endpointCapacity_tail {o t : ℝ}
    (ho : o ∈ Set.Icc tailRadius 1) (ht : tailRadius ≤ t) :
    endpointCapacity (o-upperRadius) t ≤ endpointCapacity (o-upperRadius) tailRadius := by
  apply endpointCapacity_antitone
  · have h := ho.1
    dsimp [tailRadius] at h
    linarith [upperRadius_lt_quarter]
  · have h := ho.2
    dsimp [tailRadius]
    linarith
  · exact ht

/-- All same-center concentric-circle charges extend together.  Their
weights remain the original nonnegative coefficients. -/
theorem concentric_price_tail {ι : Type*} (s : Finset ι) (r w : ι → ℝ) {t : ℝ}
    (hr0 : ∀ i ∈ s, 0 < r i) (hr : ∀ i ∈ s, r i ≤ (17/5)*upperRadius)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : tailRadius ≤ t) :
    (∑ i ∈ s, w i*circleHalfCapacity (r i) t) ≤
      ∑ i ∈ s, w i*circleHalfCapacity (r i) tailRadius := by
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
    (circleHalfCapacity_tail (hr0 i hi) (hr i hi) ht) (hw i hi))

end
end DiskCovering.N27.Classification.OneDeepTail

namespace DiskCovering.N27.Classification.ActualCompetitor

open OneDeepGeometry OneDeepTail
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem supportEndpoint_angle_le (i : Fin C.boundaryCycleOfBlock.length) :
    VectorAngle.angle (C.cycleSupportWitness i)
      (C.centers (C.boundaryCycleOfBlock.vertex i)) ≤
      endpointCapacity (C.ownerRadial (C.cycleSupportOwner i)-upperRadius)
        (length (C.centers (C.boundaryCycleOfBlock.vertex i))) := by
  have howner := (C.ownerRadial_mem (C.cycleSupportOwner i)).1
  have hshell := (C.blockBoundary_interface (C.boundaryCycleOfBlock.edge_mem i)).1
  have hfar := C.interfaceShell_radial_lower hshell
  apply endpointCapacity_of_disk
  · linarith [upperRadius_lt_quarter]
  · linarith [C.below_upper,upperRadius_lt_quarter]
  · exact C.cycleSupportWitness_radial_lower i
  · have h := (C.cycleSupport_three_rods i).1
    rw [SupportPrices.sqDist_swap]
    have hrad : C.coveringRadius^2 ≤ upperRadius^2 := by
      nlinarith [C.radius_nonneg,C.below_upper,upperRadius_pos]
    exact h.trans hrad

theorem supportEndpoint_second_angle_le (i : Fin C.boundaryCycleOfBlock.length) :
    VectorAngle.angle (C.cycleSupportWitness i)
      (C.centers (C.boundaryCycleOfBlock.vertex
        (finRotate C.boundaryCycleOfBlock.length i))) ≤
      endpointCapacity (C.ownerRadial (C.cycleSupportOwner i)-upperRadius)
        (length (C.centers (C.boundaryCycleOfBlock.vertex
          (finRotate C.boundaryCycleOfBlock.length i)))) := by
  have howner := (C.ownerRadial_mem (C.cycleSupportOwner i)).1
  have hshell := (C.blockBoundary_interface (C.boundaryCycleOfBlock.edge_mem i)).2
  have hfar := C.interfaceShell_radial_lower hshell
  apply endpointCapacity_of_disk
  · linarith [upperRadius_lt_quarter]
  · linarith [C.below_upper,upperRadius_lt_quarter]
  · exact C.cycleSupportWitness_radial_lower i
  · have h := (C.cycleSupport_three_rods i).2.1
    rw [SupportPrices.sqDist_swap]
    have hrad : C.coveringRadius^2 ≤ upperRadius^2 := by
      nlinarith [C.radius_nonneg,C.below_upper,upperRadius_pos]
    exact h.trans hrad

/-- The same actual owner radius controls the entire tail of each
supported endpoint; no radial-owner identification is made. -/
theorem supportEndpoint_tail (i : Fin C.boundaryCycleOfBlock.length)
    (ht : tailRadius ≤ length (C.centers (C.boundaryCycleOfBlock.vertex i))) :
    VectorAngle.angle (C.cycleSupportWitness i)
      (C.centers (C.boundaryCycleOfBlock.vertex i)) ≤
      endpointCapacity (C.ownerRadial (C.cycleSupportOwner i)-upperRadius) tailRadius :=
  (C.supportEndpoint_angle_le i).trans
    (endpointCapacity_tail (C.ownerRadial_mem (C.cycleSupportOwner i)) ht)

theorem supportEndpoint_second_tail (i : Fin C.boundaryCycleOfBlock.length)
    (ht : tailRadius ≤ length (C.centers (C.boundaryCycleOfBlock.vertex
      (finRotate C.boundaryCycleOfBlock.length i)))) :
    VectorAngle.angle (C.cycleSupportWitness i)
      (C.centers (C.boundaryCycleOfBlock.vertex
        (finRotate C.boundaryCycleOfBlock.length i))) ≤
      endpointCapacity (C.ownerRadial (C.cycleSupportOwner i)-upperRadius) tailRadius :=
  (C.supportEndpoint_second_angle_le i).trans
    (endpointCapacity_tail (C.ownerRadial_mem (C.cycleSupportOwner i)) ht)

end




end DiskCovering.N27.Classification.ActualCompetitor
