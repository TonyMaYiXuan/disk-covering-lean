module

public import DiskCovering.N23.Lower.Geometry.EarCurvature
public import DiskCovering.Energy.SupportCapacity.SupportCapacityThirdTangent

@[expose] public section

/-! Joint capacity for a true outer-cap endpoint and its normal root
face. The extra angle is exactly half of the shared D profile. Its full
physical-domain concavity comes from the existing radius-below-one-third
theorem; the E term uses the N23 curvature proof, never the old 17 r² gate.
Only the same physical owner footprint a enters the three summands.
-/
namespace DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope
open Root (U U_lt_quarter U_lt_third U_pos boundarySineHi boundarySineLo boundary_sine_check gapCap gapCap_lt_twelfth gapCap_pos upperRadiusQ)

open Energy.SupportCapacity
noncomputable section

def value (eta a : ℝ) : ℝ :=
  pricedEnvelope .E U eta a+a/2+basicCapacity .D U a/2

def first (eta a : ℝ) : ℝ :=
  envelopeFirst .E U eta a+1/2+basicFirst .D U a/2

def second (eta a : ℝ) : ℝ :=
  envelopeSecond .E U eta a+basicSecond .D U a/2

theorem supplement_eq (a : ℝ) :
    basicCapacity .D U a/2=Real.arcsin ((radialT U a)⁻¹)/(2*Real.pi) := by
  unfold basicCapacity profile
  simp only [Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,Nat.cast_zero,Nat.cast_one,sub_zero,one_div]
  field_simp [Real.pi_ne_zero]

theorem value_eq (eta a : ℝ) :
    value eta a=pricedEnvelope .E U eta a+a/2+
      Real.arcsin ((radialT U a)⁻¹)/(2*Real.pi) := by
  rw [value,supplement_eq]

private theorem D_admissible : Energy.SupportCapacity.ThirdRadius.Admissible .D := by
  simp [Energy.SupportCapacity.ThirdRadius.Admissible]

theorem hasDerivAt_value {eta a : ℝ}
    (heta : eta∈Set.Icc (0 : ℝ) (3/10)) (ha : a∈Set.Ico 0 (maxArc U)) :
    HasDerivAt (value eta) (first eta a) a := by
  have hE:=DiskCovering.N23.Lower.Geometry.EarCurvature.hasDerivAt_pricedEnvelope .E ha heta
  have hD:=Energy.SupportCapacity.ThirdRadius.hasDerivAt_capacity D_admissible U_pos U_lt_third ha
  convert (hE.add ((hasDerivAt_id a).div_const 2)).add (hD.div_const 2) using 1 <;>
    rfl

theorem hasDerivAt_first {eta a : ℝ}
    (heta : eta∈Set.Icc (0 : ℝ) (3/10)) (ha : a∈Set.Ico 0 (maxArc U)) :
    HasDerivAt (first eta) (second eta a) a := by
  have hE:=DiskCovering.N23.Lower.Geometry.EarCurvature.hasDerivAt_envelopeFirst .E ha heta
  have hD:=Energy.SupportCapacity.ThirdRadius.hasDerivAt_first D_admissible U_pos U_lt_third ha
  convert (hE.add (hasDerivAt_const a (1/2 : ℝ))).add (hD.div_const 2) using 1 <;>
    first | rfl | (dsimp only [first,second];ring)

theorem second_neg {eta a : ℝ}
    (heta : eta∈Set.Icc (0 : ℝ) (3/10)) (ha : a∈Set.Ioo 0 (maxArc U)) :
    second eta a<0 := by
  have hE:=DiskCovering.N23.Lower.Geometry.EarCurvature.envelopeSecond_neg .E ha heta
  have hD:=Energy.SupportCapacity.ThirdRadius.second_neg D_admissible U_pos U_lt_third ha
  unfold second
  linarith only [hE,hD]

theorem continuousOn_value {eta : ℝ} (heta : 0≤eta) :
    ContinuousOn (value eta) (physicalDomain U) := by
  exact ((DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_continuousOn .E heta).add
    (continuous_id.continuousOn.div_const 2)).add
    ((Energy.SupportCapacity.ThirdRadius.continuousOn_capacity D_admissible U_pos U_lt_third).div_const 2)

/-- The actual joint envelope is concave through both closed endpoints. -/
theorem concaveOn_value {eta : ℝ} (heta : eta∈Set.Icc (0 : ℝ) (3/10)) :
    ConcaveOn ℝ (physicalDomain U) (value eta) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (continuousOn_value heta.1)
    (fun a ha=>(hasDerivAt_value heta (by
      have hi : a∈Set.Ioo 0 (maxArc U):=by simpa only [physicalDomain,interior_Icc] using ha
      exact ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt)
    (fun a ha=>(hasDerivAt_first heta (by
      have hi : a∈Set.Ioo 0 (maxArc U):=by simpa only [physicalDomain,interior_Icc] using ha
      exact ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt)
  intro a ha
  apply (second_neg heta ?_).le
  simpa only [physicalDomain,interior_Icc] using ha

theorem value_le_tangent {eta a₀ a : ℝ}
    (heta : eta∈Set.Icc (0 : ℝ) (3/10))
    (ha₀ : a₀∈Set.Ico 0 (maxArc U)) (ha : a∈physicalDomain U) :
    value eta a≤value eta a₀+first eta a₀*(a-a₀) := by
  have hE:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_le_tangent .E heta ha₀ ha
  have hD:=Energy.SupportCapacity.ThirdRadius.le_tangent D_admissible U_pos U_lt_third ha₀ ha
  unfold value first
  nlinarith only [hE,hD]

theorem maximum {eta a u : ℝ} (heta : eta∈Set.Icc (0 : ℝ) (3/10))
    (ha : a∈physicalDomain U) (hu : u∈Set.Icc (0 : ℝ) (1/2)) :
    E U a u-eta*u+a/2+Real.arcsin ((radialT U a)⁻¹)/(2*Real.pi)≤value eta a := by
  have h:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E ha heta hu
  change E U a u-eta*u ≤ pricedEnvelope .E U eta a at h
  rw [value_eq]
  linarith only [h]

/-- This global physical endpoint bound is closed by the original exact
sine gate, so the final endpoint price has no extra arc-cap premise. -/
theorem maxArc_le_gapCap : maxArc U≤(gapCap : ℝ) := by
  have hs:=Exact.Interval.RationalTrig.sinTurnBounds_sound (gapCap/2) boundarySineLo boundarySineHi
    boundary_sine_check
  have he : 2*Real.pi*((gapCap/2 : ℚ) : ℝ)=Real.pi*(gapCap : ℝ) := by
    push_cast
    ring
  have hsin : U<Real.sin (Real.pi*(gapCap : ℝ)) := by
    have hlow : U<(boundarySineLo : ℝ):=by norm_num [U,upperRadiusQ,boundarySineLo]
    exact hlow.trans_le (by simpa only [he] using hs.1)
  have ha : Real.arcsin U<Real.pi*(gapCap : ℝ) :=
    (Real.arcsin_lt_iff_lt_sin
      (show U∈Set.Icc (-1 : ℝ) 1 from
        ⟨by linarith [U_pos],by linarith [U_lt_quarter]⟩)
      (show Real.pi*(gapCap : ℝ)∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from
        ⟨by nlinarith [gapCap_pos,Real.pi_pos],
         by nlinarith [gapCap_lt_twelfth,Real.pi_pos]⟩)).2 hsin
  exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)

end
end DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope
