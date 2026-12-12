module

public import DiskCovering.N23.Lower.Geometry.EarCurvature
public import DiskCovering.Energy.Analytic.TriangleCapacityRadial
public import DiskCovering.Energy.Analytic.ArccosConcavity
public import DiskCovering.Energy.Analytic.ConcaveSupportCertificate
public import DiskCovering.Geometry.Circle.CircleDiskCapacity

@[expose] public section

/-! The exact seven-owner radial footprint Ω(a). Its argument uses the
same owner's original radial lower bound. The whole physical arc domain,
including its right endpoint, is retained in both supporting tangents. -/
namespace DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope
open Root (U U_lt_quarter U_pos upperRadiusQ)
open Energy.SupportCapacity DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

def value (a : ℝ) : ℝ := Real.arccos ((radialT U a-1)/8)/Real.pi

def first (a : ℝ) : ℝ :=
  -(radialFirst U a/8)*(Real.sqrt (1-((radialT U a-1)/8)^2))⁻¹/Real.pi

theorem argument_mem {a : ℝ} (ha : a∈physicalDomain U) :
    (radialT U a-1)/8∈Set.Ioo (0 : ℝ) 1 := by
  have h:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  constructor <;> linarith only [h.2.1,h.2.2.1]

theorem concaveOn_value : ConcaveOn ℝ (physicalDomain U) value := by
  have harg:=Energy.Analytic.TriangleCapacity.Radial.argument_convexOn (shift:=1) (scale:=8)
    U_pos DiskCovering.N23.Lower.Geometry.EarCurvature.upper_le_two_sevenths (by norm_num : (0 : ℝ)<8)
  have hc:=Energy.Analytic.ArccosConcavity.comp_convex harg (fun a ha=>
    ⟨(argument_mem ha).1.le,(argument_mem ha).2.le⟩)
  refine ⟨hc.1,?_⟩
  intro x hx y hy c d hc0 hd0 hcd
  have h:=div_le_div_of_nonneg_right (hc.2 hx hy hc0 hd0 hcd) Real.pi_pos.le
  simpa only [value,Energy.Analytic.TriangleCapacity.Radial.argument,smul_eq_mul,add_div,mul_div_assoc] using h

theorem hasDerivAt_value {a : ℝ} (ha : a∈Set.Ico (0 : ℝ) (maxArc U)) :
    HasDerivAt value (first a) a := by
  have ht:=hasDerivAt_radialT U_pos.ne' (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)
  have harg:=argument_mem ⟨ha.1,ha.2.le⟩
  have h:=((Real.hasDerivAt_arccos (by linarith only [harg.1])
    (ne_of_lt harg.2)).comp a ((ht.sub_const 1).div_const 8)).div_const Real.pi
  convert h using 1 <;> try rfl
  unfold first
  ring

theorem le_tangent {t a : ℝ} (ht : t∈Set.Ico (0 : ℝ) (maxArc U))
    (ha : a∈physicalDomain U) : value a≤value t+first t*(a-t) :=
  Energy.Analytic.ConcaveSupportCertificate.le_tangent concaveOn_value ⟨ht.1,ht.2.le⟩ ha (hasDerivAt_value ht)

theorem radial_lower_tangent {t a : ℝ} (ht : t∈Set.Ico (0 : ℝ) (maxArc U))
    (ha : a∈physicalDomain U) :
    radialT U t+radialFirst U t*(a-t)≤radialT U a := by
  have hc:=(Energy.Analytic.TriangleCapacity.Radial.radial_convexOn U_pos DiskCovering.N23.Lower.Geometry.EarCurvature.upper_le_two_sevenths).neg
  have h:=Energy.Analytic.ConcaveSupportCertificate.le_tangent hc ⟨ht.1,ht.2.le⟩ ha
    ((hasDerivAt_radialT U_pos.ne' (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ht)).neg)
  change -radialT U a ≤ -radialT U t + (-radialFirst U t)*(a-t) at h
  linarith only [h]

/-- A radius-4U disk with the original witness radial lower bound has
angular width at most Ω(a). The proof is an exact factored quadratic and
does not replace the radial witness by an independent point. -/
theorem width_four_le {a w : ℝ} (ha : a∈physicalDomain U)
    (hw : U*(radialT U a-1)≤w) : DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 (4*U) w≤value a := by
  let l:=radialT U a-1
  have hT:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  have hl0 : 0<l := by dsimp only [l];linarith only [hT.2.2.1]
  have hl3 : l<3 := by dsimp only [l];linarith only [hT.2.1]
  have hl9 : l^2<9 := by nlinarith only [hl0,hl3]
  have hw0 : 0<w := (mul_pos U_pos hl0).trans_le hw
  have hU8 : (1 : ℝ)<8*U := by norm_num [U,upperRadiusQ]
  have hlinear : 0≤4*w+4*U*l-l := by
    have hh:=mul_pos (sub_pos.mpr hU8) hl0
    change U*l≤w at hw
    nlinarith only [hw,hh]
  have hbase : 0≤4+16*U-U*l^2 := by
    have hh:=mul_lt_mul_of_pos_left hl9 U_pos
    nlinarith only [hh,U_pos]
  have hp:=mul_nonneg (sub_nonneg.mpr hw) hlinear
  have hq:=mul_nonneg (show 0≤1-4*U by linarith only [U_lt_quarter]) hbase
  have hid : (w-U*l)*(4*w+4*U*l-l)+(1-4*U)*(4+16*U-U*l^2)=
      4*(w^2+1-(4*U)^2)-w*l := by ring
  have hcos : l/8≤(w^2+1-(4*U)^2)/(2*w) := by
    apply (le_div_iff₀ (show 0<2*w by positivity)).mpr
    nlinarith only [hp,hq,hid]
  have h:=div_le_div_of_nonneg_right (Real.arccos_le_arccos hcos) Real.pi_pos.le
  simpa only [DiskCovering.Geometry.Circle.CircleDiskCapacity.width,value,l,one_pow,mul_one] using h

end
end DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope
