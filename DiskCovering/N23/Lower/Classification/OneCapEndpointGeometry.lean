module

public import DiskCovering.N23.Lower.Classification.B15CapMixedEndpoint
public import DiskCovering.N23.Lower.Geometry.OneCapPriceInput

@[expose] public section

/-! A genuine short cap is paid by either one of its actual base owners.
The original lifted arc is retained, including the cap tip.  Its endpoints
are at distances U and 3U from the same owner.  Both endpoint rays lie in
that owner's open half-plane, so the oriented arc telescopes without an
unproved choice of angle branch.  The actual owner's radial lower bound
then supplies the one-endpoint profile used by the analytic price.
-/
namespace DiskCovering.N23.Lower.Classification.Geometry.OneCapEndpointGeometry
open Root (U U_lt_quarter U_pos)
open DiskCovering.Geometry.Basic (dot length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.VectorAngle Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
noncomputable section

private theorem mixed_footprint_span {lo hi u v : ℝ} {p : Point}
    (hspan : hi-lo∈Set.Icc (0 : ℝ) (1/6))
    (hu : 0≤u) (hu1 : u<1) (hv : 0≤v) (hv1 : v<1)
    (hp : 0<length p) (hneU : |length p-1|≤u) (hneV : |length p-1|≤v)
    (hl : sqDist (boundaryPoint lo) p≤u^2)
    (hr : sqDist (boundaryPoint hi) p≤v^2) :
    hi-lo≤Energy.SupportCapacity.UnitCircleFootprint.share u p/2+Energy.SupportCapacity.UnitCircleFootprint.share v p/2 := by
  have hleft:=Energy.SupportCapacity.UnitCircleFootprint.covered_turn hu hu1 hp hneU
    (boundaryPoint_sqNorm lo) hl
  have hright:=Energy.SupportCapacity.UnitCircleFootprint.covered_turn hv hv1 hp hneV
    (boundaryPoint_sqNorm hi) hr
  have hdotL:=DiskCovering.Geometry.Radial.BoundaryCenterWinding.unit_near_dot_pos_swap hu hu1
    (boundaryPoint_sqNorm lo) hl
  have hdotR:=DiskCovering.Geometry.Radial.BoundaryCenterWinding.unit_near_dot_pos_swap hv hv1
    (boundaryPoint_sqNorm hi) hr
  have hself : 0<dot p p := by
    have hs:=length_sq p
    dsimp only [dot,sqNorm] at *
    nlinarith [sq_pos_of_pos hp]
  have hadd:=DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane hself hdotL hdotR
  have hspan' : hi-lo∈Set.Ioo (-(1/2 : ℝ)) (1/2) := by
    constructor <;> linarith [hspan.1,hspan.2]
  rw [DiskCovering.Geometry.Radial.BoundaryCenterWinding.turn_boundaryPoint hspan'] at hadd
  have hupper:=(abs_le.mp hright).2
  have hleft':=(abs_le.mp hleft).1
  linarith only [hadd,hleft',hupper]

private theorem triple_footprint_eq (p : Point) :
    Energy.SupportCapacity.UnitCircleFootprint.share (3*U) p/2=DiskCovering.N23.Lower.Geometry.OneCapEnvelope.profile (length p) := by
  have hc : Energy.SupportCapacity.UnitCircleFootprint.cosine (3*U) p=DiskCovering.N23.Lower.Geometry.OneCapEnvelope.argument (length p) := by
    unfold Energy.SupportCapacity.UnitCircleFootprint.cosine DiskCovering.N23.Lower.Geometry.OneCapEnvelope.argument
    ring
  rw [Energy.SupportCapacity.UnitCircleFootprint.share,Energy.SupportCapacity.UnitCircleFootprint.halfAngle,hc,DiskCovering.N23.Lower.Geometry.OneCapEnvelope.profile]
  ring

private theorem center_radius_domain {p q : Point} (hq : sqNorm q=1)
    (hnear : sqDist q p≤U^2) (hunit : length p≤1) :
    length p∈DiskCovering.N23.Lower.Geometry.OneCapEnvelope.radiusDomain := by
  have hne:=(DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.near_unit hq hnear).2
  exact ⟨by linarith [(abs_le.mp hne).1],hunit⟩

theorem one_endpoint_left {lo hi : ℝ} {p : Point}
    (hspan : hi-lo∈Set.Icc (0 : ℝ) (1/6)) (hunit : length p≤1)
    (hl : sqDist (boundaryPoint lo) p≤U^2)
    (hr : sqDist (boundaryPoint hi) p≤(3*U)^2) :
    hi-lo≤DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance (DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.footprint p) := by
  obtain ⟨hp,hne⟩:=DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.near_unit (boundaryPoint_sqNorm lo) hl
  have h3 : 3*U<1 := by linarith [U_lt_quarter]
  have hm:=mixed_footprint_span hspan U_pos.le (by linarith [U_lt_quarter])
    (mul_nonneg (by norm_num : (0 : ℝ)≤3) U_pos.le) h3 hp hne (by linarith [U_pos]) hl hr
  rw [triple_footprint_eq] at hm
  have ha:=DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.footprint_physical (boundaryPoint_sqNorm lo) hl
  have hrad:=DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.footprint_radial (boundaryPoint_sqNorm lo) hl
  have hmono:=DiskCovering.N23.Lower.Geometry.OneCapEnvelope.profile_antitone (DiskCovering.N23.Lower.Geometry.OneCapEnvelope.distance_mem ha)
    (center_radius_domain (boundaryPoint_sqNorm lo) hl hunit) hrad
  change hi-lo≤DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.footprint p/2+DiskCovering.N23.Lower.Geometry.OneCapEnvelope.profile (length p) at hm
  unfold DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance
  linarith only [hm,hmono]

theorem one_endpoint_right {lo hi : ℝ} {p : Point}
    (hspan : hi-lo∈Set.Icc (0 : ℝ) (1/6)) (hunit : length p≤1)
    (hl : sqDist (boundaryPoint lo) p≤(3*U)^2)
    (hr : sqDist (boundaryPoint hi) p≤U^2) :
    hi-lo≤DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance (DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.footprint p) := by
  obtain ⟨hp,hne⟩:=DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.near_unit (boundaryPoint_sqNorm hi) hr
  have h3 : 3*U<1 := by linarith [U_lt_quarter]
  have hm:=mixed_footprint_span hspan
    (mul_nonneg (by norm_num : (0 : ℝ)≤3) U_pos.le) h3 U_pos.le (by linarith [U_lt_quarter])
    hp (by linarith [U_pos]) hne hl hr
  rw [triple_footprint_eq] at hm
  have ha:=DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.footprint_physical (boundaryPoint_sqNorm hi) hr
  have hrad:=DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.footprint_radial (boundaryPoint_sqNorm hi) hr
  have hmono:=DiskCovering.N23.Lower.Geometry.OneCapEnvelope.profile_antitone (DiskCovering.N23.Lower.Geometry.OneCapEnvelope.distance_mem ha)
    (center_radius_domain (boundaryPoint_sqNorm hi) hr hunit) hrad
  change hi-lo≤DiskCovering.N23.Lower.Geometry.OneCapEnvelope.profile (length p)+DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.footprint p/2 at hm
  unfold DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance
  linarith only [hm,hmono]

private theorem far_anchor {p q x : Point}
    (hx : sqDist x q≤U^2) (hpq : edgeLength p q≤2*U) : sqDist x p≤(3*U)^2 := by
  have hnear : length (vsub x q)≤U:=length_le_of_sq_le U_pos.le hx
  have hedge : length (vsub q p)≤2*U := by
    rw [length_vsub_swap]
    exact hpq
  have htri:=length_vsub_triangle x q p
  have hlen : length (vsub x p)≤3*U := by linarith only [hnear,hedge,htri]
  have he : length (vsub x p)^2=sqDist x p := length_sq (vsub x p)
  nlinarith [length_nonneg (vsub x p),U_pos]

/-- The actual base edge provides the second anchor's 3U distance from
each endpoint. The same original lo/hi lift is used on both sides. -/
theorem cap_both_endpoints {lo hi : ℝ} {p q : Point}
    (hspan : hi-lo∈Set.Icc (0 : ℝ) (1/6))
    (hpunit : length p≤1) (hqunit : length q≤1)
    (hl : sqDist (boundaryPoint lo) p≤U^2)
    (hr : sqDist (boundaryPoint hi) q≤U^2)
    (hbase : edgeLength p q≤2*U) :
    hi-lo≤DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance (DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.footprint p) ∧
      hi-lo≤DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance (DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.footprint q) := by
  refine ⟨one_endpoint_left hspan hpunit hl (far_anchor hr hbase),?_⟩
  apply one_endpoint_right hspan hqunit _ hr
  apply far_anchor hl
  change length (vsub q p)≤2*U
  rw [length_vsub_swap]
  exact hbase

end
end DiskCovering.N23.Lower.Classification.Geometry.OneCapEndpointGeometry

namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

private theorem oneCap_center_le_one (i : Fin D.m) : length (D.center i)≤1 := by
  apply length_le_of_sq_le (by norm_num : (0 : ℝ)≤1)
  have h:=D.radial_wall i
  nlinarith [sq_nonneg D.rho]

/-- Either actual base owner pays all three original responsibility arcs.
The cap tip is retained; the selected owner is not replaced by a new center. -/
theorem b15_short_cap_one_endpoint_allowance (hB : D.B=15)
    {a : Fin D.B} (ha : a∈D.shortEarStarts) {o : Fin D.B}
    (ho : o=a ∨ o=advance a 2) :
    (∑ j∈window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)≤DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance (D.ownerFootprint o) := by
  let lo:=D.actualOwnerLift (a.val : ℤ)
  let hi:=D.actualOwnerLift ((a.val+3 : ℕ) : ℤ)
  have hsum : (∑ j∈window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)=hi-lo := by
    simpa only [DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq] using D.actualOwnerLift_block_sum hB a 3 (by omega)
  have hspan : hi-lo∈Set.Icc (0 : ℝ) (1/6) := by
    rw [←hsum]
    exact ⟨Finset.sum_nonneg (fun j _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) j).le),(D.short_ear_block_short hB ha).le⟩
  have hleft : sqDist (boundaryPoint lo) (D.center (D.boundary.owner a))≤U^2 := by
    rw [show boundaryPoint lo=boundaryPoint (D.boundary.turns a.castSucc) from
      D.actualOwnerLift_block_left a]
    exact D.owner_anchor_upper a
  have hright : sqDist (boundaryPoint hi)
      (D.center (D.boundary.owner (advance a 2)))≤U^2 := by
    rw [show boundaryPoint hi=D.boundary.switch (advance a 2) from
      D.actualOwnerLift_block_right hB a 3 (Or.inl rfl)]
    have h:=cell_distance_le D.covering (D.boundary.switch_cells (advance a 2)).1
    nlinarith [D.rho_lt,D.radius_nonneg,U_pos]
  have hbase : edgeLength (D.center (D.boundary.owner a))
      (D.center (D.boundary.owner (advance a 2)))≤2*U := by
    have h:=DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length D.covering (D.short_ear_base_adjacent hB ha)
    exact h.trans (by linarith [D.rho_lt])
  have hh:=DiskCovering.N23.Lower.Classification.Geometry.OneCapEndpointGeometry.cap_both_endpoints hspan
    (D.oneCap_center_le_one _) (D.oneCap_center_le_one _) hleft hright hbase
  rw [hsum]
  rcases ho with rfl | rfl
  · exact hh.1
  · exact hh.2

namespace OriginEarStar
variable (S : OriginStar D)

/-- The same actual normal root face is priced at the same actual cap
base owner.  Either endpoint is allowed without changing the arc lift. -/
theorem normal_one_cap_joint_bound (hB : D.B=15)
    {a : Fin D.B} (ha : a∈D.shortEarStarts) (f : NormalFace D S)
    (hf : D.supportOwner (normalIndex D S f.val f.property)=a ∨
      D.supportOwner (normalIndex D S f.val f.property)=advance a 2) :
    edgeTurn D S f.val-(1/8 : ℝ)*edgePhase D S f.val+
      (∑ o∈window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤27223/100000 := by
  have ht:=edgeTurn_le_edgeView D S f.val
  have hc:=normal_full_footprint_capacity D S f
  have ha':=D.ownerFootprint_physical (D.supportOwner (normalIndex D S f.val f.property))
  have hp:=DiskCovering.N23.Lower.Geometry.OneCapPriceInput.one_cap_bound ha' (edgePhase_mem D S f.val)
  have hcap:=D.b15_short_cap_one_endpoint_allowance hB ha hf
  linarith only [ht,hc,hp,hcap]

end OriginEarStar

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
