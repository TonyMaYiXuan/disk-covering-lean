module

public import DiskCovering.Energy.SupportCapacity.UnitCircleFootprint
public import DiskCovering.N23.Lower.Geometry.EarCurvature

@[expose] public section

/-! A cap retains the full circle footprint of each of its two endpoint
owners.  The footprint, radial root, and OO base angle use the same actual
center.  The two unit endpoints are joined in one genuine open half-plane,
so their lifted arc telescopes before an unoriented angle bound is used.
No independent cap width or independent radial variable is introduced. -/
namespace DiskCovering.N23.Lower.Geometry.CapEndpointGeometry
open Root (U U_lt_half U_pos)
open DiskCovering.Geometry.Basic (dot dot_le_length_mul length length_le_of_sq_le length_nonneg length_sq sqDist_eq sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.VectorAngle Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators
noncomputable section

def footprint (p : Point) : ℝ:=Energy.SupportCapacity.UnitCircleFootprint.share U p

/-- A single real unit-circle witness supplies both nonzero center and
the radial interval required by the full-footprint theorems. -/
theorem near_unit {p q : Point} (hq : sqNorm q=1)
    (hcover : sqDist q p≤U^2) :
    0<length p ∧ |length p-1|≤U := by
  have hqL : length q=1:=by simp only [length,hq,Real.sqrt_one]
  have hd:=dot_le_length_mul q p
  rw [hqL,one_mul] at hd
  have hs : (length p-1)^2≤U^2 := by
    rw [sqDist_eq,hq,←length_sq p] at hcover
    nlinarith only [hcover,hd]
  have hne : |length p-1|≤U := by
    nlinarith [sq_abs (length p-1),abs_nonneg (length p-1),U_pos]
  have hab:=abs_le.mp hne
  exact ⟨by linarith [hab.1,U_lt_half],hne⟩

theorem footprint_physical {p q : Point} (hq : sqNorm q=1)
    (hcover : sqDist q p≤U^2) : footprint p∈physicalDomain U := by
  obtain ⟨hp,hne⟩:=near_unit hq hcover
  exact Energy.SupportCapacity.UnitCircleFootprint.physical U_pos.le (by linarith [U_lt_half]) hp hne

theorem footprint_radial {p q : Point} (hq : sqNorm q=1)
    (hcover : sqDist q p≤U^2) : U*radialT U (footprint p)≤length p := by
  obtain ⟨hp,hne⟩:=near_unit hq hcover
  exact Energy.SupportCapacity.UnitCircleFootprint.radial_lower U_pos (by linarith [U_lt_half]) hp hne

theorem footprint_covered_turn {p q : Point} (hq : sqNorm q=1)
    (hcover : sqDist q p≤U^2) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn p q|≤footprint p/2 := by
  obtain ⟨hp,hne⟩:=near_unit hq hcover
  exact Energy.SupportCapacity.UnitCircleFootprint.covered_turn U_pos.le (by linarith [U_lt_half])
    hp hne hq hcover

private theorem axis_near_owner {w p o : Point}
    (hwp : 1≤dot w p) (hw : length w≤2) (hpo : sqDist p o≤U^2) :
    0<dot w o := by
  have hdist : length (vsub p o)≤U:=length_le_of_sq_le U_pos.le hpo
  have hd:=dot_le_length_mul w (vsub p o)
  have hm:=mul_le_mul hw hdist (length_nonneg _) (by norm_num : (0 : ℝ)≤2)
  have he : dot w (vsub p o)=dot w p-dot w o := by
    dsimp [dot,vsub]
    ring
  rw [he] at hd
  linarith [U_lt_half]

private theorem unit_sum_axis {p q : Point} (hp : sqNorm p=1)
    (hq : sqNorm q=1) (hd : 0≤dot p q) :
    let w : Point:=(p.1+q.1,p.2+q.2)
    1≤dot w p ∧ 1≤dot w q ∧ length w≤2 := by
  dsimp only
  have hpp : dot (p.1+q.1,p.2+q.2) p=sqNorm p+dot p q := by
    dsimp [dot,sqNorm]
    ring
  have hqq : dot (p.1+q.1,p.2+q.2) q=sqNorm q+dot p q := by
    dsimp [dot,sqNorm]
    ring
  have he : sqNorm (p.1+q.1,p.2+q.2)=sqNorm p+sqNorm q+2*dot p q := by
    dsimp [dot,sqNorm]
    ring
  have hb:=dot_le_length_mul p q
  have hpL : length p=1:=by simp only [length,hp,Real.sqrt_one]
  have hqL : length q=1:=by simp only [length,hq,Real.sqrt_one]
  rw [hpL,hqL] at hb
  refine ⟨by rw [hpp,hp];linarith,by rw [hqq,hq];linarith,?_⟩
  apply length_le_of_sq_le (by norm_num : (0 : ℝ)≤2)
  rw [he,hp,hq]
  nlinarith only [hb]

/-- This is the actual cap's endpoint-to-endpoint arc.  Its two end disks
need not have the same norm, and their full footprints need not coincide
with their responsibility intervals. -/
theorem span_le_endpoint_views {lo hi : ℝ} {p q : Point}
    (hspan : hi-lo∈Set.Icc (0 : ℝ) (1/6))
    (hp : sqDist (boundaryPoint lo) p≤U^2)
    (hq : sqDist (boundaryPoint hi) q≤U^2) :
    hi-lo≤footprint p/2+viewShare p q+footprint q/2 := by
  let x:=boundaryPoint lo
  let y:=boundaryPoint hi
  let w : Point:=(x.1+y.1,x.2+y.2)
  have hx : sqNorm x=1:=boundaryPoint_sqNorm lo
  have hy : sqNorm y=1:=boundaryPoint_sqNorm hi
  have hxy : dot x y=Real.cos (2*Real.pi*(hi-lo)) := by
    dsimp only [x,y,dot,boundaryPoint]
    rw [mul_sub,Real.cos_sub]
    ring
  have hc : 0≤dot x y := by
    rw [hxy]
    apply Real.cos_nonneg_of_mem_Icc
    have hlo:=mul_nonneg (show 0≤2*Real.pi by positivity) hspan.1
    have hhi:=mul_le_mul_of_nonneg_left hspan.2 (show 0≤2*Real.pi by positivity)
    constructor <;> linarith [Real.pi_pos]
  obtain ⟨hxw,hyw,hw⟩:=unit_sum_axis hx hy hc
  change 1≤dot w x at hxw
  change 1≤dot w y at hyw
  change length w≤2 at hw
  have hpw : 0<dot w p:=axis_near_owner hxw hw hp
  have hqw : 0<dot w q:=axis_near_owner hyw hw hq
  have hxp : 0<dot w x:=lt_of_lt_of_le (by norm_num) hxw
  have hyq : 0<dot w y:=lt_of_lt_of_le (by norm_num) hyw
  have h₁:=DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane hxp hpw hqw
  have h₂:=DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane hxp hqw hyq
  have hrev:=DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_halfPlane hpw hxp
  have ht : DiskCovering.Geometry.Basic.SignedAngle.turn x y=hi-lo := by
    apply DiskCovering.Geometry.Radial.BoundaryCenterWinding.turn_boundaryPoint
    exact ⟨by linarith [hspan.1],by linarith [hspan.2]⟩
  have hleft:=footprint_covered_turn hx hp
  have hright:=footprint_covered_turn hy hq
  have hmiddle : DiskCovering.Geometry.Basic.SignedAngle.turn p q≤viewShare p q := by
    exact (le_abs_self _).trans_eq (DiskCovering.Geometry.Basic.SignedAngle.abs_turn _ _)
  have hl:=neg_abs_le (DiskCovering.Geometry.Basic.SignedAngle.turn p x)
  have hr:=le_abs_self (DiskCovering.Geometry.Basic.SignedAngle.turn q y)
  linarith only [h₁,h₂,hrev,ht,hleft,hright,hmiddle,hl,hr]

def endpointAllowance (p : Point) : ℝ:=
  footprint p/2+Real.arcsin ((radialT U (footprint p))⁻¹)/(2*Real.pi)

/-- The base is the original OO edge.  Its true endpoint norms determine
the two arcsine terms; replacing them by a common minimum is unnecessary.
-/
theorem base_view_le {p q x y : Point}
    (hx : sqNorm x=1) (hy : sqNorm y=1)
    (hp : sqDist x p≤U^2) (hq : sqDist y q≤U^2)
    (hbase : edgeLength p q≤2*U) :
    viewShare p q≤(Real.arcsin ((radialT U (footprint p))⁻¹)+
      Real.arcsin ((radialT U (footprint q))⁻¹))/(2*Real.pi) := by
  have hap:=footprint_physical hx hp
  have haq:=footprint_physical hy hq
  have hTp : 3<radialT U (footprint p):=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hap).2.2.1
  have hTq : 3<radialT U (footprint q):=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial haq).2.2.1
  have hbp : 0<U*radialT U (footprint p):=mul_pos U_pos (by linarith)
  have hbq : 0<U*radialT U (footprint q):=mul_pos U_pos (by linarith)
  have hradp:=footprint_radial hx hp
  have hradq:=footprint_radial hy hq
  have hhalf : edgeLength p q/2≤U:=by linarith only [hbase]
  have hsp : edgeLength p q/2≤U*radialT U (footprint p) := by
    have h:=mul_le_mul_of_nonneg_left (show 1≤radialT U (footprint p) by linarith) U_pos.le
    linarith only [hhalf,h]
  have hsq : edgeLength p q/2≤U*radialT U (footprint q) := by
    have h:=mul_le_mul_of_nonneg_left (show 1≤radialT U (footprint q) by linarith) U_pos.le
    linarith only [hhalf,h]
  have hang:=angle_le_of_asymmetric_lower hbp hbq hradp hradq hsp hsq
  have ratio {T : ℝ} (hT : 0<T) :
      (edgeLength p q/2)/(U*T)≤T⁻¹ := by
    apply (div_le_iff₀ (mul_pos U_pos hT)).2
    have he : T⁻¹*(U*T)=U := by field_simp [hT.ne']
    rwa [he]
  have hp' :=Real.arcsin_le_arcsin (ratio (show 0<radialT U (footprint p) by linarith))
  have hq' :=Real.arcsin_le_arcsin (ratio (show 0<radialT U (footprint q) by linarith))
  exact div_le_div_of_nonneg_right (by linarith only [hang,hp',hq']) (by positivity)

theorem cap_endpoint_bound {lo hi : ℝ} {p q : Point}
    (hspan : hi-lo∈Set.Icc (0 : ℝ) (1/6))
    (hp : sqDist (boundaryPoint lo) p≤U^2)
    (hq : sqDist (boundaryPoint hi) q≤U^2)
    (hbase : edgeLength p q≤2*U) :
    hi-lo≤endpointAllowance p+endpointAllowance q := by
  have hs:=span_le_endpoint_views hspan hp hq
  have hb:=base_view_le (boundaryPoint_sqNorm lo) (boundaryPoint_sqNorm hi) hp hq hbase
  rw [add_div] at hb
  dsimp only [endpointAllowance]
  linarith only [hs,hb]

end
end DiskCovering.N23.Lower.Geometry.CapEndpointGeometry
