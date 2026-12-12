module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
public import DiskCovering.Geometry.Radial.BoundaryCenterWinding

@[expose] public section

/-!
The complete short unit-circle footprint of one genuine disk.  Its arc
is centered on the direction of the very same center.  Any responsibility
interval covered by that disk satisfies the effective-arc inequality for
this footprint, while its radial support is the original capacity radial
function.  This permits an effective-arc variable to be larger than the
minimal displaced responsibility span, exactly as required by a linear
necessary domain; no independent phase or radial variable is introduced.
-/
namespace DiskCovering.Energy.SupportCapacity.UnitCircleFootprint
open Geometry.Basic (dot length length_sq sqDist_eq sqNorm vadd vsmul vsub)

open Geometry.UnitDiskVoronoi Geometry.Wheel.WheelTriangleGeometry
open DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry Geometry.Basic.SignedAngle Geometry.Basic.VectorAngle
noncomputable section

def cosine (u : ℝ) (p : Point) : ℝ :=
  ((length p)^2+1-u^2)/(2*length p)
def halfAngle (u : ℝ) (p : Point) : ℝ := Real.arccos (cosine u p)
def share (u : ℝ) (p : Point) : ℝ := halfAngle u p/Real.pi
def direction (p : Point) : Point := vsmul (1/length p) p

theorem cosine_bounds {u : ℝ} {p : Point}
    (hu:0≤u) (hu1:u<1) (hp:0<length p) (hne:|length p-1|≤u) :
    0<cosine u p ∧ cosine u p≤1 := by
  have hs:u^2<1:=by nlinarith [mul_pos (sub_pos.mpr hu1) (by linarith : 0<1+u)]
  have hsq:(length p-1)^2≤u^2:=by
    have hh:=abs_le.mp hne
    have hprod:=mul_nonneg (sub_nonneg.mpr hh.2)
      (show 0≤u+(length p-1) by linarith [hh.1])
    nlinarith
  constructor
  · exact div_pos (by nlinarith [sq_nonneg (length p)]) (by positivity)
  · apply (div_le_one (by positivity : 0<2*length p)).2
    nlinarith

theorem angle_mem {u : ℝ} {p : Point}
    (hu:0≤u) (hu1:u<1) (hp:0<length p) (hne:|length p-1|≤u) :
    halfAngle u p∈Set.Ico (0:ℝ) (Real.pi/2) := by
  have hc:=cosine_bounds hu hu1 hp hne
  refine ⟨Real.arccos_nonneg _,?_⟩
  by_contra hn
  have hh:=Real.cos_le_cos_of_nonneg_of_le_pi
    (by positivity : 0≤Real.pi/2) (Real.arccos_le_pi (cosine u p))
    (le_of_not_gt hn)
  rw [Real.cos_pi_div_two,Real.cos_arccos (by linarith [hc.1]) hc.2] at hh
  linarith [hc.1]

theorem circle_identity {u : ℝ} {p : Point}
    (hu:0≤u) (hu1:u<1) (hp:0<length p) (hne:|length p-1|≤u) :
    (length p-Real.cos (halfAngle u p))^2+
      (Real.sin (halfAngle u p))^2=u^2 := by
  have hc:=cosine_bounds hu hu1 hp hne
  have hcos:Real.cos (halfAngle u p)=cosine u p:=
    Real.cos_arccos (by linarith [hc.1]) hc.2
  have he:2*length p*cosine u p=(length p)^2+1-u^2:=by
    unfold cosine
    field_simp [hp.ne']
  have hcircle:=Real.sin_sq_add_cos_sq (halfAngle u p)
  nlinarith

theorem physical {u : ℝ} {p : Point}
    (hu:0≤u) (hu1:u<1) (hp:0<length p) (hne:|length p-1|≤u) :
    share u p∈physicalDomain u := by
  have ha:=angle_mem hu hu1 hp hne
  have hid:=circle_identity hu hu1 hp hne
  have hs:0≤Real.sin (halfAngle u p):=
    Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2,Real.pi_pos])
  have hsu:Real.sin (halfAngle u p)≤u:=by
    nlinarith [sq_nonneg (length p-Real.cos (halfAngle u p))]
  have hh:=Real.arcsin_le_arcsin hsu
  rw [Real.arcsin_sin (by linarith [ha.1,Real.pi_pos]) ha.2.le] at hh
  exact ⟨div_nonneg ha.1 Real.pi_pos.le,
    div_le_div_of_nonneg_right hh Real.pi_pos.le⟩

theorem pi_share (u : ℝ) (p : Point) : Real.pi*share u p=halfAngle u p := by
  unfold share
  field_simp [Real.pi_ne_zero]

theorem radial_lower {u : ℝ} {p : Point}
    (hu:0<u) (hu1:u<1) (hp:0<length p) (hne:|length p-1|≤u) :
    u*radialT u (share u p)≤length p := by
  have hid:=circle_identity hu.le hu1 hp hne
  have hr:u^2-(Real.sin (halfAngle u p))^2=
      (length p-Real.cos (halfAngle u p))^2:=by linarith
  unfold radialT outerRadius radialRoot
  rw [pi_share,hr,Real.sqrt_sq_eq_abs]
  have hcancel:u*((Real.cos (halfAngle u p)-
      |length p-Real.cos (halfAngle u p)|)/u)=
      Real.cos (halfAngle u p)-|length p-Real.cos (halfAngle u p)|:=by
    field_simp [hu.ne']
  rw [hcancel]
  linarith [neg_le_abs (length p-Real.cos (halfAngle u p))]

theorem direction_unit {p : Point} (hp:0<length p) : sqNorm (direction p)=1 := by
  have hs:=length_sq p
  unfold direction vsmul sqNorm at *
  field_simp [hp.ne']
  nlinarith

theorem center_direction {p : Point} (hp:0<length p) :
    p=vsmul (length p) (direction p) := by
  ext <;> simp [direction,vsmul,hp.ne']

private theorem arc_distance {e : Point} (he:sqNorm e=1) (R a : ℝ) :
    sqDist (arcPlus e a) (vsmul R e)=R^2+1-2*R*Real.cos a ∧
    sqDist (arcMinus e a) (vsmul R e)=R^2+1-2*R*Real.cos a := by
  have hs:=Real.sin_sq_add_cos_sq a
  constructor
  · calc
      _=sqNorm e*(R^2+(Real.sin a)^2+(Real.cos a)^2-2*R*Real.cos a):=by
        dsimp [arcPlus,quarterTurn,sqDist,vsub,vadd,vsmul,sqNorm]
        ring
      _=R^2+1-2*R*Real.cos a:=by rw [he]; nlinarith
  · calc
      _=sqNorm e*(R^2+(Real.sin a)^2+(Real.cos a)^2-2*R*Real.cos a):=by
        dsimp [arcMinus,quarterTurn,sqDist,vsub,vadd,vsmul,sqNorm]
        ring
      _=R^2+1-2*R*Real.cos a:=by rw [he]; nlinarith

theorem endpoints {u : ℝ} {p : Point}
    (hu:0≤u) (hu1:u<1) (hp:0<length p) (hne:|length p-1|≤u) :
    sqDist (arcPlus (direction p) (Real.pi*share u p)) p=u^2 ∧
    sqDist (arcMinus (direction p) (Real.pi*share u p)) p=u^2 := by
  have hc:=cosine_bounds hu hu1 hp hne
  have he:2*length p*cosine u p=(length p)^2+1-u^2:=by
    unfold cosine
    field_simp [hp.ne']
  have hd:=arc_distance (direction_unit hp) (length p) (halfAngle u p)
  have hp':vsmul (length p) (direction p)=p:=(center_direction hp).symm
  have hcos:Real.cos (halfAngle u p)=cosine u p:=
    Real.cos_arccos (by linarith [hc.1]) hc.2
  rw [hp',hcos] at hd
  rw [pi_share]
  constructor <;> linarith [hd.1,hd.2]

theorem covered_angle {u : ℝ} {p q : Point}
    (_hu:0≤u) (_hu1:u<1) (hp:0<length p) (_hne:|length p-1|≤u)
    (hq:sqNorm q=1) (hcover:sqDist q p≤u^2) :
    angle p q≤halfAngle u p := by
  have hqL:length q=1:=by simp [length,hq]
  have hdist:=sqDist_eq q p
  rw [hq,←length_sq p,Geometry.Basic.VectorAngle.gram q p,hqL,Geometry.Basic.VectorAngle.angle_symm] at hdist
  have hcos:cosine u p≤Real.cos (angle p q):=by
    apply (div_le_iff₀ (by positivity : 0<2*length p)).2
    nlinarith
  have hh:=Real.arccos_le_arccos hcos
  rw [Real.arccos_cos (angle_mem_Icc p q).1 (angle_mem_Icc p q).2] at hh
  exact hh

theorem covered_turn {u : ℝ} {p q : Point}
    (hu:0≤u) (hu1:u<1) (hp:0<length p) (hne:|length p-1|≤u)
    (hq:sqNorm q=1) (hcover:sqDist q p≤u^2) :
    |Geometry.Basic.SignedAngle.turn p q|≤share u p/2 := by
  have hh:=covered_angle hu hu1 hp hne hq hcover
  rw [Geometry.Basic.SignedAngle.abs_turn]
  change angle p q/(2*Real.pi)≤(halfAngle u p/Real.pi)/2
  have hd:=div_le_div_of_nonneg_right hh (by positivity : 0≤2*Real.pi)
  exact hd.trans_eq (by ring)

/-- A responsibility interval may be displaced from the disk direction.
Its two actual endpoint turns determine that displacement without choosing
separate branches for its endpoints. -/
theorem effective_interval {u lo hi : ℝ} {p : Point}
    (hu:0≤u) (hu1:u<1) (hp:0<length p) (hne:|length p-1|≤u)
    (hspan:hi-lo∈Set.Ioo (0:ℝ) (1/2))
    (hl:sqDist (boundaryPoint lo) p≤u^2)
    (hh:sqDist (boundaryPoint hi) p≤u^2) :
    (hi-lo)+2*|(Geometry.Basic.SignedAngle.turn p (boundaryPoint lo)+
      Geometry.Basic.SignedAngle.turn p (boundaryPoint hi))/2|≤share u p := by
  have hleft:=covered_turn hu hu1 hp hne (boundaryPoint_sqNorm lo) hl
  have hright:=covered_turn hu hu1 hp hne (boundaryPoint_sqNorm hi) hh
  have hd₀:=Geometry.Radial.BoundaryCenterWinding.unit_near_dot_pos_swap hu hu1
    (boundaryPoint_sqNorm lo) hl
  have hd₁:=Geometry.Radial.BoundaryCenterWinding.unit_near_dot_pos_swap hu hu1
    (boundaryPoint_sqNorm hi) hh
  have hself:0<dot p p:=by
    have hs:=length_sq p
    dsimp [dot,sqNorm] at *
    nlinarith [sq_pos_of_pos hp]
  have hadd:=Geometry.Basic.SignedAngle.turn_add_of_halfPlane hself hd₀ hd₁
  have hspan':hi-lo∈Set.Ioo (-(1/2:ℝ)) (1/2):=⟨by linarith [hspan.1],hspan.2⟩
  rw [Geometry.Radial.BoundaryCenterWinding.turn_boundaryPoint hspan'] at hadd
  have ha:=abs_le.mp hleft
  have hb:=abs_le.mp hright
  rw [abs_le] at hleft hright
  by_cases hmid:0≤(Geometry.Basic.SignedAngle.turn p (boundaryPoint lo)+
      Geometry.Basic.SignedAngle.turn p (boundaryPoint hi))/2
  · rw [abs_of_nonneg hmid]
    linarith [hb.2]
  · rw [abs_of_neg (lt_of_not_ge hmid)]
    linarith [ha.1]

end
end DiskCovering.Energy.SupportCapacity.UnitCircleFootprint
