module

public import DiskCovering.Geometry.Circle.ArcCommonPoint
public import DiskCovering.Energy.SupportCapacity.BoundaryArcResource
public import DiskCovering.Geometry.Radial.RadialWheelTransport
public import DiskCovering.Geometry.Basic.VectorAngle
public import DiskCovering.Geometry.UnitDiskVoronoi.Graph
public import DiskCovering.Energy.SupportCapacity.SupportCapacityLength

@[expose] public section

/-!
Actual geometric semantics of the support capacities.  A boundary disk owns
both endpoints of its original arc.  The same face witness is in this disk
and in the two disks at the ends of the actual supported edge.  Its midpoint
lens bound gives E; endpoint radial bounds give J.  No independent edge
length, polar-angle variable, or circumcenter is introduced by transport.
-/

namespace DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open Geometry.Basic (dot dot_le_length_mul length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqDist_eq sqNorm vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open Geometry.Wheel.WheelTriangleGeometry
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport

noncomputable section

def edgeMidpoint (p q : Point) : Point := ((p.1+q.1)/2,(p.2+q.2)/2)
def edgeLength (p q : Point) : ℝ := length (vsub p q)
def normalizedLength (r : ℝ) (p q : Point) : ℝ := edgeLength p q/r
def viewShare (p q : Point) : ℝ := Geometry.Basic.VectorAngle.angle p q/(2*Real.pi)

theorem midpoint_dot (p q : Point) :
    dot p q=(length (edgeMidpoint p q))^2-(edgeLength p q/2)^2 := by
  simp only [edgeLength,div_pow,length_sq]
  unfold edgeMidpoint sqNorm vsub dot
  ring

theorem midpoint_parallelogram (p q : Point) :
    (length p)^2+(length q)^2=
      2*((length (edgeMidpoint p q))^2+(edgeLength p q/2)^2) := by
  simp only [edgeLength,div_pow,length_sq]
  unfold edgeMidpoint sqNorm vsub
  ring

theorem midpoint_distance_identity (w p q : Point) :
    sqDist w p+sqDist w q=
      2*sqDist w (edgeMidpoint p q)+(edgeLength p q)^2/2 := by
  simp only [edgeLength,length_sq]
  unfold edgeMidpoint sqDist sqNorm vsub
  ring

/-- The whole two-endpoint lens, without an equidistance assumption. -/
theorem midpoint_lens_square {w p q : Point} {r : ℝ}
    (hp : sqDist w p≤r^2) (hq : sqDist w q≤r^2) :
    sqDist w (edgeMidpoint p q)+(edgeLength p q/2)^2≤r^2 := by
  have h := midpoint_distance_identity w p q
  nlinarith

theorem edgeLength_le_of_common_disk {w p q : Point} {r : ℝ}
    (hr : 0≤r) (hp : sqDist w p≤r^2) (hq : sqDist w q≤r^2) :
    edgeLength p q≤2*r := by
  have h := midpoint_lens_square hp hq
  have hn : 0≤sqDist w (edgeMidpoint p q) := by
    unfold sqDist
    positivity
  have he : 0≤edgeLength p q := length_nonneg _
  nlinarith

theorem normalizedLength_mem {w p q : Point} {r : ℝ}
    (hr : 0<r) (hp : sqDist w p≤r^2) (hq : sqDist w q≤r^2) :
    normalizedLength r p q∈Set.Icc (0 : ℝ) 2 := by
  refine ⟨div_nonneg (length_nonneg _) hr.le,?_⟩
  exact (div_le_iff₀ hr).2 (by
    simpa only [mul_comm] using edgeLength_le_of_common_disk hr.le hp hq)

theorem midpoint_lens {w p q : Point} {r : ℝ}
    (hr : 0<r) (hp : sqDist w p≤r^2) (hq : sqDist w q≤r^2) :
    length (vsub w (edgeMidpoint p q))≤r*lengthRoot (normalizedLength r p q) := by
  have hℓ := normalizedLength_mem hr hp hq
  have hroot := lengthRoot_sq hℓ
  have hid : (r*lengthRoot (normalizedLength r p q))^2=
      r^2-(edgeLength p q/2)^2 := by
    rw [mul_pow,hroot]
    unfold normalizedLength
    field_simp [hr.ne']
  have hsq : (length (vsub w (edgeMidpoint p q)))^2 ≤
      (r*lengthRoot (normalizedLength r p q))^2 := by
    rw [hid,length_sq]
    have h := midpoint_lens_square hp hq
    change sqDist w (edgeMidpoint p q)≤r^2-(edgeLength p q/2)^2
    linarith
  exact nonneg_le_of_sq_le (length_nonneg _)
    (mul_nonneg hr.le (show 0 ≤ lengthRoot (normalizedLength r p q) from Real.sqrt_nonneg _)) hsq

/-- Exact trigonometry for the midpoint extremizer. -/
theorem cos_two_arctan_ratio {s m : ℝ} (hs : 0≤s) (hm : 0<m) :
    Real.cos (2*Real.arctan (s/m))=(m^2-s^2)/(m^2+s^2) := by
  let φ : ℝ := Real.arctan (s/m)
  have hφ0 : 0≤φ := by
    have h := Real.arctan_mono (div_nonneg hs hm.le)
    simpa only [Real.arctan_zero] using h
  have hφhi : φ<Real.pi/2 := Real.arctan_lt_pi_div_two _
  have hc : 0<Real.cos φ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],hφhi⟩
  have ht : Real.sin φ/Real.cos φ=s/m := by
    simpa only [Real.tan_eq_sin_div_cos,φ] using Real.tan_arctan (s/m)
  have hsin : m*Real.sin φ=s*Real.cos φ := by
    have hh := (div_eq_div_iff hc.ne' hm.ne').1 ht
    nlinarith
  have hsq := congrArg (fun x : ℝ => x^2) hsin
  have hcircle := congrArg (fun x : ℝ => m^2*x) (Real.sin_sq_add_cos_sq φ)
  have hscaled : (m^2+s^2)*(Real.cos φ)^2=m^2 := by
    nlinarith [hsq,hcircle]
  have hd : 0<m^2+s^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) (sq_nonneg s)
  change Real.cos (2*φ)=(m^2-s^2)/(m^2+s^2)
  apply (eq_div_iff hd.ne').2
  rw [Real.cos_two_mul]
  nlinarith

/-- With midpoint farther from the origin than the half-chord, the largest
unoriented view occurs when the segment is perpendicular to the midpoint.
The proof uses the actual vector Gram identity and the arithmetic--geometric
mean bound on its two endpoint lengths. -/
theorem angle_le_midpoint_arctan {p q : Point}
    (hfar : edgeLength p q/2<length (edgeMidpoint p q)) :
    Geometry.Basic.VectorAngle.angle p q≤
      2*Real.arctan ((edgeLength p q/2)/length (edgeMidpoint p q)) := by
  let m := length (edgeMidpoint p q)
  let s := edgeLength p q/2
  have hs : 0≤s := div_nonneg (length_nonneg _) (by norm_num)
  have hm : 0<m := hs.trans_lt hfar
  have hdot := midpoint_dot p q
  have hpar := midpoint_parallelogram p q
  have hpositive : 0<dot p q := by
    have hfar' : s < m := hfar
    have hh := mul_pos (sub_pos.mpr hfar') (show 0<m+s by linarith)
    change dot p q=m^2-s^2 at hdot
    nlinarith
  have hamgm : length p*length q≤m^2+s^2 := by
    change (length p)^2+(length q)^2=2*(m^2+s^2) at hpar
    nlinarith [sq_nonneg (length p-length q)]
  have hcos : 0≤Real.cos (Geometry.Basic.VectorAngle.angle p q) := by
    by_contra hbad
    have hn : Real.cos (Geometry.Basic.VectorAngle.angle p q)≤0 := (lt_of_not_ge hbad).le
    have hmul := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (length_nonneg p) (length_nonneg q)) hn
    rw [←Geometry.Basic.VectorAngle.gram p q] at hmul
    linarith
  have hd : 0<m^2+s^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) (sq_nonneg s)
  have hcomparison : (m^2-s^2)/(m^2+s^2)≤Real.cos (Geometry.Basic.VectorAngle.angle p q) := by
    apply (div_le_iff₀ hd).2
    have hh := mul_le_mul_of_nonneg_right hamgm hcos
    rw [←Geometry.Basic.VectorAngle.gram p q] at hh
    change dot p q=m^2-s^2 at hdot
    nlinarith
  rw [←cos_two_arctan_ratio hs hm] at hcomparison
  have hangle := Real.arccos_le_arccos hcomparison
  have hφ0 : 0≤Real.arctan (s/m) := by
    have hh := Real.arctan_mono (div_nonneg hs hm.le)
    simpa only [Real.arctan_zero] using hh
  rw [Real.arccos_cos (Geometry.Basic.VectorAngle.angle_mem_Icc p q).1
    (Geometry.Basic.VectorAngle.angle_mem_Icc p q).2,
    Real.arccos_cos (by linarith : 0≤2*Real.arctan (s/m))
      (by linarith [Real.arctan_lt_pi_div_two (s/m)] :
        2*Real.arctan (s/m)≤Real.pi)] at hangle
  exact hangle

theorem angle_le_of_midpoint_lower {p q : Point} {b : ℝ}
    (hb : edgeLength p q/2<b) (hmid : b≤length (edgeMidpoint p q)) :
    Geometry.Basic.VectorAngle.angle p q≤2*Real.arctan ((edgeLength p q/2)/b) := by
  have hs : 0≤edgeLength p q/2 := div_nonneg (length_nonneg _) (by norm_num)
  have hb0 := hs.trans_lt hb
  have hratio := div_le_div_of_nonneg_left hs hb0 hmid
  have hm := Real.arctan_mono hratio
  have h := angle_le_midpoint_arctan (hb.trans_le hmid)
  linarith

/-- A lower bound on both endpoint radii controls the true short view by
the same chord length.  No equality of endpoint radii is required. -/
theorem angle_le_of_endpoint_lower {p q : Point} {b : ℝ}
    (hb : 0<b) (hp : b≤length p) (hq : b≤length q) :
    Geometry.Basic.VectorAngle.angle p q≤2*Real.arcsin ((edgeLength p q/2)/b) := by
  let θ := Geometry.Basic.VectorAngle.angle p q
  let s := Real.sin (θ/2)
  have hθ := Geometry.Basic.VectorAngle.angle_mem_Icc p q
  have hs : 0≤s := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hθ.1]) (by linarith [hθ.2,Real.pi_pos])
  have hcos : Real.cos θ=1-2*s^2 := by
    rw [show θ=2*(θ/2) by ring,Real.cos_two_mul_eq_one_sub]
  have hid : (edgeLength p q)^2=(length p-length q)^2+
      4*(length p*length q)*s^2 := by
    have hh := sqDist_eq p q
    rw [←length_sq p,←length_sq q,Geometry.Basic.VectorAngle.gram p q,hcos] at hh
    have hlen : (edgeLength p q)^2=sqDist p q := length_sq _
    nlinarith
  have hpq : b^2≤length p*length q := by
    have hh := mul_le_mul hp hq hb.le (hb.le.trans hp)
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hpq (sq_nonneg s)
  have hsq : (2*b*s)^2≤(edgeLength p q)^2 := by
    nlinarith [sq_nonneg (length p-length q)]
  have hslen : 2*b*s≤edgeLength p q :=
    nonneg_le_of_sq_le (by positivity) (length_nonneg _) hsq
  have hsratio : s≤(edgeLength p q/2)/b := (le_div_iff₀ hb).2 (by nlinarith)
  have hh := Real.arcsin_le_arcsin hsratio
  rw [show s=Real.sin (θ/2) from rfl,
    Real.arcsin_sin (by linarith [hθ.1,Real.pi_pos])
      (by linarith [hθ.2])] at hh
  linarith

private theorem sqrt_one_sub_ratio {s b : ℝ} (hs : 0≤s) (hb : 0<b) (hsb : s≤b) :
    Real.sqrt (1-(s/b)^2)=Real.sqrt (b^2-s^2)/b := by
  have hr : 0≤b^2-s^2 := by nlinarith
  have hroot := Real.sq_sqrt hr
  have hid : 1-(s/b)^2=(Real.sqrt (b^2-s^2)/b)^2 := by
    field_simp [hb.ne']
    nlinarith
  rw [hid,Real.sqrt_sq_eq_abs,abs_of_nonneg
    (div_nonneg (Real.sqrt_nonneg _) hb.le)]

/-- The asymmetric short-chord bound.  It is stronger than using the
smaller of the two endpoint radii and preserves different supporting arcs.
The comparison reduces to the nonnegative square of two projected heights.
-/
theorem angle_le_arcsin_endpoints {p q : Point}
    (hp : 0<length p) (hq : 0<length q)
    (hsp : edgeLength p q/2≤length p) (hsq : edgeLength p q/2≤length q) :
    Geometry.Basic.VectorAngle.angle p q≤Real.arcsin ((edgeLength p q/2)/length p)+
      Real.arcsin ((edgeLength p q/2)/length q) := by
  let s := edgeLength p q/2
  let α := Real.arcsin (s/length p)
  let β := Real.arcsin (s/length q)
  let x := Real.sqrt ((length p)^2-s^2)
  let y := Real.sqrt ((length q)^2-s^2)
  have hs : 0≤s := div_nonneg (length_nonneg _) (by norm_num)
  have hap : s/length p∈Set.Icc (-1 : ℝ) 1 :=
    ⟨by have hh := div_nonneg hs hp.le; linarith,(div_le_one hp).2 hsp⟩
  have hbq : s/length q∈Set.Icc (-1 : ℝ) 1 :=
    ⟨by have hh := div_nonneg hs hq.le; linarith,(div_le_one hq).2 hsq⟩
  have hα0 : 0≤α := by
    have hh := Real.arcsin_le_arcsin (div_nonneg hs hp.le)
    simpa only [Real.arcsin_zero] using hh
  have hβ0 : 0≤β := by
    have hh := Real.arcsin_le_arcsin (div_nonneg hs hq.le)
    simpa only [Real.arcsin_zero] using hh
  have hαhi : α≤Real.pi/2 := Real.arcsin_le_pi_div_two _
  have hβhi : β≤Real.pi/2 := Real.arcsin_le_pi_div_two _
  have hsa : Real.sin α=s/length p := Real.sin_arcsin hap.1 hap.2
  have hsb : Real.sin β=s/length q := Real.sin_arcsin hbq.1 hbq.2
  have hca : Real.cos α=x/length p := by
    rw [show Real.cos α=Real.sqrt (1-(s/length p)^2) from Real.cos_arcsin _]
    exact sqrt_one_sub_ratio hs hp hsp
  have hcb : Real.cos β=y/length q := by
    rw [show Real.cos β=Real.sqrt (1-(s/length q)^2) from Real.cos_arcsin _]
    exact sqrt_one_sub_ratio hs hq hsq
  have hsp' : s ≤ length p := hsp
  have hsq' : s ≤ length q := hsq
  have hx : x^2=(length p)^2-s^2 := Real.sq_sqrt (by nlinarith)
  have hy : y^2=(length q)^2-s^2 := Real.sq_sqrt (by nlinarith)
  have hsumcos : length p*length q*Real.cos (α+β)=x*y-s^2 := by
    rw [Real.cos_add,hca,hcb,hsa,hsb]
    field_simp [hp.ne',hq.ne']
  have hactual : 2*(length p*length q)*Real.cos (Geometry.Basic.VectorAngle.angle p q)=
      (length p)^2+(length q)^2-4*s^2 := by
    have hh := sqDist_eq p q
    rw [←length_sq p,←length_sq q,Geometry.Basic.VectorAngle.gram p q] at hh
    have hlen : (edgeLength p q)^2=sqDist p q := length_sq _
    dsimp only [s]
    nlinarith
  have hcos : Real.cos (α+β)≤Real.cos (Geometry.Basic.VectorAngle.angle p q) := by
    apply le_of_mul_le_mul_left ?_ (mul_pos hp hq)
    nlinarith [sq_nonneg (x-y)]
  have hh := Real.arccos_le_arccos hcos
  rw [Real.arccos_cos (Geometry.Basic.VectorAngle.angle_mem_Icc p q).1
    (Geometry.Basic.VectorAngle.angle_mem_Icc p q).2,
    Real.arccos_cos (by linarith : 0≤α+β) (by linarith : α+β≤Real.pi)] at hh
  exact hh

theorem angle_le_of_asymmetric_lower {p q : Point} {b₀ b₁ : ℝ}
    (hb₀ : 0<b₀) (hb₁ : 0<b₁) (hp : b₀≤length p) (hq : b₁≤length q)
    (hs₀ : edgeLength p q/2≤b₀) (hs₁ : edgeLength p q/2≤b₁) :
    Geometry.Basic.VectorAngle.angle p q≤Real.arcsin ((edgeLength p q/2)/b₀)+
      Real.arcsin ((edgeLength p q/2)/b₁) := by
  have h := angle_le_arcsin_endpoints (hb₀.trans_le hp) (hb₁.trans_le hq)
    (hs₀.trans hp) (hs₁.trans hq)
  have hs : 0≤edgeLength p q/2 := div_nonneg (length_nonneg _) (by norm_num)
  have h₀ := Real.arcsin_le_arcsin (div_le_div_of_nonneg_left hs hb₀ hp)
  have h₁ := Real.arcsin_le_arcsin (div_le_div_of_nonneg_left hs hb₁ hq)
  linarith

theorem arc_center_projection {e c : Point} {r a : ℝ}
    (he : sqNorm e=1)
    (hp : sqDist (arcPlus e (Real.pi*a)) c≤r^2)
    (hm : sqDist (arcMinus e (Real.pi*a)) c≤r^2) :
    outerRadius r a≤dot c e := by
  let c' := frame e c
  have hp' : (Real.cos (Real.pi*a)-c'.1)^2+
      (Real.sin (Real.pi*a)-c'.2)^2≤r^2 := by
    rw [←frame_sqDist he,frame_arcPlus he] at hp
    exact hp
  have hm' : (Real.cos (Real.pi*a)-c'.1)^2+
      (-Real.sin (Real.pi*a)-c'.2)^2≤r^2 := by
    rw [←frame_sqDist he,frame_arcMinus he] at hm
    exact hm
  have hrad : 0≤r^2-(Real.sin (Real.pi*a))^2 := by
    nlinarith [sq_nonneg (c'.1-Real.cos (Real.pi*a)),sq_nonneg c'.2]
  have hs := Real.sq_sqrt hrad
  have hn := Real.sqrt_nonneg (r^2-(Real.sin (Real.pi*a))^2)
  change Real.cos (Real.pi*a)-Real.sqrt (r^2-(Real.sin (Real.pi*a))^2)≤c'.1
  nlinarith [sq_nonneg c'.2]

theorem arc_center_norm {e c : Point} {r a : ℝ}
    (he : sqNorm e=1)
    (hp : sqDist (arcPlus e (Real.pi*a)) c≤r^2)
    (hm : sqDist (arcMinus e (Real.pi*a)) c≤r^2) : outerRadius r a≤length c := by
  have h := arc_center_projection he hp hm
  have he1 : length e=1 := by unfold length; rw [he]; norm_num
  have hdot := dot_le_length_mul c e
  rw [he1,mul_one] at hdot
  exact h.trans hdot

theorem arc_witness_norm {e c w : Point} {r a : ℝ}
    (he : sqNorm e=1) (hr : 0≤r)
    (hp : sqDist (arcPlus e (Real.pi*a)) c≤r^2)
    (hm : sqDist (arcMinus e (Real.pi*a)) c≤r^2)
    (hw : sqDist w c≤r^2) : outerRadius r a-r≤length w := by
  have h := Geometry.Circle.ArcCommonPoint.common_point_projection he hr hp hm hw
  have he1 : length e=1 := by unfold length; rw [he]; norm_num
  have hdot := dot_le_length_mul w e
  rw [he1,mul_one] at hdot
  exact h.trans hdot

theorem length_lower_of_near {w p : Point} {b r : ℝ}
    (hb : b≤length w) (hp : length (vsub w p)≤r) : b-r≤length p := by
  have ht := length_vsub_triangle w p (0,0)
  have ht' : length w≤length (vsub w p)+length p := by
    simpa only [vsub,sub_zero] using ht
  linarith

theorem arc_segment_E {e c w p q : Point} {r a : ℝ}
    (he : sqNorm e=1) (hr : 0<r) (hbound : 17*r^2≤1)
    (ha : a∈physicalDomain r)
    (hplus : sqDist (arcPlus e (Real.pi*a)) c≤r^2)
    (hminus : sqDist (arcMinus e (Real.pi*a)) c≤r^2)
    (hw : sqDist w c≤r^2) (hp : sqDist w p≤r^2) (hq : sqDist w q≤r^2) :
    viewShare p q≤lengthCapacity .E (radialT r a) (normalizedLength r p q) := by
  let ℓ := normalizedLength r p q
  let T := radialT r a
  have hT : 3<T := (radial_bounds hr hbound ha).2.2.2.2
  have hℓ := normalizedLength_mem hr hp hq
  have hroot : lengthRoot ℓ≤1 := lengthRoot_le_one ℓ
  have hden : 1<T-1-lengthRoot ℓ := by linarith
  have hwfar := arc_witness_norm he hr.le hplus hminus hw
  have hnear := midpoint_lens hr hp hq
  have hmid := length_lower_of_near hwfar hnear
  have houter : outerRadius r a=r*T := by
    unfold T radialT
    field_simp [hr.ne']
  have hmid' : r*(T-1-lengthRoot ℓ)≤length (edgeMidpoint p q) := by
    rw [houter] at hmid
    change r*T-r-r*lengthRoot ℓ≤length (edgeMidpoint p q) at hmid
    nlinarith
  have hedge := edgeLength_le_of_common_disk hr.le hp hq
  have hfar : edgeLength p q/2<r*(T-1-lengthRoot ℓ) := by
    have hh := mul_lt_mul_of_pos_left hden hr
    nlinarith
  have hang := angle_le_of_midpoint_lower hfar hmid'
  have hratio : (edgeLength p q/2)/(r*(T-1-lengthRoot ℓ))=
      (ℓ/2)/(T-1-lengthRoot ℓ) := by
    dsimp only [ℓ,normalizedLength]
    field_simp [hr.ne',show T-1-lengthRoot (normalizedLength r p q)≠0 by linarith]
  rw [hratio] at hang
  calc
    viewShare p q ≤ (2*Real.arctan ((ℓ/2)/(T-1-lengthRoot ℓ)))/(2*Real.pi) :=
      div_le_div_of_nonneg_right hang (by positivity)
    _ = lengthCapacity .E T ℓ := by
      unfold lengthCapacity
      field_simp [Real.pi_ne_zero]

theorem arc_segment_J {e c w p q : Point} {r a : ℝ}
    (he : sqNorm e=1) (hr : 0<r) (hbound : 17*r^2≤1)
    (ha : a∈physicalDomain r)
    (hplus : sqDist (arcPlus e (Real.pi*a)) c≤r^2)
    (hminus : sqDist (arcMinus e (Real.pi*a)) c≤r^2)
    (hw : sqDist w c≤r^2) (hp : sqDist w p≤r^2) (hq : sqDist w q≤r^2) :
    viewShare p q≤lengthCapacity .J (radialT r a) (normalizedLength r p q) := by
  let T := radialT r a
  have hT : 3<T := (radial_bounds hr hbound ha).2.2.2.2
  have houter : outerRadius r a=r*T := by
    unfold T radialT
    field_simp [hr.ne']
  have hwfar := arc_witness_norm he hr.le hplus hminus hw
  have hp' := length_lower_of_near hwfar (length_le_of_sq_le hr.le hp)
  have hq' := length_lower_of_near hwfar (length_le_of_sq_le hr.le hq)
  rw [houter] at hp' hq'
  have hb : 0<r*(T-2) := mul_pos hr (by linarith)
  have hang := angle_le_of_endpoint_lower hb
    (show r*(T-2)≤length p by nlinarith)
    (show r*(T-2)≤length q by nlinarith)
  have hratio : (edgeLength p q/2)/(r*(T-2))=
      (normalizedLength r p q/2)/(T-2) := by
    unfold normalizedLength
    field_simp [hr.ne',show T-2≠0 by linarith]
  rw [hratio] at hang
  calc
    viewShare p q ≤ (2*Real.arcsin ((normalizedLength r p q/2)/(T-2)))/(2*Real.pi) :=
      div_le_div_of_nonneg_right hang (by positivity)
    _ = lengthCapacity .J T (normalizedLength r p q) := by
      unfold lengthCapacity
      field_simp [Real.pi_ne_zero]

theorem arc_segment_F {e c w p q : Point} {r a : ℝ}
    (he : sqNorm e=1) (hr : 0<r) (hbound : 17*r^2≤1)
    (ha : a∈physicalDomain r)
    (hplus : sqDist (arcPlus e (Real.pi*a)) c≤r^2)
    (hminus : sqDist (arcMinus e (Real.pi*a)) c≤r^2)
    (hw : sqDist w c≤r^2) (hp : sqDist w p≤r^2) (hq : sqDist w q≤r^2) :
    viewShare p q≤F r a := by
  apply (arc_segment_E he hr hbound ha hplus hminus hw hp hq).trans
  simpa [F,basicCapacity,DiskCovering.Energy.SupportCapacity.BasicKind.shift,DiskCovering.Energy.SupportCapacity.BasicKind.span] using
    (lengthE_le_profile (radial_bounds hr hbound ha).2.2.2.2
      (normalizedLength_mem hr hp hq))

theorem arc_segment_H {e c w p q : Point} {r a : ℝ}
    (he : sqNorm e=1) (hr : 0<r) (hbound : 17*r^2≤1)
    (ha : a∈physicalDomain r)
    (hplus : sqDist (arcPlus e (Real.pi*a)) c≤r^2)
    (hminus : sqDist (arcMinus e (Real.pi*a)) c≤r^2)
    (hw : sqDist w c≤r^2) (hp : sqDist w p≤r^2) (hq : sqDist w q≤r^2) :
    viewShare p q≤H r a := by
  have hT := (radial_bounds hr hbound ha).2.2.2.2
  have hℓ := normalizedLength_mem hr hp hq
  have hH : 0≤profile 2 1 (radialT r a) := by
    apply div_nonneg _ Real.pi_pos.le
    have hd : 0<radialT r a-2 := by linarith
    have hs : 0≤1/(radialT r a-2) := div_nonneg (by norm_num) hd.le
    have hh := Real.arcsin_le_arcsin hs
    simpa only [Real.arcsin_zero] using hh
  have hmul := mul_le_mul_of_nonneg_right
    (show normalizedLength r p q/2≤1 by linarith [hℓ.2]) hH
  have hchord := lengthJ_le_chord hT hℓ
  have h := arc_segment_J he hr hbound ha hplus hminus hw hp hq
  simp only [H,basicCapacity,DiskCovering.Energy.SupportCapacity.BasicKind.shift,DiskCovering.Energy.SupportCapacity.BasicKind.span,Nat.cast_ofNat,Nat.cast_one]
  nlinarith

theorem boundary_arc_endpoint_bounds
    {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle centers) (hc : covers n centers r) (i : Fin C.count) :
    sqDist (arcPlus (arcMidpoint C i) (Real.pi*(UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)) (centers (C.owner i))≤r^2 ∧
    sqDist (arcMinus (arcMidpoint C i) (Real.pi*(UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)) (centers (C.owner i))≤r^2 := by
  constructor
  · dsimp only [arcMidpoint,UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare]
    rw [←arc_plus_midpoint]
    exact cell_distance_le hc (C.arc_endpoints i).2
  · dsimp only [arcMidpoint,UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare]
    rw [←arc_minus_midpoint]
    exact cell_distance_le hc (C.arc_endpoints i).1

/-- An actual boundary--site adjacency supplies a genuine common Voronoi
point.  Its two rods, and the original owned arc, force the endpoint radius.
-/
theorem boundary_neighbor_radial
    {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle centers) (hc : covers n centers r) (hr : 0<r)
    (i : Fin C.count) (j : Fin n) (hij : VoronoiAdjacent centers (C.owner i) j) :
    r*(radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)-2)≤length (centers j) := by
  obtain ⟨_,w,hwo,hwj⟩ := hij
  have hend := boundary_arc_endpoint_bounds C hc i
  have hwfar := arc_witness_norm (boundaryPoint_sqNorm _) hr.le hend.1 hend.2
    (cell_distance_le hc hwo)
  have hj := length_lower_of_near hwfar (length_le_of_sq_le hr.le (cell_distance_le hc hwj))
  have ht : outerRadius r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)=r*radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i) := by
    unfold radialT
    field_simp [hr.ne']
  rw [ht] at hj
  nlinarith

/-- A real S chord may use different boundary supporters at its two ends.
The two J terms retain that distinction and share its single actual length.
-/
theorem boundary_chord_capacity_J
    {n : ℕ} {centers : Fin n → Point} {R r : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (hc : covers n centers r) (hr : 0<r) (hbound : 17*r^2≤1)
    (i j : Fin C.count) (p q : Fin n)
    (hip : VoronoiAdjacent centers (C.owner i) p)
    (hjq : VoronoiAdjacent centers (C.owner j) q)
    (hpq : VoronoiAdjacent centers p q) :
    viewShare (centers p) (centers q)≤
      (lengthCapacity .J (radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)) (normalizedLength r (centers p) (centers q))+
       lengthCapacity .J (radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) j)) (normalizedLength r (centers p) (centers q)))/2 := by
  let T₀ := radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)
  let T₁ := radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) j)
  have hT₀ : 3<T₀ := (radial_bounds hr hbound ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) h hR hc i)).2.2.2.2
  have hT₁ : 3<T₁ := (radial_bounds hr hbound ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) h hR hc j)).2.2.2.2
  have hbp := boundary_neighbor_radial C hc hr i p hip
  have hbq := boundary_neighbor_radial C hc hr j q hjq
  obtain ⟨_,w,hwp,hwq⟩ := hpq
  have he := edgeLength_le_of_common_disk hr.le (cell_distance_le hc hwp) (cell_distance_le hc hwq)
  have hb₀ : 0<r*(T₀-2) := mul_pos hr (by linarith)
  have hb₁ : 0<r*(T₁-2) := mul_pos hr (by linarith)
  have hs₀ : edgeLength (centers p) (centers q)/2≤r*(T₀-2) := by
    have hh := mul_lt_mul_of_pos_left (show (1 : ℝ)<T₀-2 by linarith) hr
    nlinarith
  have hs₁ : edgeLength (centers p) (centers q)/2≤r*(T₁-2) := by
    have hh := mul_lt_mul_of_pos_left (show (1 : ℝ)<T₁-2 by linarith) hr
    nlinarith
  have hang := angle_le_of_asymmetric_lower hb₀ hb₁ hbp hbq hs₀ hs₁
  have hratio (T : ℝ) : (edgeLength (centers p) (centers q)/2)/(r*(T-2))=
      (normalizedLength r (centers p) (centers q)/2)/(T-2) := by
    unfold normalizedLength
    by_cases ht : T=2
    · simp [ht]
    · field_simp [hr.ne',sub_ne_zero.mpr ht]
  rw [hratio T₀,hratio T₁] at hang
  calc
    viewShare (centers p) (centers q) ≤
        (Real.arcsin ((normalizedLength r (centers p) (centers q)/2)/(T₀-2))+
          Real.arcsin ((normalizedLength r (centers p) (centers q)/2)/(T₁-2)))/(2*Real.pi) :=
      div_le_div_of_nonneg_right hang (by positivity)
    _ = _ := by
      unfold lengthCapacity
      field_simp [Real.pi_ne_zero]
      ring

/-- The actual original face, not a freely chosen replacement witness,
supplies every distance used by the E/J support theorem. -/
theorem boundary_face_capacity
    {n : ℕ} {centers : Fin n → Point} {R r : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (hc : covers n centers r) (hr : 0<r) (hbound : 17*r^2≤1)
    (i : Fin C.count) (f : VoronoiFace centers) (hi : C.owner i∈f.val)
    (a b : Fin n) (ha : a∈f.val) (hb : b∈f.val) (kind : PricedKind) :
    viewShare (centers a) (centers b)≤
      lengthCapacity kind (radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i))
        (normalizedLength r (centers a) (centers b)) := by
  let e := boundaryPoint ((C.turns i.castSucc+C.turns i.succ)/2)
  have he : sqNorm e=1 := boundaryPoint_sqNorm _
  have hplus : sqDist (arcPlus e (Real.pi*(UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)) (centers (C.owner i))≤r^2 := by
    dsimp only [e,UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare]
    rw [←arc_plus_midpoint]
    exact cell_distance_le hc (C.arc_endpoints i).2
  have hminus : sqDist (arcMinus e (Real.pi*(UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)) (centers (C.owner i))≤r^2 := by
    dsimp only [e,UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare]
    rw [←arc_minus_midpoint]
    exact cell_distance_le hc (C.arc_endpoints i).1
  have hw := cell_distance_le hc (f.witness_mem h.no_three_collinear _ hi)
  have hpa := cell_distance_le hc (f.witness_mem h.no_three_collinear a ha)
  have hpb := cell_distance_le hc (f.witness_mem h.no_three_collinear b hb)
  have haDomain := (UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) h hR hc i
  cases kind
  · exact arc_segment_E he hr hbound haDomain hplus hminus hw hpa hpb
  · exact arc_segment_J he hr hbound haDomain hplus hminus hw hpa hpb

theorem boundary_face_basic_F
    {n : ℕ} {centers : Fin n → Point} {R r : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (hc : covers n centers r) (hr : 0<r) (hbound : 17*r^2≤1)
    (i : Fin C.count) (f : VoronoiFace centers) (hi : C.owner i∈f.val)
    (a b : Fin n) (ha : a∈f.val) (hb : b∈f.val) :
    viewShare (centers a) (centers b)≤F r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i) := by
  have hpa := cell_distance_le hc (f.witness_mem h.no_three_collinear a ha)
  have hpb := cell_distance_le hc (f.witness_mem h.no_three_collinear b hb)
  apply (boundary_face_capacity C h hR hc hr hbound i f hi a b ha hb .E).trans
  simpa [F,basicCapacity,DiskCovering.Energy.SupportCapacity.BasicKind.shift,DiskCovering.Energy.SupportCapacity.BasicKind.span] using
    (lengthE_le_profile (radial_bounds hr hbound ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) h hR hc i)).2.2.2.2
      (normalizedLength_mem hr hpa hpb))


end
end DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
