module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
public import DiskCovering.Geometry.Rod.AngularWitness
public import DiskCovering.Geometry.Basic.SignedAngle

@[expose] public section

/-!
# Common support circles and actual outer witnesses

The sharp full and half viewing caps below are consequences of the existing
`AngularWitness` projection theorem.  They keep the same physical circle and
the same original Voronoi witness.  The same bounds support the eight-edge
reduction and all five basic support capacities; no classification of
complete support networks is asserted here.
-/

namespace DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open Geometry.Basic (PerturbationCurve dot length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.RadialNormalization Geometry.Basic.VectorAngle Geometry.Wheel.WheelTriangleGeometry
open Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport
noncomputable section

/-- A real circle of radius R at distance at least d > R from the origin
has a sharp full viewing cap.  Both points belong to that same circle. -/
theorem disk_view_bound {w p q : Point} {R d : ℝ}
    (hR : 0 ≤ R) (hd : R < d) (hdw : d ≤ length w)
    (hp : sqDist w p ≤ R^2) (hq : sqDist w q ≤ R^2) :
    viewShare p q ≤ Real.arcsin (R/d)/Real.pi := by
  have hang := Geometry.Rod.AngularWitness.common_witness_angle hR (hd.trans_le hdw)
    (show sqDist p w ≤ R^2 by simpa only [sqDist_swap] using hp)
    (show sqDist q w ≤ R^2 by simpa only [sqDist_swap] using hq)
  have hratio := div_le_div_of_nonneg_left hR (hR.trans_lt hd) hdw
  have hmono := Real.arcsin_le_arcsin hratio
  have hangle : Geometry.Basic.VectorAngle.angle p q ≤ 2*Real.arcsin (R/d) := by linarith
  calc
    viewShare p q ≤ (2*Real.arcsin (R/d))/(2*Real.pi) :=
      div_le_div_of_nonneg_right hangle (by positivity)
    _ = _ := by field_simp [Real.pi_ne_zero]

/-- One endpoint-to-center step uses half of the full viewing cap. -/
theorem disk_center_view_bound {w p : Point} {R d : ℝ}
    (hR : 0 ≤ R) (hd : R < d) (hdw : d ≤ length w)
    (hp : sqDist w p ≤ R^2) :
    viewShare w p ≤ Real.arcsin (R/d)/(2*Real.pi) := by
  have hwr : R < length w := hd.trans_le hdw
  have hw : 0 < length w := hR.trans_lt hwr
  have hpw : sqDist p w ≤ R^2 := by simpa only [sqDist_swap] using hp
  have hp0 := Geometry.Rod.AngularWitness.endpoint_length_pos hR hwr hpw
  have hprojection := Geometry.Rod.AngularWitness.rod_projection hR hwr hpw
  have hangle0 : 0 ≤ Real.arcsin (R/length w) := by
    simpa only [Real.arcsin_zero] using
      Real.arcsin_le_arcsin (div_nonneg hR hw.le)
  have hangleπ : Real.arcsin (R/length w) ≤ Real.pi := by
    linarith [Real.arcsin_le_pi_div_two (R/length w),Real.pi_pos]
  have hcos : Real.cos (Real.arcsin (R/length w)) ≤
      dot p w/(length p*length w) := by
    apply (le_div_iff₀ (mul_pos hp0 hw)).mpr
    nlinarith only [hprojection]
  have hang := Real.arccos_le_arccos hcos
  rw [Real.arccos_cos hangle0 hangleπ] at hang
  change Geometry.Basic.VectorAngle.angle p w ≤ Real.arcsin (R/length w) at hang
  have hratio := div_le_div_of_nonneg_left hR (hR.trans_lt hd) hdw
  have hbound : Geometry.Basic.VectorAngle.angle w p ≤ Real.arcsin (R/d) := by
    rw [Geometry.Basic.VectorAngle.angle_symm]
    exact hang.trans (Real.arcsin_le_arcsin hratio)
  exact div_le_div_of_nonneg_right hbound (by positivity)

/-- G bounds two genuine neighbors of one original outer owner.  The
neighbor distances are supplied by their actual Voronoi incidences. -/
theorem boundary_neighbors_G
    {n : ℕ} {centers : Fin n → Point} {R r : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R < 1/2)
    (hc : covers n centers r) (hr : 0 < r) (hbound : 17*r^2 ≤ 1)
    (i : Fin C.count) (p q : Fin n)
    (hp : VoronoiAdjacent centers (C.owner i) p)
    (hq : VoronoiAdjacent centers (C.owner i) q) :
    viewShare (centers p) (centers q) ≤ G r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i) := by
  have near (j : Fin n) (hj : VoronoiAdjacent centers (C.owner i) j) :
      sqDist (centers (C.owner i)) (centers j) ≤ (2*r)^2 := by
    obtain ⟨_,w,hwo,hwj⟩ := hj
    have he := edgeLength_le_of_common_disk hr.le
      (cell_distance_le hc hwo) (cell_distance_le hc hwj)
    have hs : (edgeLength (centers (C.owner i)) (centers j))^2 =
      sqDist (centers (C.owner i)) (centers j) := length_sq _
    have hn : 0 ≤ edgeLength (centers (C.owner i)) (centers j) := length_nonneg _
    nlinarith
  have ha := (UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) h hR hc i
  have hT := (radial_bounds hr hbound ha).2.2.2.2
  have hend := boundary_arc_endpoint_bounds C hc i
  have hrad := arc_center_norm (boundaryPoint_sqNorm _) hend.1 hend.2
  have he : outerRadius r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i) = r*radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i) := by
    unfold radialT
    field_simp [hr.ne']
  rw [he] at hrad
  have hfar : 2*r < r*radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i) := by nlinarith
  have hcap := disk_view_bound (by positivity : 0 ≤ 2*r) hfar hrad
    (near p hp) (near q hq)
  have hratio : (2*r)/(r*radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)) = 2/radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i) := by
    field_simp [hr.ne',(radial_bounds hr hbound ha).1.ne']
  rw [hratio] at hcap
  simpa [G,basicCapacity,profile,DiskCovering.Energy.SupportCapacity.BasicKind.shift,DiskCovering.Energy.SupportCapacity.BasicKind.span] using hcap

/-- The witness is the original outside-face witness; its lower radius is
paid by the original owner's responsibility arc. -/
theorem boundary_face_witness_radial
    {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle centers) (hc : covers n centers r) (hr : 0 < r)
    (hgp : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (i : Fin C.count) (f : VoronoiFace centers) (hi : C.owner i ∈ f.val) :
    r*(radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)-1) ≤ length f.witness := by
  have hend := boundary_arc_endpoint_bounds C hc i
  have hn := arc_witness_norm (boundaryPoint_sqNorm _) hr.le hend.1 hend.2
    (cell_distance_le hc (f.witness_mem hgp _ hi))
  have he : outerRadius r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i) = r*radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i) := by
    unfold radialT
    field_simp [hr.ne']
  rw [he] at hn
  nlinarith

/-! The same full and half circle bounds also provide the F/C/G/D/H
semantics used by the small basic-star programs. All endpoint labels and
all common witnesses below remain actual labels of the given cover. -/

theorem arc_half_step_F {e c w p : Point} {r a : ℝ}
    (he : sqNorm e=1) (hr : 0<r) (hbound : 17*r^2≤1)
    (ha : a∈physicalDomain r)
    (hplus : sqDist (arcPlus e (Real.pi*a)) c≤r^2)
    (hminus : sqDist (arcMinus e (Real.pi*a)) c≤r^2)
    (hw : sqDist w c≤r^2) (hp : sqDist w p≤r^2) :
    viewShare w p≤F r a/2 := by
  have hT := (radial_bounds hr hbound ha).2.2.2.2
  have hnorm := arc_witness_norm he hr.le hplus hminus hw
  have houter : outerRadius r a=r*radialT r a := by
    unfold radialT
    field_simp [hr.ne']
  rw [houter] at hnorm
  have hdw : r*(radialT r a-1)≤length w := by nlinarith
  have hd : r<r*(radialT r a-1) := by
    have hh := mul_lt_mul_of_pos_left (show (1 : ℝ)<radialT r a-1 by linarith) hr
    simpa only [mul_one] using hh
  have hh := disk_center_view_bound hr.le hd hdw hp
  have hratio : r/(r*(radialT r a-1))=1/(radialT r a-1) := by
    field_simp [hr.ne',show radialT r a-1≠0 by linarith]
  rw [hratio] at hh
  convert hh using 1; unfold F basicCapacity profile DiskCovering.Energy.SupportCapacity.BasicKind.shift DiskCovering.Energy.SupportCapacity.BasicKind.span;
    norm_num; ring

theorem endpoint_basic_capacity (kind : BasicKind) {p q : Point} {r a b : ℝ}
    (hr : 0<r) (hbound : 17*r^2≤1) (ha : a∈physicalDomain r) (hb : b∈physicalDomain r)
    (hp : r*(radialT r a-(kind.shift : ℝ))≤length p)
    (hq : r*(radialT r b-(kind.shift : ℝ))≤length q)
    (hedge : edgeLength p q≤2*(kind.span : ℝ)*r) :
    viewShare p q≤(basicCapacity kind r a+basicCapacity kind r b)/2 := by
  obtain ⟨hc,ha'⟩ := basic_profile_domain kind hr hbound ha
  have hb' := (basic_profile_domain kind hr hbound hb).2
  have hda : 0<r*(radialT r a-(kind.shift : ℝ)) := mul_pos hr (hc.trans ha')
  have hdb : 0<r*(radialT r b-(kind.shift : ℝ)) := mul_pos hr (hc.trans hb')
  have hsa : edgeLength p q/2≤r*(radialT r a-(kind.shift : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left ha'.le hr.le
    nlinarith
  have hsb : edgeLength p q/2≤r*(radialT r b-(kind.shift : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left hb'.le hr.le
    nlinarith
  have hang := angle_le_of_asymmetric_lower hda hdb hp hq hsa hsb
  have bound (t : ℝ) (ht : 0<r*(t-(kind.shift : ℝ))) :
      (edgeLength p q/2)/(r*(t-(kind.shift : ℝ)))≤(kind.span : ℝ)/(t-(kind.shift : ℝ)) := by
    have hnum : edgeLength p q/2≤(kind.span : ℝ)*r := by nlinarith
    have hh := div_le_div_of_nonneg_right hnum ht.le
    have hden : t-(kind.shift : ℝ)≠0 := by
      intro hz
      rw [hz,mul_zero] at ht
      exact (lt_irrefl 0) ht
    have he : ((kind.span : ℝ)*r)/(r*(t-(kind.shift : ℝ)))=
        (kind.span : ℝ)/(t-(kind.shift : ℝ)) := by field_simp [hr.ne',hden]
    rwa [he] at hh
  have h₀ := Real.arcsin_le_arcsin (bound _ hda)
  have h₁ := Real.arcsin_le_arcsin (bound _ hdb)
  have haTotal : Geometry.Basic.VectorAngle.angle p q≤
      Real.arcsin ((kind.span : ℝ)/(radialT r a-(kind.shift : ℝ)))+
      Real.arcsin ((kind.span : ℝ)/(radialT r b-(kind.shift : ℝ))) := by linarith
  calc
    viewShare p q≤
        (Real.arcsin ((kind.span : ℝ)/(radialT r a-(kind.shift : ℝ)))+
        Real.arcsin ((kind.span : ℝ)/(radialT r b-(kind.shift : ℝ))))/(2*Real.pi) :=
      div_le_div_of_nonneg_right haTotal (by positivity)
    _ = _ := by unfold basicCapacity profile; field_simp [Real.pi_ne_zero]

theorem arc_basic_capacity (kind : BasicKind) {e c w p q : Point} {r a : ℝ}
    (he : sqNorm e=1) (hr : 0<r) (hbound : 17*r^2≤1)
    (ha : a∈physicalDomain r)
    (hplus : sqDist (arcPlus e (Real.pi*a)) c≤r^2)
    (hminus : sqDist (arcMinus e (Real.pi*a)) c≤r^2)
    (hshift : length (vsub c w)≤(kind.shift : ℝ)*r)
    (hp : sqDist w p≤((kind.span : ℝ)*r)^2)
    (hq : sqDist w q≤((kind.span : ℝ)*r)^2) :
    viewShare p q≤basicCapacity kind r a := by
  obtain ⟨hspan,hprofile⟩ := basic_profile_domain kind hr hbound ha
  have hw := length_lower_of_near (arc_center_norm he hplus hminus) hshift
  have houter : outerRadius r a=r*radialT r a := by
    unfold radialT
    field_simp [hr.ne']
  rw [houter] at hw
  have hdw : r*(radialT r a-(kind.shift : ℝ))≤length w := by nlinarith
  have hrad : 0≤(kind.span : ℝ)*r := mul_nonneg hspan.le hr.le
  have hlt : (kind.span : ℝ)*r<r*(radialT r a-(kind.shift : ℝ)) := by
    have hh := mul_lt_mul_of_pos_left hprofile hr
    nlinarith
  have h := disk_view_bound hrad hlt hdw hp hq
  have hratio : ((kind.span : ℝ)*r)/(r*(radialT r a-(kind.shift : ℝ)))=
      (kind.span : ℝ)/(radialT r a-(kind.shift : ℝ)) := by
    field_simp [hr.ne',show radialT r a-(kind.shift : ℝ)≠0 from
      (hspan.trans hprofile).ne']
  rw [hratio] at h
  exact h

theorem boundary_cell_D
    {n : ℕ} {centers : Fin n → Point} {R r : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (hc : covers n centers r) (hr : 0<r) (hbound : 17*r^2≤1)
    (i : Fin C.count) {p q : Point}
    (hp : VoronoiCell centers (C.owner i) p)
    (hq : VoronoiCell centers (C.owner i) q) :
    viewShare p q≤D r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i) := by
  have hend := boundary_arc_endpoint_bounds C hc i
  apply arc_basic_capacity .D (w := centers (C.owner i)) (boundaryPoint_sqNorm _) hr hbound
    ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) h hR hc i) hend.1 hend.2
  · simp [DiskCovering.Energy.SupportCapacity.BasicKind.shift,vsub,length,sqNorm]
  · simpa [DiskCovering.Energy.SupportCapacity.BasicKind.span,sqDist_swap] using cell_distance_le hc hp
  · simpa [DiskCovering.Energy.SupportCapacity.BasicKind.span,sqDist_swap] using cell_distance_le hc hq

theorem boundary_face_half_F
    {n : ℕ} {centers : Fin n → Point} {R r : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (hc : covers n centers r) (hr : 0<r) (hbound : 17*r^2≤1)
    (i : Fin C.count) (f : VoronoiFace centers) (hi : C.owner i∈f.val)
    (p : Fin n) (hp : p∈f.val) : viewShare f.witness (centers p)≤F r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)/2 := by
  have hend := boundary_arc_endpoint_bounds C hc i
  exact arc_half_step_F (boundaryPoint_sqNorm _) hr hbound
    ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) h hR hc i) hend.1 hend.2
    (cell_distance_le hc (f.witness_mem h.no_three_collinear _ hi))
    (cell_distance_le hc (f.witness_mem h.no_three_collinear p hp))

theorem boundary_chord_basic_H
    {n : ℕ} {centers : Fin n → Point} {R r : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (hc : covers n centers r) (hr : 0<r) (hbound : 17*r^2≤1)
    (i j : Fin C.count) (p q : Fin n)
    (hip : VoronoiAdjacent centers (C.owner i) p)
    (hjq : VoronoiAdjacent centers (C.owner j) q)
    (hpq : VoronoiAdjacent centers p q) :
    viewShare (centers p) (centers q)≤(H r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)+H r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) j))/2 := by
  have hp := boundary_neighbor_radial C hc hr i p hip
  have hq := boundary_neighbor_radial C hc hr j q hjq
  obtain ⟨_,w,hwp,hwq⟩ := hpq
  have he := edgeLength_le_of_common_disk hr.le (cell_distance_le hc hwp) (cell_distance_le hc hwq)
  apply endpoint_basic_capacity .H hr hbound
    ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) h hR hc i) ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) h hR hc j) hp hq
  simpa [DiskCovering.Energy.SupportCapacity.BasicKind.span] using he

theorem boundary_witness_chord_C
    {n : ℕ} {centers : Fin n → Point} {R r : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (hc : covers n centers r) (hr : 0<r) (hbound : 17*r^2≤1)
    (i j : Fin C.count) (f g : VoronoiFace centers)
    (hi : C.owner i∈f.val) (hj : C.owner j∈g.val)
    (p q : Fin n) (hp : p∈f.val) (hq : q∈g.val)
    (hpq : VoronoiAdjacent centers p q) :
    viewShare f.witness g.witness≤(DiskCovering.Energy.SupportCapacity.C r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)+
      DiskCovering.Energy.SupportCapacity.C r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) j))/2 := by
  have far (k : Fin C.count) (t : VoronoiFace centers) (hk : C.owner k∈t.val) :
      r*(radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) k)-1)≤length t.witness := by
    have hend := boundary_arc_endpoint_bounds C hc k
    have hn := arc_witness_norm (boundaryPoint_sqNorm _) hr.le hend.1 hend.2
      (cell_distance_le hc (t.witness_mem h.no_three_collinear _ hk))
    have ht : outerRadius r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) k)=r*radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) k) := by
      unfold radialT
      field_simp [hr.ne']
    rw [ht] at hn
    nlinarith
  have hfp := length_le_of_sq_le hr.le
    (show sqNorm (vsub f.witness (centers p)) ≤ r^2 from
      cell_distance_le hc (f.witness_mem h.no_three_collinear p hp))
  have hgq := length_le_of_sq_le hr.le
    (show sqNorm (vsub g.witness (centers q)) ≤ r^2 from
      cell_distance_le hc (g.witness_mem h.no_three_collinear q hq))
  obtain ⟨_,w,hwp,hwq⟩ := hpq
  have hpqlen := edgeLength_le_of_common_disk hr.le (cell_distance_le hc hwp) (cell_distance_le hc hwq)
  have ht₀ := length_vsub_triangle f.witness (centers p) g.witness
  have ht₁ := length_vsub_triangle (centers p) (centers q) g.witness
  rw [length_vsub_swap (centers q) g.witness] at ht₁
  apply endpoint_basic_capacity .C hr hbound
    ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) h hR hc i) ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) h hR hc j)
    (by simpa [DiskCovering.Energy.SupportCapacity.BasicKind.shift] using far i f hi)
    (by simpa [DiskCovering.Energy.SupportCapacity.BasicKind.shift] using far j g hj)
  change edgeLength f.witness g.witness≤2*2*r
  change length (vsub (centers p) (centers q))≤2*r at hpqlen
  change length (vsub f.witness g.witness)≤2*2*r
  linarith

theorem boundary_face_center_radial
    {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle centers) (hc : covers n centers r) (hr : 0<r)
    (hgp : ∀ i j k, i≠j → j≠k → i≠k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k)≠0)
    (i : Fin C.count)
    (f : VoronoiFace centers) (hi : C.owner i∈f.val)
    (p : Fin n) (hp : p∈f.val) :
    r*(radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)-2)≤length (centers p) := by
  have hw := boundary_face_witness_radial C hc hr hgp i f hi
  have hd := length_le_of_sq_le hr.le
    (show sqNorm (vsub f.witness (centers p)) ≤ r^2 from
      cell_distance_le hc (f.witness_mem hgp p hp))
  have hn := length_lower_of_near hw hd
  nlinarith

theorem boundary_face_turn_add
    {n : ℕ} {centers : Fin n → Point} {R r : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (hc : covers n centers r) (hr : 0<r) (hbound : 17*r^2≤1)
    (i : Fin C.count) (f : VoronoiFace centers) (hi : C.owner i∈f.val)
    (p q : Fin n) (hp : p∈f.val) (hq : q∈f.val) :
    Geometry.Basic.SignedAngle.turn (centers p) f.witness+Geometry.Basic.SignedAngle.turn f.witness (centers q)=
      Geometry.Basic.SignedAngle.turn (centers p) (centers q) := by
  have hT := (radial_bounds hr hbound ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) h hR hc i)).2.2.2.2
  have hw := boundary_face_witness_radial C hc hr h.no_three_collinear i f hi
  have hpr := boundary_face_center_radial C hc hr h.no_three_collinear i f hi p hp
  have hqr := boundary_face_center_radial C hc hr h.no_three_collinear i f hi q hq
  have hfar : r<r*(radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)-2) := by
    have hh := mul_lt_mul_of_pos_left (show (1 : ℝ)<radialT r ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) i)-2 by linarith) hr
    simpa only [mul_one] using hh
  have hwfar : r<length f.witness := by linarith
  have hp' := Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr.le (hfar.trans_le hpr)
    (cell_distance_le hc (f.witness_mem h.no_three_collinear p hp))
  have hq' := Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr.le (hfar.trans_le hqr)
    (cell_distance_le hc (f.witness_mem h.no_three_collinear q hq))
  have hw' := Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr.le hwfar
    (show sqDist f.witness f.witness≤r^2 by simp [sqDist]; positivity)
  exact Geometry.Basic.SignedAngle.turn_add_of_halfPlane hp' hw' hq'

theorem boundary_witness_chord_turn
    {n : ℕ} {centers : Fin n → Point} {R r : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (hc : covers n centers r) (hr : 0<r) (hbound : 17*r^2≤1)
    (i j : Fin C.count) (f g : VoronoiFace centers)
    (hi : C.owner i∈f.val) (hj : C.owner j∈g.val)
    (p q : Fin n) (hp : p∈f.val) (hq : q∈g.val)
    (hpq : VoronoiAdjacent centers p q) :
    Geometry.Basic.SignedAngle.turn f.witness (centers p)+Geometry.Basic.SignedAngle.turn (centers p) (centers q)+
      Geometry.Basic.SignedAngle.turn (centers q) g.witness=Geometry.Basic.SignedAngle.turn f.witness g.witness := by
  obtain ⟨hne,t,htp,htq⟩ := hpq
  have far (a : Fin C.count) (F : VoronoiFace centers) (ha : C.owner a∈F.val)
      (v : Fin n) (hv : v∈F.val) :
      2*r<length F.witness ∧ r<length (centers v) := by
    have hT := (radial_bounds hr hbound ((UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) h hR hc a)).2.2.2.2
    have hw := boundary_face_witness_radial C hc hr h.no_three_collinear a F ha
    have hc' := boundary_face_center_radial C hc hr h.no_three_collinear a F ha v hv
    have hmul := mul_lt_mul_of_pos_left hT hr
    constructor <;> nlinarith
  have hf := far i f hi p hp
  have hg := far j g hj q hq
  have close {F : VoronoiFace centers} {v : Fin n}
      (hv : v∈F.val) (htv : VoronoiCell centers v t) :
      sqDist t F.witness≤(2*r)^2 := by
    have ht := cell_distance_le hc htv
    have hw := cell_distance_le hc (F.witness_mem h.no_three_collinear v hv)
    have he := edgeLength_le_of_common_disk hr.le
      (show sqDist (centers v) t≤r^2 by simpa only [sqDist_swap] using ht)
      (show sqDist (centers v) F.witness≤r^2 by simpa only [sqDist_swap] using hw)
    have hlen : (edgeLength t F.witness)^2=sqDist t F.witness := length_sq _
    have hn : 0≤edgeLength t F.witness := length_nonneg _
    nlinarith
  have htf := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (by positivity : 0≤2*r) hf.1 (close hp htp)
  have htg := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (by positivity : 0≤2*r) hg.1 (close hq htq)
  have htp' := Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr.le hf.2 (cell_distance_le hc htp)
  have htq' := Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr.le hg.2 (cell_distance_le hc htq)
  rw [Geometry.Basic.SignedAngle.turn_add_of_halfPlane htf htp' htq',
    Geometry.Basic.SignedAngle.turn_add_of_halfPlane htf htq' htg]


end
end DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
