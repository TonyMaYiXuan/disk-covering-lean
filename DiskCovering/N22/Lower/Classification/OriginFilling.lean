module

public import DiskCovering.N22.Lower.Classification.FillingBoundary
public import DiskCovering.N22.Lower.Classification.ActualFaceCones

@[expose] public section

/-!
The actual origin-covering site belongs to the interior filling whenever
it is not a cycle vertex.  Moving the angular base point along the segment
from the origin to that site never crosses a supported edge.  This follows
from the original outside-face empty circle and a quadratic identity.
Positive holonomy is therefore retained.  An actual empty-circle triangle
has zero winding about any other actual site, so the positive filling sum
forces a face incident to the original origin-covering site.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (PerturbationCurve blend cross length sqDist_pos sqNorm sqNorm_nonneg vsmul vsub)

open Geometry.Rod.AngularHolonomy

open Geometry.UnitDiskVoronoi Geometry.Basic.VectorAngle Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators Classical Topology
noncomputable section

/-- If a disk excludes `x` and its squared power at the origin exceeds
`|x|²`, every earlier point of the segment from the origin to `x` is
strictly outside the disk as well. -/
theorem radial_segment_strictly_outside {x w : Point} {R2 s : ℝ}
    (hpower : sqNorm x < sqNorm w-R2) (hx : R2≤sqDist x w)
    (hs0 : 0≤s) (hs1 : s<1) : R2<sqDist (vsmul s x) w := by
  have hmult := mul_le_mul_of_nonneg_right hs1.le (sqNorm_nonneg x)
  have hgap : 0 < sqNorm w-R2-s*sqNorm x := by nlinarith
  have hpos := mul_pos (sub_pos.mpr hs1) hgap
  have hnonneg := mul_nonneg hs0 (sub_nonneg.mpr hx)
  have hid : sqDist (vsmul s x) w-R2 =
      (1-s)*(sqNorm w-R2-s*sqNorm x)+s*(sqDist x w-R2) := by
    dsimp [sqDist,sqNorm,vsmul]
    ring
  linarith

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

private theorem no_positive_face_turn_at_nonmember (f : D.Face) (x : Fin D.m)
    (hx : x∉f.val) :
    ¬ (0<cross (vsub (D.center (f.labels 0)) (D.center x))
        (vsub (D.center f.positiveSecond) (D.center x)) ∧
      0<cross (vsub (D.center f.positiveSecond) (D.center x))
        (vsub (D.center f.positiveThird) (D.center x)) ∧
      0<cross (vsub (D.center f.positiveThird) (D.center x))
        (vsub (D.center (f.labels 0)) (D.center x))) := by
  rintro ⟨huv,hvw,hwu⟩
  let u := vsub (D.center (f.labels 0)) (D.center x)
  let v := vsub (D.center f.positiveSecond) (D.center x)
  let w := vsub (D.center f.positiveThird) (D.center x)
  have ha : f.labels 0∈f.val := f.labels_mem 0
  have hb : f.positiveSecond∈f.val := f.positive_labels.2.2.2.2.1
  have hc : f.positiveThird∈f.val := f.positive_labels.2.2.2.2.2
  have hu0 : 0<sqNorm u := by
    apply sqDist_pos
    apply D.distinct.ne
    intro h
    exact hx (h ▸ ha)
  have hp1 := D.witness_empty_circle f ha x
  have hp2 := D.witness_empty_circle f hb x
  have hp3 := D.witness_empty_circle f hc x
  have h1 := mul_nonpos_of_nonneg_of_nonpos hvw.le (sub_nonpos.mpr hp1)
  have h2 := mul_nonpos_of_nonneg_of_nonpos hwu.le (sub_nonpos.mpr hp2)
  have h3 := mul_nonpos_of_nonneg_of_nonpos huv.le (sub_nonpos.mpr hp3)
  have hident :
      cross v w*(sqDist (D.witness f) (D.center (f.labels 0))-
        sqDist (D.witness f) (D.center x))+
      cross w u*(sqDist (D.witness f) (D.center f.positiveSecond)-
        sqDist (D.witness f) (D.center x))+
      cross u v*(sqDist (D.witness f) (D.center f.positiveThird)-
        sqDist (D.witness f) (D.center x)) =
      cross v w*sqNorm u+cross w u*sqNorm v+cross u v*sqNorm w := by
    dsimp [u,v,w,sqDist,sqNorm,cross,vsub]
    ring
  have hpos : 0<cross v w*sqNorm u := mul_pos hvw hu0
  have hnonneg1 : 0≤cross w u*sqNorm v := mul_nonneg hwu.le (sqNorm_nonneg v)
  have hnonneg2 : 0≤cross u v*sqNorm w := mul_nonneg huv.le (sqNorm_nonneg w)
  change cross v w*(sqDist (D.witness f) (D.center (f.labels 0))-
    sqDist (D.witness f) (D.center x))≤0 at h1
  change cross w u*(sqDist (D.witness f) (D.center f.positiveSecond)-
    sqDist (D.witness f) (D.center x))≤0 at h2
  change cross u v*(sqDist (D.witness f) (D.center f.positiveThird)-
    sqDist (D.witness f) (D.center x))≤0 at h3
  linarith

/-- A genuine empty-circle face winds zero times about any other actual
site.  All angular branches come from the actual coordinates. -/
theorem face_angular_zero_at_nonmember (f : D.Face) (x : Fin D.m)
    (hx : x∉f.val) :
    (∑ e∈f.positiveEdges,(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.edgeAngle D) (D.center x) e.1 e.2)=0 := by
  let u := vsub (D.center (f.labels 0)) (D.center x)
  let v := vsub (D.center f.positiveSecond) (D.center x)
  let w := vsub (D.center f.positiveThird) (D.center x)
  have hd := f.positive_labels
  have hxa : x≠f.labels 0 := by
    intro h
    exact hx (by simpa only [h] using hd.2.2.2.1)
  have hxb : x≠f.positiveSecond := by
    intro h
    exact hx (by simpa only [h] using hd.2.2.2.2.1)
  have hxc : x≠f.positiveThird := by
    intro h
    exact hx (by simpa only [h] using hd.2.2.2.2.2)
  have huv : cross u v≠0 := D.prepared.general_position.no_three
    x (f.labels 0) f.positiveSecond hxa hd.1 hxb
  have hvw : cross v w≠0 := D.prepared.general_position.no_three
    x f.positiveSecond f.positiveThird hxb hd.2.1 hxc
  have hwu : cross w u≠0 := D.prepared.general_position.no_three
    x f.positiveThird (f.labels 0) hxc hd.2.2.1.symm hxa
  have harea : 0<cross (vsub v u) (vsub w u) := by
    have h := f.positive_orientation D.prepared.general_position.no_three
    convert h using 1
    dsimp [u,v,w,vsub,cross]
    ring
  have hzero : signedAngle u v+signedAngle v w+signedAngle w u=0 := by
    rcases signed_triangle_turn harea huv hvw hwu with hzero | hfull
    · exact hzero
    · have hA : signedAngle u v<Real.pi :=
        (signedAngle_bounds u v).2.trans_lt (angle_pos_lt_pi_of_cross_ne huv).2
      have hB : signedAngle v w<Real.pi :=
        (signedAngle_bounds v w).2.trans_lt (angle_pos_lt_pi_of_cross_ne hvw).2
      have hC : signedAngle w u<Real.pi :=
        (signedAngle_bounds w u).2.trans_lt (angle_pos_lt_pi_of_cross_ne hwu).2
      have hAp : 0<signedAngle u v := by linarith
      have hBp : 0<signedAngle v w := by linarith
      have hCp : 0<signedAngle w u := by linarith
      exact False.elim (D.no_positive_face_turn_at_nonmember f x hx
        ⟨cross_pos_of_signedAngle_pos hAp,cross_pos_of_signedAngle_pos hBp,
          cross_pos_of_signedAngle_pos hCp⟩)
  rw [positive_edges_sum]
  exact hzero

namespace ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem cycle_site_ne_originSite (hoff : D.originSite∉C.cycleVertices)
    (i : Fin C.cycle.length) : C.cycle.vertex i≠D.originSite := by
  intro h
  exact hoff ((C.mem_cycleVertices _).mpr ⟨i,h⟩)

/-- The entire segment to the actual origin-covering center avoids the
same supported cycle.  The end point uses generic site noncollinearity;
every earlier point is excluded by the outside-face empty circle. -/
theorem originSite_segment_avoids_cycle (hoff : D.originSite∉C.cycleVertices)
    {s : ℝ} (hs : s∈Set.Icc (0 : ℝ) 1) (i : Fin C.cycle.length)
    (t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) :
    blend t (C.edgeStart i) (C.edgeEnd i)≠vsmul s (D.center D.originSite) := by
  intro hhit
  by_cases hsone : s=1
  · have heq : blend t (C.edgeStart i) (C.edgeEnd i)=D.center D.originSite := by
      simpa [hsone,vsmul] using hhit
    have hcross := D.prepared.general_position.no_three
      (C.cycle.vertex i) (C.cycle.vertex (finRotate C.cycle.length i)) D.originSite
      ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).1 _ (C.cycle.edge_mem i))
      (C.cycle_site_ne_originSite hoff _) (C.cycle_site_ne_originSite hoff i)
    apply hcross
    change Geometry.Basic.PerturbationCurve.orientation (C.edgeStart i) (C.edgeEnd i) (D.center D.originSite) = 0
    rw [← heq]
    dsimp [edgeStart,edgeEnd,Geometry.Basic.PerturbationCurve.orientation,vsub,blend,cross]
    ring
  · have hslt : s<1 := lt_of_le_of_ne hs.2 hsone
    let f := (C.support i).outside
    let w := C.outsideWitness i
    let R2 := sqDist (C.edgeStart i) w
    have hleft : C.cycle.vertex i∈f.val := by rw [(C.support i).outside_eq]; simp
    have hright : C.cycle.vertex (finRotate C.cycle.length i)∈f.val := by
      rw [(C.support i).outside_eq]; simp
    have hsymm (a b : Point) : sqDist a b=sqDist b a := by dsimp [sqDist]; ring
    have hrods : sqDist (C.edgeEnd i) w=R2 := by
      simpa only [f,w,R2,edgeStart,edgeEnd,outsideWitness,hsymm] using
        D.witness_equal_distance f hright hleft
    have hR2 : R2≤DiskCovering.N22.Lower.Residual.U^2 := (C.outside_witness_rods i).1
    have hX2 : sqNorm (D.center D.originSite)≤DiskCovering.N22.Lower.Residual.U^2 := by
      have hu : 0<DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
      have hρ := D.rho_lt_U
      nlinarith [D.originSite_sq,D.radius_nonneg]
    have hpower : sqNorm (D.center D.originSite)<sqNorm w-R2 := by
      have hw := C.outside_witness_norm_gt_two_U_sq i
      change 2*DiskCovering.N22.Lower.Residual.U^2<sqNorm w at hw
      linarith
    have hXoutside : R2≤sqDist (D.center D.originSite) w := by
      simpa only [R2,w,edgeStart,outsideWitness,hsymm] using
        D.witness_empty_circle f hleft D.originSite
    have hstrict := radial_segment_strictly_outside hpower hXoutside hs.1 hslt
    have hidentity : sqDist (blend t (C.edgeStart i) (C.edgeEnd i)) w =
        t*sqDist (C.edgeStart i) w+(1-t)*sqDist (C.edgeEnd i) w-
          t*(1-t)*sqDist (C.edgeStart i) (C.edgeEnd i) := by
      dsimp [sqDist,blend]
      ring
    have hsegment : sqDist (blend t (C.edgeStart i) (C.edgeEnd i)) w≤R2 := by
      rw [hidentity,hrods]
      change t*R2+(1-t)*R2-t*(1-t)*sqDist (C.edgeStart i) (C.edgeEnd i)≤R2
      have hd : 0 ≤ sqDist (C.edgeStart i) (C.edgeEnd i) := by
        unfold sqDist
        positivity
      have hnonneg := mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) hd
      nlinarith
    rw [hhit] at hsegment
    exact not_lt_of_ge hsegment hstrict

theorem originSite_angular_positive (hoff : D.originSite∉C.cycleVertices) :
    0<(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycleAngularSum D) C.cycle (D.center D.originSite) := by
  let vertex := fun i => D.center (C.cycle.vertex i)
  let path : ℝ → Point := fun s => vsmul s (D.center D.originSite)
  have hstart : path 0 = (0, 0) := by simp [path, vsmul]
  have hend : path 1 = D.center D.originSite := by
    apply Prod.ext <;> simp [path, vsmul]
  have positive : 0 < Geometry.Rod.CycleWindingTransport.angleSum vertex (path 0) := by
    rw [hstart]
    change 0 < (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycleAngularSum D) C.cycle (0, 0)
    exact (by linarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi).trans_le C.origin_angular_lower
  have hcont : Continuous path := by
    unfold path vsmul
    fun_prop
  have bound := Geometry.Rod.CycleWindingTransport.two_pi_le_along_path (vertex := vertex)
    (path := path) hcont
    (fun _ hs i => C.originSite_segment_avoids_cycle hoff hs i) positive
  rw [hend] at bound
  exact (by linarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi).trans_le bound

/-- The marked site is an actual vertex of the filling, not merely the
unique unused interior label. -/
theorem originSite_incident_filling (hoff : D.originSite∉C.cycleVertices) :
    ∃ f∈C.fillingFaces,D.originSite∈f.val := by
  by_contra! hnone
  have hsum : (∑ f∈C.fillingFaces,
      ∑ e∈f.positiveEdges,(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.edgeAngle D) (D.center D.originSite) e.1 e.2)=0 := by
    apply Finset.sum_eq_zero
    intro f hf
    exact D.face_angular_zero_at_nonmember f D.originSite (hnone f hf)
  have hboundary := actualDirectedBoundary_sum D.distinct
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three C.fillingFaces
    (fun e => (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.edgeAngle D) (D.center D.originSite) e.1 e.2)
    (fun e => (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.edgeAngle_swap D) _ e.1 e.2)
  rw [C.filling_boundary_eq_cycle,hsum] at hboundary
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle.edges,Finset.sum_image C.cycle.edge_map_injective.injOn] at hboundary
  change (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycleAngularSum D) C.cycle (D.center D.originSite) = 0 at hboundary
  exact (ne_of_gt (C.originSite_angular_positive hoff)) hboundary

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification
