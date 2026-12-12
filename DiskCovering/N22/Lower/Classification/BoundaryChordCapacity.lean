module

public import DiskCovering.N22.Lower.Classification.OwnerFanCapacity
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency
public import DiskCovering.Geometry.Basic.TriangleCoverage
meta import DiskCovering.N22.Lower.Classification.OwnerFanCapacity
meta import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency
meta import DiskCovering.Geometry.Basic.TriangleCoverage

@[expose] public section

/-!
The four-rod boundary resource comes from the actual common Voronoi point.
Every arc used here is the original complete responsibility arc of its owner.
The three-owner statement does not require a guessed circular order.
-/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (InTriangle disk_contains_barycentric length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.Radial.BoundaryArcCapacity
open DiskCovering.N22.Lower.Geometry.FiniteBoundaryArcCapacity DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open scoped BigOperators
noncomputable section

def chordArcCap : ℚ := 169062058/1000000000

theorem chord_sine_check :
    2*Residual.ScalarPointCertificate.rationalU ≤
      (Residual.Compact.RectanglePrimitives.sine chordArcCap).lo := by native_decide

theorem asin_two_U_le_chordArcCap :
    Real.arcsin (2*DiskCovering.N22.Lower.Residual.U)/Real.pi ≤ (chordArcCap:ℝ) := by
  apply Residual.Compact.RectanglePrimitives.asin_upper
    (by norm_num [chordArcCap]) (by norm_num [DiskCovering.N22.Lower.Residual.U])
  have h : (2:ℝ)*(Residual.ScalarPointCertificate.rationalU:ℝ) ≤
      ((Residual.Compact.RectanglePrimitives.sine chordArcCap).lo:ℝ) := by
    exact_mod_cast chord_sine_check
  simpa [Residual.ScalarPointCertificate.rationalU,DiskCovering.N22.Lower.Residual.U] using h

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem cell_point_owner_pin_distances {p : Point} {o : Fin D.B}
    (hp : VoronoiCell D.center (D.boundary.owner o) p) :
    sqDist p (unitPoint (D.boundaryLoAngle o)) ≤ 4*DiskCovering.N22.Lower.Residual.U^2 ∧
      sqDist p (unitPoint (D.boundaryHiAngle o)) ≤ 4*DiskCovering.N22.Lower.Residual.U^2 := by
  have hU : 0<DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hrod := cell_distance_le D.covering hp
  have hpO : length (vsub p (D.center (D.boundary.owner o))) ≤ D.rho :=
    length_le_of_sq_le D.radius_nonneg hrod
  have hh (t : ℝ)
      (hpin : sqDist (boundaryPoint t) (D.center (D.boundary.owner o)) ≤ D.rho^2) :
      sqDist p (boundaryPoint t) ≤ 4*DiskCovering.N22.Lower.Residual.U^2 := by
    have hpinL := length_le_of_sq_le (p := vsub (boundaryPoint t) (D.center (D.boundary.owner o)))
      D.radius_nonneg hpin
    have ht := length_vsub_triangle p (D.center (D.boundary.owner o)) (boundaryPoint t)
    rw [length_vsub_swap (D.center (D.boundary.owner o)) (boundaryPoint t)] at ht
    have hlen : length (vsub p (boundaryPoint t)) ≤ 2*DiskCovering.N22.Lower.Residual.U := by
      linarith [D.rho_lt_U]
    have hsq : length (vsub p (boundaryPoint t))^2=sqDist p (boundaryPoint t) :=
      length_sq _
    nlinarith [length_nonneg (vsub p (boundaryPoint t))]
  constructor
  · simpa [boundaryLoAngle,unitPoint,polarPoint,boundaryPoint] using
      hh (D.boundary.turns o.castSucc) (D.anchor_rods o).1
  · simpa [boundaryHiAngle,unitPoint,polarPoint,boundaryPoint] using
      hh (D.boundary.turns o.succ) (D.anchor_rods o).2

/-- A common point of an owner cell cannot be the origin: that owner lies
strictly beyond 2U, while the physical point is at distance at most rho. -/
theorem owner_cell_point_length_pos {p : Point} {o : Fin D.B}
    (hp : VoronoiCell D.center (D.boundary.owner o) p) : 0<length p := by
  have hrod := cell_distance_le D.covering hp
  have hdist := length_le_of_sq_le (p := vsub p (D.center (D.boundary.owner o)))
    D.radius_nonneg hrod
  have ht := length_vsub_triangle (D.center (D.boundary.owner o)) p (0,0)
  rw [length_vsub_swap (D.center (D.boundary.owner o)) p] at ht
  have hzero (z : Point) : vsub z (0,0) = z := by
    rcases z with ⟨x,y⟩
    simp [vsub]
  rw [hzero,hzero] at ht
  have ho := D.owner_length_gt_two_U o
  have hU : 0<DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  linarith [D.rho_lt_U]

/-- All selected original arcs meet disks sharing this same actual point.
Packing their compatible polar lifts gives the four-rod resource. -/
theorem common_point_owner_arc_sum_le {p : Point} (S : Finset (Fin D.B))
    (hcell : ∀ o∈S,VoronoiCell D.center (D.boundary.owner o) p) :
    (∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) ≤ (chordArcCap:ℝ) := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨o,ho⟩ := hS
    have h := finite_arc_lengths_le S D.boundaryLoAngle D.boundaryHiAngle
      (D.owner_cell_point_length_pos (hcell o ho))
      (r:=DiskCovering.N22.Lower.Residual.U) (by norm_num [DiskCovering.N22.Lower.Residual.U]) (by norm_num [DiskCovering.N22.Lower.Residual.U])
      (fun j _ => D.boundary_angle_order j)
      (fun j _ => D.boundary_angle_short j)
      (fun j hj => (D.cell_point_owner_pin_distances (hcell j hj)).1)
      (fun j hj => (D.cell_point_owner_pin_distances (hcell j hj)).2)
      (fun i _ j _ hij => D.boundary_angle_disjoint hij)
    have heq : (∑ j∈S,(D.boundaryHiAngle j-D.boundaryLoAngle j))=
        2*Real.pi*(∑ j∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j) := by
      simp only [D.boundary_angle_difference,Finset.mul_sum]
    rw [heq] at h
    have hb : (∑ j∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)≤Real.arcsin (2*DiskCovering.N22.Lower.Residual.U)/Real.pi := by
      apply (le_div_iff₀ Real.pi_pos).mpr
      nlinarith
    exact hb.trans asin_two_U_le_chordArcCap
  · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    norm_num [he,chordArcCap]

theorem face_owner_arc_sum_le (f : D.Face) (S : Finset (Fin D.B))
    (hS : ∀ o∈S,D.boundary.owner o∈f.val) :
    (∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) ≤ (chordArcCap:ℝ) :=
  D.common_point_owner_arc_sum_le S (fun o ho => D.witness_nearest f (hS o ho))

theorem two_disjoint_three_owner_windows_impossible (hB : D.B=14)
    (S T : Finset (Fin D.B)) (hS : S.card=3) (hT : T.card=3)
    (hdisjoint : Disjoint S T)
    (hs : (∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤(chordArcCap:ℝ))
    (ht : (∑ o∈T,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤(chordArcCap:ℝ)) : False := by
  have hcard : (S∪T).card=6 := by rw [Finset.card_union_of_disjoint hdisjoint,hS,hT]
  have hl := D.fan_selected_arc_lower (S∪T)
  have hrest : D.B - (S∪T).card = 8 := by omega
  rw [hrest,Finset.sum_union hdisjoint] at hl
  norm_num [DiskCovering.N22.Lower.Residual.arcCap,chordArcCap] at hs ht hl
  linarith

theorem disjoint_owner_faces_impossible (hB : D.B=14)
    (f g : D.Face) (S T : Finset (Fin D.B)) (hS : S.card=3) (hT : T.card=3)
    (hdisjoint : Disjoint S T)
    (hf : ∀ o∈S,D.boundary.owner o∈f.val)
    (hg : ∀ o∈T,D.boundary.owner o∈g.val) : False :=
  D.two_disjoint_three_owner_windows_impossible hB S T hS hT hdisjoint
    (D.face_owner_arc_sum_le f S hf) (D.face_owner_arc_sum_le g T hg)

/-- The endpoints of a chosen boundary window belong to two actual owner
cells meeting at the same point. The stated short branch is discharged by
at most eight original arcs in the applications below. -/
theorem chord_window_arc_le {p : Point} {i j : Fin D.B} {lo hi : ℝ}
    (hiCell : VoronoiCell D.center (D.boundary.owner i) p)
    (hjCell : VoronoiCell D.center (D.boundary.owner j) p)
    (hlo : boundaryPoint lo=boundaryPoint (D.boundary.turns i.castSucc))
    (hhi : boundaryPoint hi=boundaryPoint (D.boundary.turns j.succ))
    (horder : lo≤hi) (hshort : hi-lo≤8*(boundaryArcCap:ℝ)) :
    hi-lo≤(chordArcCap:ℝ) := by
  have hcap : Real.arcsin (2*DiskCovering.N22.Lower.Residual.U)≤(chordArcCap:ℝ)*Real.pi :=
    (div_le_iff₀ Real.pi_pos).mp asin_two_U_le_chordArcCap
  have hcomp : 2*Real.pi*hi-2*Real.pi*lo <
      2*Real.pi-2*Real.arcsin (2*DiskCovering.N22.Lower.Residual.U) := by
    have hrat : 8*(boundaryArcCap:ℝ)<1-(chordArcCap:ℝ) := by
      norm_num [boundaryArcCap,chordArcCap]
    nlinarith [Real.pi_pos]
  have h := span_le_cap_of_lt_complement
    (p:=p) (r:=DiskCovering.N22.Lower.Residual.U) (lo:=2*Real.pi*lo) (hi:=2*Real.pi*hi)
    (by norm_num [DiskCovering.N22.Lower.Residual.U]) (by norm_num [DiskCovering.N22.Lower.Residual.U])
    (by nlinarith [Real.pi_pos]) hcomp
    (by
      have hh := (D.cell_point_owner_pin_distances hiCell).1
      have he : unitPoint (2*Real.pi*lo) = boundaryPoint lo := by
        simp [unitPoint,polarPoint,boundaryPoint]
      rw [he]
      rw [hlo]
      simpa [boundaryLoAngle,unitPoint,polarPoint,boundaryPoint] using hh)
    (by
      have hh := (D.cell_point_owner_pin_distances hjCell).2
      have he : unitPoint (2*Real.pi*hi) = boundaryPoint hi := by
        simp [unitPoint,polarPoint,boundaryPoint]
      rw [he]
      rw [hhi]
      simpa [boundaryHiAngle,unitPoint,polarPoint,boundaryPoint] using hh)
  nlinarith [Real.pi_pos]

theorem actual_owner_edge_distance {i j : Fin D.B}
    (h : voronoiDualGraph D.center (D.boundary.owner i) (D.boundary.owner j)) :
    sqDist (D.center (D.boundary.owner i)) (D.center (D.boundary.owner j))≤
      4*DiskCovering.N22.Lower.Residual.U^2 := by
  obtain ⟨_,p,hp,hq⟩ := h
  have hi := cell_distance_le D.covering hp
  have hj := cell_distance_le D.covering hq
  have hs (a b : Point) : sqDist a b=sqDist b a := by dsimp [sqDist]; ring
  have hdist := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
    (show sqDist (D.center (D.boundary.owner i)) p≤D.rho^2 by rwa [hs])
    (show sqDist (D.center (D.boundary.owner j)) p≤D.rho^2 by rwa [hs])
  nlinarith [D.radius_nonneg,D.rho_lt_U]

/-- The small side of a one-skipping boundary chord cannot contain zero.
The proof uses actual short edges and convexity of one closed disk. -/
theorem owner_triangle_avoids_origin (i j k : Fin D.B)
    (hij : voronoiDualGraph D.center (D.boundary.owner i) (D.boundary.owner j))
    (hik : voronoiDualGraph D.center (D.boundary.owner i) (D.boundary.owner k)) :
    ¬InTriangle (D.center (D.boundary.owner i)) (D.center (D.boundary.owner j))
      (D.center (D.boundary.owner k)) (0,0) := by
  intro hin
  obtain ⟨w,hw,hs,hx,hy⟩ := hin
  have hji := D.actual_owner_edge_distance (voronoiDualGraph_symmetric D.center hij)
  have hki := D.actual_owner_edge_distance (voronoiDualGraph_symmetric D.center hik)
  have hdisc := disk_contains_barycentric w
    ![D.center (D.boundary.owner i),D.center (D.boundary.owner j),
      D.center (D.boundary.owner k)] (0,0) (D.center (D.boundary.owner i))
      (2*DiskCovering.N22.Lower.Residual.U) hw hs hx hy (by
        intro q
        fin_cases q
        · simpa [sqDist] using (sq_nonneg (2*DiskCovering.N22.Lower.Residual.U))
        · change sqDist (D.center (D.boundary.owner j))
            (D.center (D.boundary.owner i))≤(2*DiskCovering.N22.Lower.Residual.U)^2
          nlinarith only [hji]
        · change sqDist (D.center (D.boundary.owner k))
            (D.center (D.boundary.owner i))≤(2*DiskCovering.N22.Lower.Residual.U)^2
          nlinarith only [hki])
  have hnorm : sqNorm (D.center (D.boundary.owner i))≤(2*DiskCovering.N22.Lower.Residual.U)^2 := by
    simpa [sqDist,sqNorm] using hdisc
  have hl := length_le_of_sq_le (by norm_num [DiskCovering.N22.Lower.Residual.U] : 0≤2*DiskCovering.N22.Lower.Residual.U) hnorm
  exact (not_le_of_gt (D.owner_length_gt_two_U i)) hl

end StrictVoronoiCover


end
end DiskCovering.N22.Lower.Classification
