module

public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiSeparation
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAngularCancellation

@[expose] public section

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (PerturbationCurve cross exists_point_avoiding_finite_perturbation_curves length length_nonneg length_sq pairLine pairLine_contains_iff sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open Basic.VectorAngle Rod.FiniteDirectedCycles FiniteComplex.FiniteDirectedCycles Rod.AngularHolonomy DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAngularCancellation
open scoped BigOperators
noncomputable section

namespace RadialStrictVoronoiCover
open DiskCovering.Geometry.Basic (PerturbationCurve cross exists_point_avoiding_finite_perturbation_curves length length_nonneg length_sq pairLine pairLine_contains_iff sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Radial.RadialStrictVoronoiCover (Face boundaryOwners center distinct interiorSites m)

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hthird : D.rho < 1 / 3)

def GenericAnchor (z : Point) : Prop :=
  length z < (coreRadius D) ∧ ∀ i j : Fin D.m, i ≠ j →
    cross (vsub (D.center i) z) (vsub (D.center j) z) ≠ 0

include hthird in
theorem exists_generic_anchor_of_third : ∃ z, (GenericAnchor D) z := by
  classical
  let curves : Finset PerturbationCurve := Finset.univ.image
    (fun ij : Fin D.m × Fin D.m => pairLine D.center D.distinct ij.1 ij.2)
  let δ : ℝ := (coreRadius D)/4
  have hδ : 0 < δ := div_pos ((coreRadius_pos_of_third D) hthird) (by norm_num)
  obtain ⟨z, hx, hy, havoid⟩ := exists_point_avoiding_finite_perturbation_curves
    curves (xlo := -δ) (xhi := δ) (ylo := -δ) (yhi := δ)
    (by linarith) (by linarith)
  refine ⟨z, ?_, ?_⟩
  · have hxSq : z.1^2 < δ^2 := by nlinarith [hx.1, hx.2]
    have hySq : z.2^2 < δ^2 := by nlinarith [hy.1, hy.2]
    have hs := length_sq z
    dsimp [sqNorm] at hs
    have hδeq : 4*δ=(coreRadius D) := by dsimp [δ]; ring
    nlinarith [length_nonneg z, (coreRadius_pos_of_third D) hthird]
  · intro i j hij hz
    have hm : pairLine D.center D.distinct i j ∈ curves :=
      Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩
    apply havoid _ hm
    apply (pairLine_contains_iff D.center D.distinct hij z).mpr
    change leftSide (D.center i) (D.center j) z = 0
    rwa [leftSide_relative]

def edgeAngle (z : Point) (i j : Fin D.m) : ℝ :=
  signedAngle (vsub (D.center i) z) (vsub (D.center j) z)

theorem edgeAngle_swap (z : Point) (i j : Fin D.m) :
    (edgeAngle D) z j i = -(edgeAngle D) z i j := signedAngle_swap _ _

theorem face_angular_nonneg {z : Point} (hz : (GenericAnchor D) z) (f : D.Face) :
    0 ≤ ∑ e ∈ f.positiveEdges, (edgeAngle D) z e.1 e.2 := by
  rw [positive_edges_sum]
  have hd := f.positive_labels
  have ha : 0 < cross
      (vsub (vsub (D.center f.positiveSecond) z) (vsub (D.center (f.labels 0)) z))
      (vsub (vsub (D.center f.positiveThird) z) (vsub (D.center (f.labels 0)) z)) := by
    have h := f.positive_orientation D.prepared.general_position.no_three
    convert h using 1
    dsimp [vsub, cross]
    ring
  rcases signed_triangle_turn ha
      (hz.2 _ _ hd.1) (hz.2 _ _ hd.2.1) (hz.2 _ _ hd.2.2.1.symm) with h | h
  · change 0 ≤ signedAngle _ _ + signedAngle _ _ + signedAngle _ _
    rw [h]
  · change 0 ≤ signedAngle _ _ + signedAngle _ _ + signedAngle _ _
    rw [h]
    positivity

theorem faceCarrier_left (f : D.Face) {e : Fin D.m × Fin D.m}
    (he : e ∈ f.positiveEdges) {z : Point} (hz : z ∈ (faceCarrier D) f) :
    0 ≤ leftSide (D.center e.1) (D.center e.2) z := by
  obtain ⟨hij, k, hik, hjk, hi, hj, hk, hpos⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.positive_edge_side D.prepared.general_position.no_three f e he
  have hf := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members f hij hik hjk hi hj hk
  have hsub : (faceCarrier D) f ⊆
      {x | 0 ≤ leftSide (D.center e.1) (D.center e.2) x} := by
    apply convexHull_min _ (leftSide_convex _ _)
    rintro _ ⟨l, hl, rfl⟩
    rw [hf] at hl
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · simp [leftSide, cross, vsub]
    · simp [leftSide, cross, vsub, mul_comm]
    · exact hpos.le
  exact hsub hz

theorem face_angular_full_turn {z : Point} (hz : (GenericAnchor D) z)
    (f : D.Face) (hf : z ∈ (faceCarrier D) f) :
    (∑ e ∈ f.positiveEdges, (edgeAngle D) z e.1 e.2) = 2*Real.pi := by
  have hpos (e : Fin D.m × Fin D.m) (he : e ∈ f.positiveEdges) :
      0 < cross (vsub (D.center e.1) z) (vsub (D.center e.2) z) := by
    have hnonneg := (faceCarrier_left D) f he hf
    rw [leftSide_relative] at hnonneg
    have hne := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.positive_edge_side
      D.prepared.general_position.no_three f e he).1
    exact lt_of_le_of_ne hnonneg (hz.2 _ _ hne).symm
  have hA := hpos (f.labels 0, f.positiveSecond)
    (by simp [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges])
  have hB := hpos (f.positiveSecond, f.positiveThird)
    (by simp [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges])
  have hC := hpos (f.positiveThird, f.labels 0)
    (by simp [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges])
  rw [positive_edges_sum]
  change signedAngle _ _ + signedAngle _ _ + signedAngle _ _ = _
  rw [signedAngle_of_pos hA, signedAngle_of_pos hB, signedAngle_of_pos hC]
  exact three_angles_eq_two_pi hA hB hC

include hthird in
theorem IIIboundary_angular_positive_of_third {z : Point} (hz : (GenericAnchor D) z) :
    0 < ∑ e ∈ (IIIboundary D), (edgeAngle D) z e.1 e.2 := by
  change 0 < ∑ e ∈ actualDirectedBoundary (IIIfaces D), (edgeAngle D) z e.1 e.2
  rw [actualDirectedBoundary_sum D.distinct D.prepared.general_position.no_three
    D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three
    (IIIfaces D) (fun e => (edgeAngle D) z e.1 e.2)
    (by intro e; exact (edgeAngle_swap D) z e.1 e.2)]
  obtain ⟨f, hf, hcarrier⟩ := (core_carrier_of_third D) hthird z hz.1.le
  have hfull := (face_angular_full_turn D) hz f hcarrier
  have hle : (∑ e ∈ f.positiveEdges, (edgeAngle D) z e.1 e.2) ≤
      ∑ g ∈ (IIIfaces D), ∑ e ∈ g.positiveEdges, (edgeAngle D) z e.1 e.2 :=
    Finset.single_le_sum (fun g _ => (face_angular_nonneg D) hz g) hf
  rw [hfull] at hle
  exact (by positivity : (0 : ℝ) < 2*Real.pi).trans_le hle

/-- An actual simple directed boundary cycle with positive angular
increment about a constructed generic point in the central disk.
-/
structure ActualAngularCycle where
  anchor : Point
  anchor_generic : (GenericAnchor D) anchor
  cycle : SimpleCycle (IIIboundary D)
  positive_angular_increment : 0 < ∑ i : Fin cycle.length,
    (edgeAngle D) anchor (cycle.vertex i) (cycle.vertex (finRotate cycle.length i))

include hthird in
theorem actual_angular_cycle_exists_of_third : Nonempty (ActualAngularCycle D) := by
  obtain ⟨z, hz⟩ := (exists_generic_anchor_of_third D) hthird
  obtain ⟨c, hc⟩ := exists_positive_weight_cycle (IIIboundary D) ((edgeAngle D) z)
    (IIIboundary_balanced D) ((IIIboundary_angular_positive_of_third D) hthird hz)
  exact ⟨⟨z, hz, c, hc⟩⟩

namespace ActualAngularCycle
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Radial.RadialStrictVoronoiCover (boundaryOwners interiorSites)

variable {D : RadialStrictVoronoiCover n R} (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

def support (i : Fin C.cycle.length) :
    (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualIIISupport D) (C.cycle.vertex i, C.cycle.vertex (finRotate C.cycle.length i)) :=
  Classical.choice ((DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_support D) _ (C.cycle.edge_mem i))

theorem vertex_is_interior (i : Fin C.cycle.length) :
    C.cycle.vertex i ∉ D.boundaryOwners :=
  ((DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_endpoints D) _ (C.cycle.edge_mem i)).1

theorem length_le_interior_sites : C.cycle.length ≤ D.interiorSites.card := by
  classical
  have hsub : Finset.univ.image C.cycle.vertex ⊆ D.interiorSites := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, C.vertex_is_interior i⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ C.cycle.vertex_injective] at h
  simpa using h

end ActualAngularCycle
end RadialStrictVoronoiCover

end
end DiskCovering.Geometry.UnitDiskVoronoi
