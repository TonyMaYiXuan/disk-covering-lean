module

public import DiskCovering.N23.Lower.Classification.PhysicalBinding
public import DiskCovering.N23.Lower.Classification.SupportBudget
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding
public import DiskCovering.Geometry.CentralPatch.CentralPatchLinkDegree

@[expose] public section

/-! The complete central rim, on its original site labels, supplies the
cycle used by the capacity reduction. The exterior faces have zero turn;
their actual boundary partition gives exactly one turn around the rim.
Transport to a generic point merely fits the common angular-cycle API. -/
namespace DiskCovering.N23.Lower.Classification
open DiskCovering.Geometry.Basic (cross length length_nonneg sqNorm vsmul vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover length_vsmul_nonneg)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.Geometry.Rod.AngularHolonomy
open scoped BigOperators Classical
noncomputable section

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem oriented_face_edges (f : D.Face) :
    directedEdges (positiveTriangle f) = f.positiveEdges := by
  unfold positiveTriangle DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.positiveSecond
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.positiveThird DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.originalOrientation
  unfold orient
  split_ifs <;> rfl

theorem exterior_vertex_not_deep (f : D.Face) (hf : ¬ f.val ⊆ D.centralBlock)
    {i : Fin D.m} (hi : i ∈ f.val) : i ∉ deepSites D.center := by
  intro hid
  exact hf (DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover D.centralRoot
    (D.all_deep_in_centralBlock hid) (Finset.mem_sdiff.mp hid).2 f hi)

theorem exterior_vertex_radius (f : D.Face) (hf : ¬ f.val ⊆ D.centralBlock)
    {i : Fin D.m} (hi : i ∈ f.val) : D.rho < length (D.center i) := by
  by_cases ho : i ∈ unitBoundaryCells D.center
  · have hfar := boundary_center_far D.covering ho
    linarith [D.rho_quarter]
  · have hI : i ∈ interiorSites D.center := mem_interiorSites.mpr ho
    have hS : i ∈ shellSites D.center := by
      by_contra hn
      exact D.exterior_vertex_not_deep f hf hi (Finset.mem_sdiff.mpr ⟨hI, hn⟩)
    have hfar := shell_far D.covering hS
    linarith [D.rho_quarter]

theorem central_turn_one :
    (∑ i : Fin D.centralBoundary.size,
      DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (D.centralBoundary.vertex i))
        (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))) = 1 := by
  apply DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding.central_boundary_turn_one D.normalizedCover D.rho_half
    D.boundary D.centralBlock_interior D.centralBoundary
  intro f hf i hi
  exact D.exterior_vertex_radius f (Finset.mem_filter.mp hf).2 hi

theorem central_edge_III (i : Fin D.centralBoundary.size) :
    (D.centralBoundary.vertex i,
      D.centralBoundary.vertex (finRotate D.centralBoundary.size i)) ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary D) := by
  let f := D.centralBoundary.insideFace i
  let g := D.centralBoundary.outsideFace i
  have hf : f ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) := by
    apply ((DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) f).mpr
    intro j hj
    exact mem_interiorSites.mp (D.centralBlock_interior (D.centralBoundary.inside_subset i hj))
  have he : (D.centralBoundary.vertex i,
      D.centralBoundary.vertex (finRotate D.centralBoundary.size i)) ∈ f.positiveEdges := by
    rw [← D.oriented_face_edges f]
    exact D.centralBoundary.inside_edge i
  have hg : (D.centralBoundary.vertex (finRotate D.centralBoundary.size i),
      D.centralBoundary.vertex i) ∈ g.positiveEdges := by
    rw [← D.oriented_face_edges g]
    exact D.centralBoundary.outside_edge i
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨f, hf, he⟩, ?_⟩
  intro hreverse
  obtain ⟨g', hg', he'⟩ := Finset.mem_biUnion.mp hreverse
  have hgg : g' = g := positive_actual_edge_unique D.distinct
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three g' g _ he' hg
  rw [hgg] at hg'
  have ho : D.centralBoundary.support i ∈ g.val := by
    rw [D.centralBoundary.outside_vertices]
    simp
  exact ((DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) g).mp hg' _ ho (D.centralBoundary.support_outer i)

def centralSimpleCycle : SimpleCycle (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary D) where
  length := D.centralBoundary.size
  length_pos := by have h := D.centralBoundary.size_ge_three; omega
  vertex := D.centralBoundary.vertex
  vertex_injective := D.centralBoundary.vertex.injective
  edge_mem := D.central_edge_III

theorem central_signedAngle_eq (i : Fin D.centralBoundary.size) :
    DiskCovering.Geometry.Basic.SignedAngle.value (D.center (D.centralBoundary.vertex i))
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) =
    signedAngle (D.center (D.centralBoundary.vertex i))
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) := by
  let p := D.center (D.centralBoundary.vertex i)
  let q := D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))
  change DiskCovering.Geometry.Basic.SignedAngle.value p q = signedAngle p q
  have hz : length (0, 0) < 1 - 3 * D.rho := by
    simp only [length, sqNorm, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_add, Real.sqrt_zero]
    linarith [D.rho_third]
  have hzero (h : cross p q = 0) : DiskCovering.Geometry.Basic.VectorAngle.angle p q = 0 := by
    have hv (x : Point) : vsub x (0, 0) = x := Prod.ext (sub_zero _) (sub_zero _)
    have hres := (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycle_collinear_angle_zero D) D.centralSimpleCycle hz i
    simp only [hv] at hres
    exact hres h
  by_cases hp : 0 < cross p q
  · simp only [DiskCovering.Geometry.Basic.SignedAngle.value, signedAngle, hp, le_of_lt hp, ite_true]
  by_cases hn : cross p q < 0
  · simp only [DiskCovering.Geometry.Basic.SignedAngle.value, signedAngle, not_le_of_gt hn, hp, hn, ite_false, ite_true]
  have he : cross p q = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  simp only [DiskCovering.Geometry.Basic.SignedAngle.value, signedAngle, he, hzero he, le_refl, lt_irrefl,
    ite_true, ite_false]

theorem central_angular_full :
    (∑ i : Fin D.centralSimpleCycle.length,
      signedAngle (D.center (D.centralSimpleCycle.vertex i))
        (D.center (D.centralSimpleCycle.vertex (finRotate D.centralSimpleCycle.length i)))) =
      2 * Real.pi := by
  have hs := D.central_turn_one
  simp only [DiskCovering.Geometry.Basic.SignedAngle.turn, D.central_signedAngle_eq] at hs
  rw [← Finset.sum_div] at hs
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have he := (div_eq_iff hpi).mp hs
  rw [one_mul] at he
  exact he

def centralGenericAnchor : Point :=
  Classical.choose ((DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.exists_generic_anchor_of_third D) D.rho_third)

theorem centralGenericAnchor_spec : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.GenericAnchor D) D.centralGenericAnchor :=
  Classical.choose_spec ((DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.exists_generic_anchor_of_third D) D.rho_third)

theorem central_at_generic_positive :
    0 < ∑ i : Fin D.centralSimpleCycle.length,
      (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.edgeAngle D) D.centralGenericAnchor (D.centralSimpleCycle.vertex i)
        (D.centralSimpleCycle.vertex (finRotate D.centralSimpleCycle.length i)) := by
  let z := D.centralGenericAnchor
  have hz : length z < 1 - 3 * D.rho := by
    have h := D.centralGenericAnchor_spec.1
    dsimp [DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.coreRadius] at h
    linarith [D.rho_third]
  have inside (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      length (vsmul t z) < 1 - 3 * D.rho := by
    rw [length_vsmul_nonneg _ _ ht.1]
    have hm : t * length z ≤ 1 * length z :=
      mul_le_mul_of_nonneg_right ht.2 (length_nonneg z)
    rw [one_mul] at hm
    exact hm.trans_lt hz
  have hp : 0 < DiskCovering.Geometry.Rod.CycleWindingTransport.angleSum
      (fun i => D.center (D.centralSimpleCycle.vertex i)) (vsmul 0 z) := by
    have h := D.central_angular_full
    simp only [vsmul, zero_mul, DiskCovering.Geometry.Rod.CycleWindingTransport.angleSum, vsub, sub_zero]
    rw [h]
    positivity
  have h := DiskCovering.Geometry.Rod.CycleWindingTransport.two_pi_le_along_path
    (vertex := fun i => D.center (D.centralSimpleCycle.vertex i))
    (path := fun t => vsmul t z) (by fun_prop [vsmul])
    (fun t ht => (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycle_avoids_edges D) D.centralSimpleCycle (inside t ht)) hp
  have hs : (vsmul (1 : ℝ) z) = z := by ext <;> simp [vsmul]
  rw [hs] at h
  have : 0 < DiskCovering.Geometry.Rod.CycleWindingTransport.angleSum
      (fun i => D.center (D.centralSimpleCycle.vertex i)) z := by
    linarith [Real.pi_pos]
  exact this

/-- A concrete actual angular cycle whose vertex list is the complete
central boundary. The generic point is constructed, never a premise. -/
def centralAngularCycle : D.ActualAngularCycle where
  anchor := D.centralGenericAnchor
  anchor_generic := D.centralGenericAnchor_spec
  cycle := D.centralSimpleCycle
  positive_angular_increment := D.central_at_generic_positive

theorem centralAngularCycle_length : D.centralAngularCycle.cycle.length =
    D.centralShell.card := D.centralBoundary_size

theorem centralAngularCycle_support (i : Fin D.centralBoundary.size) :
    (D.centralAngularCycle.support i).owner = D.supportOwner i := by
  symm
  apply D.supportOwner_unique i (D.centralAngularCycle.support i).outside
  · rw [(D.centralAngularCycle.support i).outside_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · rw [(D.centralAngularCycle.support i).outside_eq]
    exact Finset.mem_insert_self _ _
  · rw [(D.centralAngularCycle.support i).outside_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem b13_central_eight_le (hB : D.B = 13) : 8 ≤ D.centralShell.card := by
  have h := D.centralAngularCycle.b13_eight_le hB
  rwa [D.centralAngularCycle_length] at h

theorem b13_central_cases (hB : D.B = 13) :
    (D.centralShell.card = 8 ∧ 1 ≤ D.centralDeep.card ∧
      D.centralDeep.card + D.outsideCentral.card ≤ 2) ∨
    (D.centralShell.card = 9 ∧ D.centralDeep.card = 1 ∧ D.outsideCentral.card = 0) := by
  have hs := D.b13_central_eight_le hB
  have hz := D.one_le_centralDeep
  have hsum := D.interior_split
  have hI := D.interior_count_range
  omega

end StrictVoronoiCover

end
end DiskCovering.N23.Lower.Classification
