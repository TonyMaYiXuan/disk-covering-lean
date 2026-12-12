module

public import DiskCovering.N29.Lower.Classification.ShellCone
public import DiskCovering.Geometry.Rod.PositiveCycle

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenRim
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm)
open Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell cell_distance_le unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary
open Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.UnitDiskVoronoi.VoronoiPatchWinding
open Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.Radial.BoundaryFaceOrientation Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} [NeZero n] {e : Fin n → Point} {ρ : ℝ}

/-- Each private disk outside the origin block has its private point outside
the open core. This applies to exterior deep sites as well as attachments. -/
theorem private_far (h : NormalizedCover e ρ) (hp : PrivateWitnesses e ρ)
    (hρ : ρ < 1/4) (root : InteriorVertex e) (hc : VoronoiCell e root.val (0,0))
    {i : Fin n} (hi : i ∉ originalBlock root) : 1-3*ρ ≤ length (e i) := by
  by_contra! hsmall
  obtain ⟨p,_,hpi,hother⟩ := hp i
  have hdist := length_le_radius_of_sqDist_le h.covering.1 hpi
  have ht := length_vsub_triangle p (e i) (0,0)
  rw [length_vsub_zero,length_vsub_zero] at ht
  let L := (length p+(1-2*ρ))/2
  have hL : 0 < L := by dsimp [L]; linarith [length_nonneg p]
  have hLp : length p ≤ L := by dsimp [L]; linarith
  have hR := h.covering.1
  have hx : p ∈ centralDisk L := by
    change sqNorm p ≤ L^2
    rw [← length_sq]
    exact pow_le_pow_left₀ (length_nonneg _) hLp 2
  let T := cutData root hc (deep_bypass h)
  have H := centralDisk_subset_region T h.covering hL (by dsimp [L]; linarith)
    (by dsimp [L]; linarith) (fun s hs => by linarith [shell_far h.covering hs]) hx
  have cover : p ∈ diskUnion e ρ (originalBlock root) := by
    rcases H with ⟨j,hj,hcell⟩ | ⟨_,j,hj,hpaid⟩
    · exact ⟨j,hj,cell_distance_le h.covering hcell⟩
    · exact ⟨j,(Finset.mem_inter.mp hj).1,hpaid⟩
  obtain ⟨j,hj,hpaid⟩ := cover
  exact (not_lt_of_ge hpaid) (hother j (fun eq => hi (eq ▸ hj)))

theorem exterior_far (h : NormalizedCover e ρ) (hp : PrivateWitnesses e ρ)
    (hρ : ρ < 1/4) (root : InteriorVertex e) (hc : VoronoiCell e root.val (0,0))
    (f : VoronoiFace e) (hf : f ∈ exteriorFaces e (originalBlock root))
    (i : Fin n) (hi : i ∈ f.val) : ρ < length (e i) := by
  by_cases hiQ : i ∈ originalBlock root
  · by_cases hs : i ∈ shellSites e
    · linarith [shell_far h.covering hs]
    · exfalso
      apply (Finset.mem_filter.mp hf).2
      intro j hj
      by_cases hij : i=j
      · simpa [← hij] using hiQ
      · exact block_deep_neighbors root (deep_bypass h) hiQ hs
          ⟨hij,f.witness,f.witness_mem h.no_three_collinear i hi,
            f.witness_mem h.no_three_collinear j hj⟩
  · linarith [private_far h hp hρ root hc hiQ]

/-- The entire oriented residual edge set has winding one even if it has
more than one connected component. -/
theorem rim_turn_one (h : NormalizedCover e ρ) (hp : PrivateWitnesses e ρ)
    (hρ : ρ < 1/4) (C : BoundaryCycle e) (root : InteriorVertex e)
    (hc : VoronoiCell e root.val (0,0)) :
    (∑ a ∈ rim e (originalBlock root), Geometry.Basic.SignedAngle.turn (e a.1) (e a.2)) = 1 := by
  let Q := originalBlock root
  let w := fun a : Fin n × Fin n => Geometry.Basic.SignedAngle.turn (e a.1) (e a.2)
  let F := exteriorFaces e Q
  let edges := fun f : VoronoiFace e => directedEdges (positiveTriangle f)
  have far (f) (hf : f ∈ F) (i) (hi : i ∈ f.val) : ρ < length (e i) :=
    exterior_far h hp hρ root hc f hf i hi
  have rev (a : Fin n × Fin n) (ha : a ∈ rim e Q) : a.swap ∈ allEdges F edges := by
    obtain ⟨g,o,ho,hval,hg⟩ := rim_outside_face h root (show (a.1,a.2) ∈ rim e Q from ha)
    refine Finset.mem_biUnion.mpr ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hg⟩
    intro H
    exact (mem_interiorSites.mp (originalBlock_subset root (H (by rw [hval]; simp)))) ho
  have partition := boundary_partition (faces e Q) (exteriorFaces e Q)
    (fun f => directedEdges (positiveTriangle f)) (edges_disjoint h Q) rev
  rw [face_partition Q,full_boundary_eq_outer C h (by linarith : ρ < 1/2)] at partition
  have p1 : boundaryEdges F edges = outerEdges C ∪ (rim e Q).image Prod.swap := partition.1
  have p2 : Disjoint (outerEdges C) ((rim e Q).image Prod.swap) := partition.2
  have neg : (∑ a ∈ (rim e Q).image Prod.swap,w a) = -(∑ a ∈ rim e Q,w a) := by
    rw [Finset.sum_image Prod.swap_injective.injOn,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have H := edge_turn_antisymm h F far a.swap (rev a ha)
    change w a.swap + w a = 0 at H
    linarith
  have hz := boundary_turn_zero h F far
  change (∑ a ∈ boundaryEdges F edges,w a)=0 at hz
  have ho : (∑ a ∈ outerEdges C,w a)=1 := outer_turn_one C h (by linarith)
  rw [p1,Finset.sum_union p2,ho,neg] at hz
  change (∑ a ∈ rim e Q,w a)=1
  linarith

/-- Retain a single injectively labelled positive circuit and its genuine
outside face on each edge. Every carrier refers to that same circuit. -/
structure Circuit (e : Fin n → Point) (Q : Finset (Fin n)) where
  C : SimpleCycle (rim e Q)
  member : ∀ i, C.vertex i ∈ Q ∩ shellSites e
  turn : 2*Real.pi ≤ ∑ i,signedIncrement (e (C.vertex i)) (e (C.vertex (finRotate C.length i)))
  face : Fin C.length → VoronoiFace e
  owner : Fin C.length → ↥(unitBoundaryCells e)
  vertices : ∀ i,(face i).val = {C.vertex i,C.vertex (finRotate C.length i),(owner i).val}

theorem circuit (h : NormalizedCover e ρ) (hp : PrivateWitnesses e ρ)
    (hρ : ρ < 1/4) (C : BoundaryCycle e) (root : InteriorVertex e)
    (hc : VoronoiCell e root.val (0,0)) : Nonempty (Circuit e (originalBlock root)) := by
  have sum := rim_turn_one h hp hρ C root hc
  obtain ⟨P,hP⟩ := exists_positive_weight_cycle (rim e (originalBlock root))
    (fun i j => Geometry.Basic.SignedAngle.turn (e i) (e j)) (rim_balanced h _) (by rw [sum]; norm_num)
  have H (i : Fin P.length) := (rim_shell_endpoints h root (P.edge_mem i)).1
  let z := fun i => e (P.vertex i)
  have hz (i : Fin P.length) : 0 < length (z i) := by
    have := shell_far h.covering (Finset.mem_inter.mp (H i)).2
    dsimp [z]; linarith
  have nz (i : Fin P.length) : z i ≠ (0,0) := by
    intro hi
    have hpos := hz i
    simp [hi,length,sqNorm] at hpos
  obtain ⟨w,hw⟩ := Real.Angle.coe_eq_zero_iff.mp
    (cycle_sum_coe_eq_zero (finRotate P.length) z nz)
  simp only [Geometry.Basic.SignedAngle.turn,← Finset.sum_div] at hP
  have pi2 : 0 < 2*Real.pi := by positivity
  have hval := (div_pos_iff_of_pos_right pi2).mp hP
  change 0 < ∑ i,Geometry.Basic.SignedAngle.value (z i) (z (finRotate P.length i)) at hval
  simp_rw [signed_value_eq_increment (hz _) (hz _)] at hval
  rw [zsmul_eq_mul] at hw
  have wpos : (0:ℝ) < (w:ℝ) := by
    apply (mul_pos_iff_of_pos_right pi2).mp
    simpa only [hw] using hval
  have wint : (0:ℤ)<w := by exact_mod_cast wpos
  have wone : (1:ℝ) ≤ (w:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ w by omega)
  have bound := mul_le_mul_of_nonneg_right wone pi2.le
  rw [one_mul,hw] at bound
  have out (i : Fin P.length) := rim_outside_face h root (P.edge_mem i)
  choose f o ho hv _hedge using out
  exact ⟨⟨P,H,bound,f,fun i => ⟨o i,ho i⟩,hv⟩⟩

end
end DiskCovering.N29.Lower.B15.Classification.FifteenRim
