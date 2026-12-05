module

public import DiskCovering.N27.Lower.Classification.BoundarySupportOrder
public import DiskCovering.N27.Lower.Residual.PathDomain

@[expose] public section

/-! The common four-rod ball behind the adjacent-increment restriction.
Both original responsibility endpoints of three consecutive supports
belong to ONE ball centered at the middle original OII witness. The cap
is not inferred from pairwise circular distances. -/
namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi CentralPatchBoundary ShortPaths RelativeBoundaryAngle TwoLayerBoundaryCount
open Residual.PathDomain
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- An explicit four-rod path through the same two original faces. -/
theorem face_to_owner_endpoint_via_face (f g : C.Face)
    (v : Fin C.siteCount) (hvf : v ∈ f.val) (hvg : v ∈ g.val)
    (i : Fin C.ownerCycle.count) (hig : C.ownerCycle.owner i ∈ g.val)
    (side : Fin 2) :
    length (vsub (C.faceWitness f) (C.ownerEndpoint i side)) ≤ 4*C.coveringRadius := by
  have h0 := length_le_radius_of_sqDist_le C.radius_nonneg (C.faceWitness_rods f hvf)
  have h1 := length_le_radius_of_sqDist_le C.radius_nonneg (C.faceWitness_rods g hvg)
  have h2 := length_le_radius_of_sqDist_le C.radius_nonneg (C.faceWitness_rods g hig)
  have h3 := C.ownerEndpoint_length i side
  rw [length_vsub_swap (C.faceWitness g) (C.centers v)] at h1
  rw [length_vsub_swap (C.ownerEndpoint i side) (C.centers (C.ownerCycle.owner i))] at h3
  have ht0 := length_vsub_triangle (C.faceWitness f) (C.centers v) (C.ownerEndpoint i side)
  have ht1 := length_vsub_triangle (C.centers v) (C.faceWitness g) (C.ownerEndpoint i side)
  have ht2 := length_vsub_triangle (C.faceWitness g) (C.centers (C.ownerCycle.owner i))
    (C.ownerEndpoint i side)
  linarith only [h0,h1,h2,h3,ht0,ht1,ht2]

def supportWindowEdge (D : Data C.centers C.block) (j : Fin D.size) : Fin 3 → Fin D.size :=
  ![(finRotate D.size).symm j,j,finRotate D.size j]

theorem supportWindow_shared_label (D : Data C.centers C.block) (j : Fin D.size)
    (t : Fin 3) :
    ∃ v, v ∈ (D.outsideFace j).val ∧
      v ∈ (D.outsideFace (C.supportWindowEdge D j t)).val := by
  fin_cases t
  · refine ⟨D.vertex j,?_,?_⟩
    · rw [D.outside_vertices]; simp
    · change D.vertex j ∈ (D.outsideFace ((finRotate D.size).symm j)).val
      rw [D.outside_vertices,(finRotate D.size).apply_symm_apply j]
      simp
  · refine ⟨D.vertex j,?_,?_⟩
    · rw [D.outside_vertices]; simp
    · simp [supportWindowEdge,D.outside_vertices]
  · refine ⟨D.vertex (finRotate D.size j),?_,?_⟩
    · rw [D.outside_vertices]; simp
    · simp [supportWindowEdge,D.outside_vertices]

/-- Six occurrences are retained even when some physical owners or
anchors coincide. The point used as the ball center never changes. -/
theorem supportWindow_four_rods (D : Data C.centers C.block) (j : Fin D.size)
    (t : Fin 3) (side : Fin 2) :
    length (vsub (C.faceWitness (D.outsideFace j))
      (C.ownerEndpoint (C.supportCycleIndex D (C.supportWindowEdge D j t)) side)) ≤
        4*C.coveringRadius := by
  obtain ⟨v,hvf,hvg⟩ := C.supportWindow_shared_label D j t
  apply C.face_to_owner_endpoint_via_face (D.outsideFace j)
    (D.outsideFace (C.supportWindowEdge D j t)) v hvf hvg _ _ side
  rw [C.supportCycleIndex_label,D.outside_vertices]
  simp

def supportWindowAngle (D : Data C.centers C.block) (j : Fin D.size)
    (i : Fin 3 × Fin 2) : ℝ :=
  C.ownerPhase (endpoint (C.supportCycleIndex D (C.supportWindowEdge D j i.1)) i.2)

theorem supportWindow_point (D : Data C.centers C.block) (j : Fin D.size)
    (i : Fin 3 × Fin 2) :
    C.ownerEndpoint (C.supportCycleIndex D (C.supportWindowEdge D j i.1)) i.2 =
      unitPoint (C.supportWindowAngle D j i) := by
  simp only [ownerEndpoint,supportWindowAngle,ownerPhase,boundaryPoint,
    unitPoint,PolarChordDistance.polarPoint,one_mul]

/-- The actual six-anchor window has a single common closed cap of
angular width at most 12/5. All lifts are explicitly bound to the same
original anchors, including responsibility endpoints at the seam. -/
theorem supportWindow_common_cap (D : Data C.centers C.block) (j : Fin D.size) :
    ∃ phi : ℝ, ∃ lifted : (Fin 3 × Fin 2) → ℝ, ∀ i,
      unitPoint (lifted i) =
        C.ownerEndpoint (C.supportCycleIndex D (C.supportWindowEdge D j i.1)) i.2 ∧
      phi-6/5 ≤ lifted i ∧ lifted i ≤ phi+6/5 := by
  have hrad0 : (0 : ℝ) ≤ 4*upperRadius :=
    mul_nonneg (by norm_num) upperRadius_pos.le
  have hrad1 : 4*upperRadius < 1 := by linarith [upperRadius_lt_quarter]
  have hdist (i : Fin 3 × Fin 2) :
      sqDist (C.faceWitness (D.outsideFace j)) (unitPoint (C.supportWindowAngle D j i)) ≤
        (4*upperRadius)^2 := by
    rw [← C.supportWindow_point D j i]
    have hl := C.supportWindow_four_rods D j i.1 i.2
    have hn := length_nonneg (vsub (C.faceWitness (D.outsideFace j))
      (C.ownerEndpoint (C.supportCycleIndex D (C.supportWindowEdge D j i.1)) i.2))
    have he := length_sq (vsub (C.faceWitness (D.outsideFace j))
      (C.ownerEndpoint (C.supportCycleIndex D (C.supportWindowEdge D j i.1)) i.2))
    change _ = sqDist (C.faceWitness (D.outsideFace j))
      (C.ownerEndpoint (C.supportCycleIndex D (C.supportWindowEdge D j i.1)) i.2) at he
    have hscale : 4*C.coveringRadius ≤ 4*upperRadius := by linarith [C.below_upper]
    have hs := mul_self_le_mul_self hn (hl.trans hscale)
    nlinarith only [hs,he]
  obtain ⟨phi,lifted,hcap⟩ := common_ball_cap (1,0) (C.supportWindowAngle D j)
    (C.faceWitness (D.outsideFace j)) (4*upperRadius) hrad0 hrad1 hdist
  have hsmall : Real.arcsin (4*upperRadius) ≤ 6/5 := by
    have hs := (scalar_gates (2 : Fin 3)).2.2.1
    have hfloor : angleFloorQ (2 : Fin 3) = 12/5 := rfl
    rw [angleFloor,hfloor] at hs
    norm_num [pathLength] at hs
    apply (Real.arcsin_le_iff_le_sin
      (show 4*upperRadius ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith,hrad1.le⟩)
      (show (6/5 : ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
        ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩)).2
    exact hs.le
  refine ⟨phi,lifted,fun i => ⟨?_,?_,?_⟩⟩
  · exact (hcap i).1.trans (C.supportWindow_point D j i).symm
  · linarith [(hcap i).2.1]
  · linarith [(hcap i).2.2]




end
end DiskCovering.N27.Classification.ActualCompetitor
