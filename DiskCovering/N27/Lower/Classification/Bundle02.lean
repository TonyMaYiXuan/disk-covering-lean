module

public import DiskCovering.N27.Lower.Classification.CircleEight
public import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.N27.Lower.Classification.PhysicalPriceCover
public import DiskCovering.N27.Lower.Classification.Bundle01
public import DiskCovering.N27.Lower.Residual.CompetitorGeometry
public import DiskCovering.N27.Lower.Residual.PhaseClosure.Goals
public import DiskCovering.Geometry.Rod.ActualVoronoiRods
public import DiskCovering.N27.Lower.Residual.PathDomain
public import DiskCovering.N27.Lower.Classification.OneDeepFullStar
public import DiskCovering.N27.Lower.Classification.ShellArcData
public import DiskCovering.N27.Lower.Classification.ShortPathBounds

@[expose] public section

open DiskCovering.N27.Root (upperRadius_pos upperRadius_lt_quarter upperRadius)

section
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor

open DiskCovering.Geometry.CentralPatch.CentralBarrier

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

/-- Once the sharp shell bound is supplied, the finite census applies to
the four sets of actual labels. -/
theorem interfaceCounts_mem_parents_of_low_owner_shell
    (hlow : C.owners.card ≤ 15 → 9 ≤ C.interfaceShell.card) :
    C.interfaceCounts ∈ parents := by
  apply mem_parents_of_counts C.owners_range.1 C.owners_range.2
    _ C.blockDeep_pos C.actual_four_part_budget
  split_ifs with h
  · exact hlow h
  · exact C.interfaceShell_ge_eight

/-- Outside the census the counts are forced, and at least one of the
four outside labels is an actual deep site. -/
theorem actual_parent_or_eight_shell :
    C.interfaceCounts ∈ parents ∨
      (C.interfaceCounts = ⟨14, 8, 1, 4⟩ ∧
        ∃ i ∈ C.outsideBlock, i ∈ deepSites C.centers) := by
  by_cases hk : 9 ≤ C.interfaceShell.card
  · exact Or.inl (C.interfaceCounts_mem_parents_of_low_owner_shell fun _ => hk)
  by_cases hB : 15 < C.owners.card
  · exact Or.inl (C.interfaceCounts_mem_parents_of_low_owner_shell fun h => by omega)
  have hB' : C.owners.card ≤ 15 := by omega
  by_cases h15 : 15 ≤ C.owners.card
  · exact False.elim (hk (C.nine_shell_of_boundary (C.boundary_of_fifteen_le h15) hB'))
  have hnotDeep : ¬ (∀ i ∈ deepSites C.centers, i ∈ C.block) := by
    intro hdeep
    exact hk (C.nine_shell_of_boundary (C.centralBoundary hdeep) hB')
  have hfewer : ¬ C.nonowners.card < C.block.card + 4 :=
    fun h => hnotDeep (C.all_deep_in_block_of_count h)
  have hb := C.owners_range.1
  have hs := C.interfaceShell_ge_eight
  have hd := C.blockDeep_pos
  have hblock := C.interfaceShell_add_deep
  have hsplit := C.block_add_outside
  have hbudget := C.actual_four_part_budget
  right
  refine ⟨?_, ?_⟩
  · unfold interfaceCounts
    congr 1 <;> omega
  · push Not at hnotDeep
    obtain ⟨i, hi, hout⟩ := hnotDeep
    exact ⟨i, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1, hout⟩, hi⟩

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! A single owner-cycle index for every actual shell support. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N27.Lower.Classification.ShortPaths
open scoped Classical
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

def supportCycleIndex (i : Fin D.size) : Fin C.ownerCycle.count :=
  C.ownerCycleEquiv.symm (C.boundarySupportOwner D i)

theorem supportCycleIndex_label (i : Fin D.size) :
    C.ownerCycle.owner (C.supportCycleIndex D i) = D.support i := by
  have h := C.cycleOwnerIndex_label (C.supportCycleIndex D i)
  change C.ownerEnumeration (C.ownerCycleEquiv (C.supportCycleIndex D i)) = _ at h
  dsimp only [supportCycleIndex] at h
  rw [Equiv.apply_symm_apply] at h
  rw [C.boundarySupportOwner_label D i] at h
  exact h.symm

theorem supportCycleIndex_injective (hk : D.size = 9) (hb : C.owners.card = 14) :
    Function.Injective (C.supportCycleIndex D) := by
  intro i j hij
  apply C.nine_shell_physical_support_injective D hk hb
  rw [← C.supportCycleIndex_label D i, ← C.supportCycleIndex_label D j, hij]

theorem supportCycleIndex_neighbor_span (i : Fin D.size) :
    cyclicSpan (C.supportCycleIndex D i) (C.supportCycleIndex D (finRotate D.size i)) ≤
      C.owners.card - 12 := by
  apply C.owner_common_neighbor_span
    (v := D.vertex (finRotate D.size i))
  · rw [C.supportCycleIndex_label D i]
    exact C.central_support_right_adj D i
  · rw [C.supportCycleIndex_label D (finRotate D.size i)]
    obtain ⟨hne,p,ha,hb⟩ := C.central_support_left_adj D (finRotate D.size i)
    exact ⟨Ne.symm hne,p,hb,ha⟩

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-!
Compatibility outlets for the original actual parent partition.

`ParentModel` supplies the actual counts and `ActualParents` proves the
original eight-shell alternative, including its outside deep site.
This module adds the two arithmetic specializations;
it neither redeclares the actual counts nor changes their physical labels.
-/

namespace DiskCovering.N27.Lower.Classification

namespace ActualCompetitor

/-- The finite bridge for the actual-label partition.  The sharp geometric
shell bound remains visible in the statement until its continuous proof is
supplied; this is not an unconditional classification of all covers. -/
theorem interfaceCounts_mem_parents_of_shell_bound {R : ℝ} (C : ActualCompetitor R)
    (hshell : (if C.owners.card ≤ 15 then 9 else 8) ≤ C.interfaceShell.card) :
    C.interfaceCounts ∈ parents :=
  mem_parents_of_counts C.owners_range.1 C.owners_range.2 hshell
    C.blockDeep_pos C.actual_four_part_budget

/-- The B = 16, 17, 18 cardinal branches already reach their exact parent
counts.  A later geometric mesh still has to transport these original labels
to the phase libraries. -/
theorem interfaceCounts_mem_parents_of_sixteen_le {R : ℝ} (C : ActualCompetitor R)
    (howners : 16 ≤ C.owners.card) : C.interfaceCounts ∈ parents := by
  apply C.interfaceCounts_mem_parents_of_shell_bound
  simpa [show ¬ C.owners.card ≤ 15 by omega] using C.interfaceShell_ge_eight

end ActualCompetitor




end DiskCovering.N27.Lower.Classification
end

section
/-! Four-parent physical interface. Owners, shell sites, deep sites, original
OII faces, witnesses and responsibility anchors are extracted from ONE C.
This module supplies no unproved ordering or outer-fan field. -/
namespace DiskCovering.N27.Lower.Classification.ActualPhaseNetwork
open DiskCovering.Geometry.Basic (sqNorm)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N27.Lower.Classification.ActualCompetitor
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

abbrev Inner := Fin (D.size + C.blockDeep.card)
abbrev Label := Fin (C.ownerCycle.count + (D.size + C.blockDeep.card))

def site : Label C D → Fin C.siteCount :=
  Fin.addCases C.ownerCycle.owner (DiskCovering.N27.Lower.Classification.CentralBlockLabels.site C D)

def ownerLabel (i : Fin C.ownerCycle.count) : Label C D :=
  i.castAdd (D.size + C.blockDeep.card)

def shellLabel (j : Fin D.size) : Label C D :=
  Fin.natAdd C.ownerCycle.count (j.castAdd C.blockDeep.card)

def deepLabel (j : Fin C.blockDeep.card) : Label C D :=
  Fin.natAdd C.ownerCycle.count (Fin.natAdd D.size j)

@[simp] theorem site_owner (i : Fin C.ownerCycle.count) :
    site C D (ownerLabel C D i) = C.ownerCycle.owner i := by
  simp only [site, ownerLabel, Fin.addCases_left]

@[simp] theorem site_shell (j : Fin D.size) :
    site C D (shellLabel C D j) = D.vertex j := by
  simp only [site, shellLabel, Fin.addCases_right, DiskCovering.N27.Lower.Classification.CentralBlockLabels.site_shell]

@[simp] theorem site_deep (j : Fin C.blockDeep.card) :
    site C D (deepLabel C D j) = DiskCovering.N27.Lower.Classification.CentralBlockLabels.deep C j := by
  simp only [site, deepLabel, Fin.addCases_right, DiskCovering.N27.Lower.Classification.CentralBlockLabels.site_deep]

theorem owner_mem (i : Fin C.ownerCycle.count) : C.ownerCycle.owner i ∈ C.owners :=
  (C.ownerCycle_exact _).mpr ⟨i, rfl⟩

theorem inner_not_owner (i : Inner C D) : DiskCovering.N27.Lower.Classification.CentralBlockLabels.site C D i ∉ C.owners :=
  mem_interiorSites.mp (C.block_subset_nonowners (DiskCovering.N27.Lower.Classification.CentralBlockLabels.site_mem C D i))

theorem site_injective : Function.Injective (site C D) := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro i j
    refine Fin.addCases ?_ ?_ j
    · intro j he
      simp only [site, Fin.addCases_left] at he
      exact congrArg (Fin.castAdd _) (C.ownerCycle.owner_injective he)
    · intro j he
      simp only [site, Fin.addCases_left, Fin.addCases_right] at he
      exact (inner_not_owner C D j (he ▸ owner_mem C i)).elim
  · intro i j
    refine Fin.addCases ?_ ?_ j
    · intro j he
      simp only [site, Fin.addCases_left, Fin.addCases_right] at he
      exact (inner_not_owner C D i (he.symm ▸ owner_mem C j)).elim
    · intro j he
      simp only [site, Fin.addCases_right] at he
      exact congrArg (Fin.natAdd C.ownerCycle.count) (DiskCovering.N27.Lower.Classification.CentralBlockLabels.site_injective C D he)

theorem site_surjective (ha : C.outsideBlock.card = 0) : Function.Surjective (site C D) := by
  intro j
  by_cases ho : j ∈ C.owners
  · obtain ⟨i, hi⟩ := (C.ownerCycle_exact j).mp ho
    exact ⟨ownerLabel C D i, (site_owner C D i).trans hi⟩
  · obtain ⟨i, hi⟩ := DiskCovering.N27.Lower.Classification.CentralBlockLabels.exists_site C D
      (C.noOutside_nonowner_mem_block ha (mem_interiorSites.mpr ho))
    refine ⟨Fin.natAdd C.ownerCycle.count i, ?_⟩
    simpa only [site, Fin.addCases_right] using hi

theorem size_eq_siteCount (ha : C.outsideBlock.card = 0) :
    C.ownerCycle.count + (D.size + C.blockDeep.card) = C.siteCount := by
  have hs : D.size = C.interfaceShell.card := D.size_eq_shell_card
  have hp := C.interfaceShell_add_deep
  have ho := C.block_add_outside
  have hn : C.owners.card + C.nonowners.card = C.siteCount :=
    boundary_card_add_interior_card C.centers
  rw [C.ownerCycle_count, hs]
  omega

def center : Label C D → Point := C.centers ∘ site C D

def oiiFace (j : Fin D.size) : C.Face := D.outsideFace j

/-- The same actual support index appears in every occurrence of its owner. -/
theorem oii_labels (j : Fin D.size) :
    (oiiFace C D j).val =
      {site C D (shellLabel C D j), site C D (shellLabel C D (finRotate D.size j)),
        site C D (ownerLabel C D (C.supportCycleIndex D j))} := by
  simp only [oiiFace, site_shell, site_owner, C.supportCycleIndex_label,
    D.outside_vertices]

theorem oii_common_witness (j : Fin D.size) :
    ∀ a ∈ (oiiFace C D j).val,
      sqDist (C.faceWitness (oiiFace C D j)) (C.centers a) ≤ C.coveringRadius ^ 2 :=
  fun _ ha => C.faceWitness_rods _ ha

def anchor (i : Fin C.ownerCycle.count) : Point := C.ownerCycle.switch i

theorem anchor_unit (i : Fin C.ownerCycle.count) : sqNorm (anchor C i) = 1 :=
  C.ownerCycle.switch_unit i

theorem anchor_two_rods (i : Fin C.ownerCycle.count) :
    sqDist (anchor C i) (center C D (ownerLabel C D i)) ≤ C.coveringRadius ^ 2 ∧
      sqDist (anchor C i) (center C D (ownerLabel C D (C.ownerCycle.next i))) ≤
        C.coveringRadius ^ 2 := by
  simpa only [anchor, center, Function.comp_apply, site_owner] using
    (DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.ownerCycle) C.covers_actual i

/-- Bind this physical interface to the already accepted continuous phase
coordinates. The equality includes the wrap-around responsibility switch. -/
theorem anchor_competitorGeometry {n : ℕ} (hcount : C.ownerCycle.count = n+1)
    (i : Fin (n+1)) :
    anchor C (Residual.CompetitorGeometry.cycleIndex C hcount i) =
      Residual.CompetitorGeometry.anchor C hcount i := rfl

theorem owner_competitorGeometry {n : ℕ} (hcount : C.ownerCycle.count = n+1)
    (i : Fin (n+1)) :
    site C D (ownerLabel C D (Residual.CompetitorGeometry.cycleIndex C hcount i)) =
      Residual.CompetitorGeometry.owner C hcount i := by
  exact site_owner C D _

def site27 (h : C.ownerCycle.count + (D.size + C.blockDeep.card) = 27) :
    Fin 27 → Fin C.siteCount := site C D ∘ Fin.cast h.symm

theorem site27_injective (h : C.ownerCycle.count + (D.size + C.blockDeep.card) = 27) :
    Function.Injective (site27 C D h) :=
  (site_injective C D).comp (finCongr h.symm).injective

theorem site27_surjective (h : C.ownerCycle.count + (D.size + C.blockDeep.card) = 27)
    (ha : C.outsideBlock.card = 0) : Function.Surjective (site27 C D h) := by
  intro j
  obtain ⟨i,hi⟩ := site_surjective C D ha j
  refine ⟨Fin.cast h i,?_⟩
  have he : Fin.cast h.symm (Fin.cast h i) = i := Fin.ext rfl
  simpa only [site27,Function.comp_apply,he] using hi

/-- The complete physical 27-label map is one equivalence. Any central
catalogue relabeling is pulled back through this equivalence once, rather
than choosing a new physical center independently for each occurrence. -/
def site27Equiv (h : C.ownerCycle.count + (D.size + C.blockDeep.card) = 27)
    (ha : C.outsideBlock.card = 0) : Fin 27 ≃ Fin C.siteCount :=
  Equiv.ofBijective (site27 C D h)
    ⟨site27_injective C D h,site27_surjective C D h ha⟩

/-- All four requested count tuples induce the same 27-label interface. -/
theorem four_parent_size (p : ParentDomain)
    (hp : p = Residual.PhaseClosure.Goals.first ∨ p = Residual.PhaseClosure.Goals.second ∨
      p = Residual.PhaseClosure.Goals.third ∨ p = Residual.PhaseClosure.Goals.fourth)
    (h : Residual.PhaseClosure.Goals.InParent C p) :
    C.ownerCycle.count + (D.size + C.blockDeep.card) = 27 := by
  have hs : D.size = C.interfaceShell.card := D.size_eq_shell_card
  rw [C.ownerCycle_count, hs]
  obtain ⟨hB, hk, hd, _⟩ := h
  rw [hB, hk, hd]
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

end
end DiskCovering.N27.Lower.Classification.ActualPhaseNetwork
end

section
/-! The common four-rod ball behind the adjacent-increment restriction.
Both original responsibility endpoints of three consecutive supports
belong to ONE ball centered at the middle original OII witness. The cap
is not inferred from pairwise circular distances. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N27.Lower.Classification.ShortPaths DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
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
    unitPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,one_mul]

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
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-!
# Original-label face transport for the central block

Two actual neighbors in the block force any nonowner into the block.  Hence
an actual face across two block vertices has an owner as its third vertex
whenever that vertex is outside the block.  The same face witness gives the
three rods and the whole straight-edge barrier.  No proposed mesh or extra
empty-circle hypothesis is supplied.

Constructing a simple oriented shell whose consecutive edges have these
outside faces remains a separate geometric task.
-/

namespace DiskCovering.N27.Lower.Classification
open DiskCovering.Geometry.Basic (blend length length_vsub_swap length_vsub_triangle)
namespace ActualCompetitor

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

theorem root_noncut : Combinatorics.RootBlock.NonCut (adj C.centers) C.root := by
  apply DiskCovering.Geometry.CentralPatch.CentralRootBlock.deep_bypass C.prepared.normalizedCover C.root
  exact (Finset.mem_sdiff.mp C.originLabel_deep).2

/-- Deleting any one original nonowner leaves any two surviving block
vertices connected in the original nonowner graph.  The statement names
that ambient graph explicitly; an induced simple-shell realization is not
being silently supplied by it. -/
theorem block_pair_avoids (i j s : InteriorVertex C.centers)
    (hi : i.val ∈ C.block) (hj : j.val ∈ C.block)
    (hsi : s ≠ i) (hsj : s ≠ j) :
    Combinatorics.RootBlock.Avoid (adj C.centers) s i j := by
  have hi' := (Combinatorics.RootBlock.mem_block (adj C.centers)).mp ((mem_originalBlock C.root i).mp hi)
  have hj' := (Combinatorics.RootBlock.mem_block (adj C.centers)).mp ((mem_originalBlock C.root j).mp hj)
  by_cases hs : s = C.root
  · subst s
    exact C.root_noncut i j hsi.symm hsj.symm
      ((Combinatorics.RootBlock.reachable_symm (adj C.centers) (adj_symm C.centers) hi'.1).trans hj'.1)
  · exact ((hi'.2 s hs hsi).symm (adj C.centers) (adj_symm C.centers)).trans
      (adj C.centers) (hj'.2 s hs hsj)

theorem block_closed_under_two_neighbors {i j k : Fin C.siteCount}
    (hi : i ∈ C.block) (hj : j ∈ C.block) (hij : i ≠ j)
    (hk : k ∈ C.nonowners)
    (hki : VoronoiAdjacent C.centers k i) (hkj : VoronoiAdjacent C.centers k j) :
    k ∈ C.block := by
  classical
  let vi : InteriorVertex C.centers := ⟨i, C.block_subset_nonowners hi⟩
  let vj : InteriorVertex C.centers := ⟨j, C.block_subset_nonowners hj⟩
  let vk : InteriorVertex C.centers := ⟨k, hk⟩
  have hvi : vi ∈ Combinatorics.RootBlock.block (adj C.centers) C.root :=
    (mem_originalBlock C.root vi).mp hi
  have hvj : vj ∈ Combinatorics.RootBlock.block (adj C.centers) C.root :=
    (mem_originalBlock C.root vj).mp hj
  have hvij : vi ≠ vj := fun he => hij (congrArg Subtype.val he)
  exact (mem_originalBlock C.root vk).mpr
    (Combinatorics.RootBlock.mem_of_two_neighbors (adj C.centers) (adj_symm C.centers)
      hvi hvj hvij hki hkj)

theorem outside_neighbor_unique {i j k : Fin C.siteCount}
    (hi : i ∈ C.block) (hj : j ∈ C.block)
    (hk : k ∈ C.nonowners) (hkout : k ∉ C.block)
    (hki : VoronoiAdjacent C.centers k i) (hkj : VoronoiAdjacent C.centers k j) :
    i = j := by
  by_contra hij
  exact hkout (C.block_closed_under_two_neighbors hi hj hij hk hki hkj)

theorem face_adjacency (f : C.Face) {i j : Fin C.siteCount}
    (hi : i ∈ f.val) (hj : j ∈ f.val) (hij : i ≠ j) :
    VoronoiAdjacent C.centers i j :=
  ⟨hij, C.faceWitness f, C.faceWitness_nearest f hi, C.faceWitness_nearest f hj⟩

/-- The external third site is a true boundary owner.  This is not the
radial condition `length center ≥ 1-U` substituted for owner membership. -/
theorem external_face_third_is_owner (f : C.Face) {i j k : Fin C.siteCount}
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hkf : k ∈ f.val)
    (hi : i ∈ C.block) (hj : j ∈ C.block) (hij : i ≠ j)
    (hkout : k ∉ C.block) : k ∈ C.owners := by
  classical
  by_contra hkowner
  have hk : k ∈ C.nonowners := mem_interiorSites.mpr hkowner
  have hki : k ≠ i := by
    intro he
    exact hkout (he.symm ▸ hi)
  have hkj : k ≠ j := by
    intro he
    exact hkout (he.symm ▸ hj)
  exact hkout (C.block_closed_under_two_neighbors hi hj hij hk
    (C.face_adjacency f hkf hif hki) (C.face_adjacency f hkf hjf hkj))

theorem faceWitness_empty (f : C.Face) {i : Fin C.siteCount} (hi : i ∈ f.val)
    (j : Fin C.siteCount) :
    sqDist (C.faceWitness f) (C.centers i) ≤ sqDist (C.faceWitness f) (C.centers j) :=
  (C.faceWitness_nearest f hi).2 j

theorem faceWitness_far_of_owner (f : C.Face) {o : Fin C.siteCount}
    (hof : o ∈ f.val) (ho : o ∈ C.owners) :
    1 - 2 * C.coveringRadius ≤ length (C.faceWitness f) := by
  have hfar := C.owner_far ho
  have hnear := length_le_radius_of_sqDist_le C.radius_nonneg (C.faceWitness_rods f hof)
  have htriangle := length_vsub_triangle (C.centers o) (C.faceWitness f) (0, 0)
  rw [length_vsub_zero, length_vsub_zero,
    length_vsub_swap (C.centers o) (C.faceWitness f)] at htriangle
  linarith

theorem face_edge_far_of_owner (f : C.Face) {i j o : Fin C.siteCount}
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hof : o ∈ f.val) (ho : o ∈ C.owners)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - 3 * C.coveringRadius ≤ length (blend t (C.centers i) (C.centers j)) := by
  have hci : sqDist (C.centers i) (C.faceWitness f) ≤ C.coveringRadius ^ 2 := by
    have he : sqDist (C.centers i) (C.faceWitness f) =
        sqDist (C.faceWitness f) (C.centers i) := by unfold sqDist; ring
    rw [he]
    exact C.faceWitness_rods f hif
  have hcj : sqDist (C.centers j) (C.faceWitness f) ≤ C.coveringRadius ^ 2 := by
    have he : sqDist (C.centers j) (C.faceWitness f) =
        sqDist (C.faceWitness f) (C.centers j) := by unfold sqDist; ring
    rw [he]
    exact C.faceWitness_rods f hjf
  have hnear := length_le_radius_of_sqDist_le C.radius_nonneg
    (DiskCovering.Geometry.CentralPatch.StarBoundaryCover.disk_blend ht0 ht1 hci hcj)
  have hfar := C.faceWitness_far_of_owner f hof ho
  have htriangle := length_vsub_triangle (C.faceWitness f)
    (blend t (C.centers i) (C.centers j)) (0, 0)
  rw [length_vsub_zero, length_vsub_zero,
    length_vsub_swap (C.faceWitness f) (blend t (C.centers i) (C.centers j))] at htriangle
  linarith

theorem external_face_edge_barrier (f : C.Face) {i j k : Fin C.siteCount}
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hkf : k ∈ f.val)
    (hi : i ∈ C.block) (hj : j ∈ C.block) (hij : i ≠ j) (hkout : k ∉ C.block)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    upperRadius < length (blend t (C.centers i) (C.centers j)) := by
  have ho := C.external_face_third_is_owner f hif hjf hkf hi hj hij hkout
  have hfar := C.face_edge_far_of_owner f hif hjf hkf ho ht0 ht1
  linarith [C.below_upper, upperRadius_lt_quarter]

theorem nonowner_degree {i : Fin C.siteCount} (hi : i ∈ C.nonowners) :
    4 ≤ (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers i).card :=
  DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four C.prepared.normalizedCover
    C.prepared.private_points i (mem_interiorSites.mp hi)

theorem outsideBlock_card_le {b : ℕ} (hb : b ≤ C.owners.card) :
    C.outsideBlock.card ≤ 18 - b := by
  have hbudget := C.actual_budget
  have hparts := C.block_add_outside
  have hblock := C.block_card_ge_nine
  omega

theorem outsideBlock_is_shell_of_fifteen_le (hb : 15 ≤ C.owners.card) :
    C.outsideBlock ⊆ shellSites C.centers := by
  intro i hi
  have hiparts := Finset.mem_sdiff.mp hi
  by_contra hnot
  exact hiparts.2 (C.all_deep_in_block_of_fifteen_le hb
    (Finset.mem_sdiff.mpr ⟨hiparts.1, hnot⟩))

end
end ActualCompetitor




end DiskCovering.N27.Lower.Classification
end

section
/-! The single-deep grammar is interpreted through the SAME common physical
labeling as all four phase parents. The only change of index is the equality
`blockDeep.card = 1`; the actual centers and original face witnesses do not
change. In particular no second source-dependent owner map is introduced. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepPhysicalLabels

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

def innerIndex (hd : C.blockDeep.card = 1) :
    Fin (D.size+1) → Fin (D.size+C.blockDeep.card) := Fin.cast (by omega)

theorem innerIndex_injective (hd : C.blockDeep.card = 1) :
    Function.Injective (innerIndex C D hd) := by
  intro a b he
  apply Fin.ext
  exact congrArg (fun i : Fin (D.size+C.blockDeep.card) => i.val) he

theorem unique_numbered_deep (hd : C.blockDeep.card = 1)
    (j : Fin C.blockDeep.card) : DiskCovering.N27.Lower.Classification.CentralBlockLabels.deep C j = C.originLabel := by
  have hj := DiskCovering.N27.Lower.Classification.CentralBlockLabels.deep_mem C j
  rw [C.oneDeep_blockDeep_eq_singleton hd, Finset.mem_singleton] at hj
  exact hj

/-- Every central grammar index is the corresponding common interface
index. This includes the unique deep label and the last shell label. -/
theorem inner_site_binding (hd : C.blockDeep.card = 1) (i : Fin (D.size+1)) :
    DiskCovering.N27.Lower.Classification.CentralBlockLabels.site C D (innerIndex C D hd i) = DiskCovering.N27.Lower.Classification.OneDeepGrammar.site C D i := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    have hi : innerIndex C D hd (j.castAdd 1) = j.castAdd C.blockDeep.card := by
      apply Fin.ext
      rfl
    rw [hi, DiskCovering.N27.Lower.Classification.CentralBlockLabels.site_shell, DiskCovering.N27.Lower.Classification.OneDeepGrammar.site_shell]
  · intro j
    let j' : Fin C.blockDeep.card := Fin.cast hd.symm j
    have hi : innerIndex C D hd (Fin.natAdd D.size j) = Fin.natAdd D.size j' := by
      apply Fin.ext
      rfl
    rw [hi, DiskCovering.N27.Lower.Classification.CentralBlockLabels.site_deep, DiskCovering.N27.Lower.Classification.OneDeepGrammar.site_root]
    exact unique_numbered_deep C hd j'

theorem common_physical_binding (hd : C.blockDeep.card = 1) (i : Fin (D.size+1)) :
    DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site C D
      (Fin.natAdd C.ownerCycle.count (innerIndex C D hd i)) =
        DiskCovering.N27.Lower.Classification.OneDeepGrammar.site C D i := by
  simpa only [DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site, Fin.addCases_right] using
    inner_site_binding C D hd i

theorem common_center_binding (hd : C.blockDeep.card = 1) (i : Fin (D.size+1)) :
    DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.center C D
      (Fin.natAdd C.ownerCycle.count (innerIndex C D hd i)) =
        C.centers (DiskCovering.N27.Lower.Classification.OneDeepGrammar.site C D i) :=
  congrArg C.centers (common_physical_binding C D hd i)

theorem common_adjacency_binding (hd : C.blockDeep.card = 1)
    (i j : Fin (D.size+1)) :
    DiskCovering.N27.Lower.Classification.OneDeepGrammar.adj (DiskCovering.N27.Lower.Classification.OneDeepShellOrder.Neighbors C D)
      (DiskCovering.N27.Lower.Classification.OneDeepGrammar.actualChords C D) i j = true ↔
      VoronoiAdjacent C.centers
        (DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site C D
          (Fin.natAdd C.ownerCycle.count (innerIndex C D hd i)))
        (DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site C D
          (Fin.natAdd C.ownerCycle.count (innerIndex C D hd j))) := by
  rw [common_physical_binding C D hd i, common_physical_binding C D hd j]
  exact DiskCovering.N27.Lower.Classification.OneDeepGrammar.actual_adj C D i j




end
end DiskCovering.N27.Lower.Classification.OneDeepPhysicalLabels
end

section
/-! Actual support anchors cannot all lie in a closed semicircle.
This excludes the long-jump alternative AFTER a cyclic support lift has
been constructed, including B17's delta=12 / six-owner complement.
No support ordering, annulus, or Jordan theorem is assumed here. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.Basic (blend dot length length_nonneg length_sq length_vsub_triangle sqNorm vsmul vsub)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N27.Lower.Classification.ActualPhaseNetwork
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

private theorem distance_swap (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

/-- Every point of a supported shell edge is within three original rods
of the chosen original responsibility switch of that same owner. -/
theorem shell_segment_anchor_distance (j : Fin D.size) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    length (vsub (blend t (C.centers (D.vertex j))
      (C.centers (D.vertex (finRotate D.size j))))
      (DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.anchor C (C.supportCycleIndex D j))) ≤ 3*C.coveringRadius := by
  let p := blend t (C.centers (D.vertex j)) (C.centers (D.vertex (finRotate D.size j)))
  let w := C.faceWitness (D.outsideFace j)
  let o := C.centers (D.support j)
  let q := DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.anchor C (C.supportCycleIndex D j)
  obtain ⟨hwo, hwa, hwb⟩ := C.boundarySupport_three_rods D j
  have hpw : sqDist p w ≤ C.coveringRadius^2 :=
    DiskCovering.Geometry.CentralPatch.DiskRayCone.blend_in_disk ht0 ht1
      (by simpa only [w, distance_swap] using hwa)
      (by simpa only [w, distance_swap] using hwb)
  have how : sqDist o w ≤ C.coveringRadius^2 := by
    simpa only [o, w, distance_swap] using hwo
  have hpo : sqDist p o ≤ (2*C.coveringRadius)^2 := by
    have h := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hpw how
    nlinarith only [h]
  have hqo : sqDist q o ≤ C.coveringRadius^2 := by
    have h := (DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.anchor_two_rods C D (C.supportCycleIndex D j)).1
    simpa only [DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.center, Function.comp_apply,
      DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.site_owner, C.supportCycleIndex_label, q, o] using h
  have hlpo := length_le_radius_of_sqDist_le (by linarith [C.radius_nonneg] :
    0 ≤ 2*C.coveringRadius) hpo
  have hloq := length_le_radius_of_sqDist_le C.radius_nonneg
    (show sqDist o q ≤ C.coveringRadius^2 by rw [distance_swap]; exact hqo)
  have htriangle := length_vsub_triangle p o q
  change length (vsub p q) ≤ 3*C.coveringRadius
  linarith only [hlpo, hloq, htriangle]

/-- Use the missed ray to rule out a closed hemisphere of ORIGINAL
support anchors. Equality in the hemisphere condition is retained. -/
theorem support_anchors_not_in_closed_hemisphere (u : Point) (hu : sqNorm u = 1)
    (hall : ∀ j : Fin D.size,
      dot (DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.anchor C (C.supportCycleIndex D j)) u ≤ 0) : False := by
  obtain ⟨j, t, ht0, ht1, s, hs, hp⟩ := C.actualShell_ray_hit D u hu
  let q := DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.anchor C (C.supportCycleIndex D j)
  have hq : sqNorm q = 1 := DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.anchor_unit C _
  have hdot : dot q u ≤ 0 := hall j
  have hlen := C.shell_segment_anchor_distance D j ht0 ht1
  rw [hp] at hlen
  have hid : sqDist (vsmul s u) q = s^2*sqNorm u-2*s*dot q u+sqNorm q := by
    unfold sqDist vsmul sqNorm dot
    ring
  have hlower : 1 ≤ sqDist (vsmul s u) q := by
    rw [hid, hu, hq]
    nlinarith [sq_nonneg s, mul_nonpos_of_nonneg_of_nonpos hs.le hdot]
  have hsquare : length (vsub (vsmul s u) q)^2 = sqDist (vsmul s u) q :=
    length_sq _
  have hnonneg := length_nonneg (vsub (vsmul s u) q)
  have hsmall : 3*C.coveringRadius < 1 := by
    linarith [C.below_upper, upperRadius_lt_quarter]
  change length (vsub (vsmul s u) q) ≤ 3*C.coveringRadius at hlen
  nlinarith [C.radius_nonneg]

theorem exists_support_anchor_positive (u : Point) (hu : sqNorm u = 1) :
    ∃ j : Fin D.size,
      0 < dot (DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.anchor C (C.supportCycleIndex D j)) u := by
  classical
  by_contra h
  apply C.support_anchors_not_in_closed_hemisphere D u hu
  intro j
  exact le_of_not_gt (fun hj => h ⟨j, hj⟩)

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! Exact induced-link counts in any finite injective atlas containing
all actual neighbors of one nonowner.  Atlas entries need not themselves
be neighbors.  Actual adjacency and the same original three-clique face
theorem determine every link edge; no proposed cyclic star is an input. -/
namespace DiskCovering.N27.Lower.Classification.ActualNeighborAtlas

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped Classical
noncomputable section
variable {R : ℝ} {n : ℕ} (C : ActualCompetitor R)
variable (x : Fin C.siteCount) (v : Fin n → Fin C.siteCount)

def neighbors : Finset (Fin n) := Finset.univ.filter (fun a => VoronoiAdjacent C.centers x (v a))
def linkNeighbors (a : Fin n) : Finset (Fin n) :=
  (neighbors C x v).filter (fun b => VoronoiAdjacent C.centers (v a) (v b))

@[simp] theorem mem_neighbors (a : Fin n) :
    a∈neighbors C x v ↔ VoronoiAdjacent C.centers x (v a) := by
  simp only [neighbors,Finset.mem_filter,Finset.mem_univ,true_and]

theorem neighbors_image
    (hcover : ∀ y,VoronoiAdjacent C.centers x y → ∃ a,v a=y) :
    (neighbors C x v).image v=DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers x := by
  ext y
  constructor
  · rintro hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    simpa only [DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors,Finset.mem_filter,Finset.mem_univ,true_and]
      using (mem_neighbors C x v a).mp ha
  · intro hy
    have hadj : VoronoiAdjacent C.centers x y := by
      simpa only [DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors,Finset.mem_filter,Finset.mem_univ,true_and] using hy
    obtain ⟨a,rfl⟩ := hcover y hadj
    exact Finset.mem_image.mpr ⟨a,(mem_neighbors C x v a).mpr hadj,rfl⟩

theorem neighbors_card (hinj : Function.Injective v)
    (hcover : ∀ y,VoronoiAdjacent C.centers x y → ∃ a,v a=y) :
    (neighbors C x v).card=(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers x).card := by
  rw [← neighbors_image C x v hcover,Finset.card_image_of_injective _ hinj]

theorem neighbors_card_ge_four (hx : x∉C.owners) (hinj : Function.Injective v)
    (hcover : ∀ y,VoronoiAdjacent C.centers x y → ∃ a,v a=y) :
    4≤(neighbors C x v).card := by
  rw [neighbors_card C x v hinj hcover]
  exact C.nonowner_degree (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr hx)

def lift (a : Fin n) (ha : a∈neighbors C x v) : Neighbor C.centers x :=
  ⟨v a,(mem_neighbors C x v a).mp ha⟩

theorem linkNeighbors_image
    (hcover : ∀ y,VoronoiAdjacent C.centers x y → ∃ a,v a=y)
    (a : Fin n) (ha : a∈neighbors C x v) :
    ((activeLink C.centers x).neighborFinset (lift C x v a ha)).image Subtype.val=
      (linkNeighbors C x v a).image v := by
  ext y
  constructor
  · rintro hy
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    have hlink := ((activeLink C.centers x).mem_neighborFinset _ _).mp hq
    obtain ⟨b,hb⟩ := hcover q.val q.property
    refine Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨?_,?_⟩,hb⟩
    · apply (mem_neighbors C x v b).mpr
      rw [hb]
      exact q.property
    · rw [hb]
      exact (activeLink_edge_sites C.prepared.normalizedCover hlink).2.2
  · rintro hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    have hb' := Finset.mem_filter.mp hb
    let q := lift C x v b hb'.1
    refine Finset.mem_image.mpr ⟨q,?_,rfl⟩
    apply ((activeLink C.centers x).mem_neighborFinset _ _).mpr
    apply (activeLink_adj_iff (lift C x v a ha) q).mpr
    obtain ⟨f,hf⟩ := C.clique_has_actual_face ((mem_neighbors C x v a).mp ha) hb'.2
      (voronoiDualGraph_symmetric C.centers ((mem_neighbors C x v b).mp hb'.1))
    refine ⟨?_,f,?_,?_,?_⟩
    · intro h
      exact hb'.2.1 (congrArg Subtype.val h)
    · rw [hf];simp
    · rw [hf];simp [lift]
    · rw [hf];simp [q,lift]

theorem linkNeighbors_card (hx : x∉C.owners) (hinj : Function.Injective v)
    (hcover : ∀ y,VoronoiAdjacent C.centers x y → ∃ a,v a=y)
    (a : Fin n) (ha : a∈neighbors C x v) : (linkNeighbors C x v a).card=2 := by
  calc
    _ = ((linkNeighbors C x v a).image v).card := (Finset.card_image_of_injective _ hinj).symm
    _ = (((activeLink C.centers x).neighborFinset (lift C x v a ha)).image Subtype.val).card :=
      congrArg Finset.card (linkNeighbors_image C x v hcover a ha).symm
    _ = (activeLink C.centers x).degree (lift C x v a ha) := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        SimpleGraph.card_neighborFinset_eq_degree]
    _ = 2 := activeLink_degree_two C.prepared.normalizedCover hx _

end
end DiskCovering.N27.Lower.Classification.ActualNeighborAtlas
end

section
/-! The short owner-arc obstruction keeps the seam and both closed
endpoints. An arc of FIVE owner gaps can contain SIX different owners.
Thus the B17 jump of twelve is included, once a support lift has placed
all remaining supports in its complementary five-gap arc. -/
namespace DiskCovering.N27.Lower.Classification.SupportOwnerArc
open DiskCovering.Geometry.Basic (dot)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.N27.Lower.Classification.ShortPaths
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem position_eq {n : ℕ} (a b : Fin n) :
    DiskCovering.N27.Lower.Classification.ShellArcData.position a b =
      if a.val ≤ b.val then b.val-a.val else n-(a.val-b.val) := by
  unfold DiskCovering.N27.Lower.Classification.ShellArcData.position
  by_cases hab : a.val ≤ b.val
  · rw [ite_eq_left hab]
    have he : b.val+n-a.val = (b.val-a.val)+n := by omega
    rw [he,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [ite_eq_right hab,Nat.mod_eq_of_lt (by omega : b.val+n-a.val < n)]
    omega

theorem ownerPhase_monotone : Monotone C.ownerPhase := by
  intro a b hab
  exact mul_le_mul_of_nonneg_left (C.ownerCycle.turns_strict.monotone hab)
    (by positivity : 0 ≤ 2*Real.pi)

/-- One lift relative to a fixed real owner anchor. This adds a full
period exactly when crossing the original owner-cycle seam. -/
def phaseLift (base i : Fin C.ownerCycle.count) : ℝ :=
  C.ownerPhase i.succ + if i.val < base.val then 2*Real.pi else 0

theorem phaseLift_point (base i : Fin C.ownerCycle.count) :
    DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.anchor C i = polarPoint 1 (phaseLift C base i) := by
  have hbase : DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.anchor C i = polarPoint 1 (C.ownerPhase i.succ) := by
    simp only [DiskCovering.N27.Lower.Classification.ActualPhaseNetwork.anchor,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch,
      DiskCovering.N27.Lower.Classification.ActualCompetitor.ownerPhase,boundaryPoint,polarPoint,one_mul]
  rw [hbase]
  by_cases hi : i.val < base.val
  · simp only [phaseLift,ite_eq_left hi,polarPoint,Real.cos_add_two_pi,Real.sin_add_two_pi]
  · simp only [phaseLift,ite_eq_right hi,add_zero]

theorem phaseLift_bounds (base i : Fin C.ownerCycle.count) :
    0 ≤ phaseLift C base i-C.ownerPhase base.succ ∧
      phaseLift C base i-C.ownerPhase base.succ ≤
        (DiskCovering.N27.Lower.Classification.ShellArcData.position base i : ℝ)*gapCap := by
  by_cases hi : i.val < base.val
  · have h0 := ownerPhase_monotone C
      (show (0 : Fin (C.ownerCycle.count+1)) ≤ i.succ by simp)
    have hlast := ownerPhase_monotone C
      (show base.succ ≤ Fin.last C.ownerCycle.count by
        change base.val+1 ≤ C.ownerCycle.count
        omega)
    have hup := C.ownerPhase_complement_bound i.succ base.succ (by
      change i.val+1 ≤ base.val+1
      omega)
    have hind : C.ownerCycle.count-(base.succ.val-i.succ.val) =
        DiskCovering.N27.Lower.Classification.ShellArcData.position base i := by
      rw [position_eq,ite_eq_right (by omega : ¬ base.val ≤ i.val)]
      simp only [Fin.val_succ]
      omega
    rw [hind] at hup
    simp only [phaseLift,ite_eq_left hi]
    exact ⟨by linarith [C.ownerPhase_period],by linarith only [hup]⟩
  · have hge : base.val ≤ i.val := by omega
    have hlo := ownerPhase_monotone C
      (show base.succ ≤ i.succ by change base.val+1 ≤ i.val+1; omega)
    have hup := C.ownerPhase_difference_bound base.succ i.succ (by
      change base.val+1 ≤ i.val+1
      omega)
    have hind : i.succ.val-base.succ.val = DiskCovering.N27.Lower.Classification.ShellArcData.position base i := by
      rw [position_eq,ite_eq_left hge]
      simp only [Fin.val_succ]
      omega
    rw [hind] at hup
    simp only [phaseLift,ite_eq_right hi,add_zero]
    exact ⟨sub_nonneg.mpr hlo,hup⟩

/-- A complete actual support family cannot fit in a closed owner arc
with five gaps, irrespective of how its shell supports were ordered. -/
theorem not_in_five_gap_arc (D : Data C.centers C.block)
    (base : Fin C.ownerCycle.count)
    (hall : ∀ j : Fin D.size,
      DiskCovering.N27.Lower.Classification.ShellArcData.position base (C.supportCycleIndex D j) ≤ 5) : False := by
  let L := C.ownerPhase base.succ
  let u := polarPoint (-1) (L+Real.pi/2)
  apply C.support_anchors_not_in_closed_hemisphere D u
    (by simp only [u,sqNorm_polarPoint]; norm_num)
  intro j
  let θ := phaseLift C base (C.supportCycleIndex D j)
  have hb := phaseLift_bounds C base (C.supportCycleIndex D j)
  have hcount : (DiskCovering.N27.Lower.Classification.ShellArcData.position base (C.supportCycleIndex D j) : ℝ) ≤ 5 := by
    exact_mod_cast hall j
  have hwidth : θ-L ≤ 5*gapCap :=
    hb.2.trans (mul_le_mul_of_nonneg_right hcount (by norm_num [gapCap]))
  have hlow : 0 ≤ θ-L := hb.1
  have hsmall : 5*gapCap < Real.pi := by
    norm_num [gapCap]
    linarith [Real.pi_gt_three]
  have hcos : 0 ≤ Real.cos ((L+Real.pi/2)-θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
  rw [phaseLift_point C base (C.supportCycleIndex D j)]
  change dot (polarPoint 1 θ) (polarPoint (-1) (L+Real.pi/2)) ≤ 0
  rw [dot_polarPoint]
  nlinarith only [hcos]



end
end DiskCovering.N27.Lower.Classification.SupportOwnerArc
end
