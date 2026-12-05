module

public import DiskCovering.N27.Lower.Classification.CentralBlockLabels
public import DiskCovering.N27.Lower.Classification.BoundarySupportOrder
public import DiskCovering.N27.Lower.Classification.OneDeepActualStar
public import DiskCovering.N27.Lower.Residual.CompetitorGeometry
public import DiskCovering.N27.Lower.PhaseClosure.Goals
public import DiskCovering.Geometry.Rod.ActualVoronoiRods

@[expose] public section

/-! Four-parent physical interface. Owners, shell sites, deep sites, original
OII faces, witnesses and responsibility anchors are extracted from ONE C.
This module supplies no unproved ordering or outer-fan field. -/
namespace DiskCovering.N27.Classification.ActualPhaseNetwork

open UnitDiskVoronoi CentralPatchBoundary CentralBarrier TwoLayerBoundaryCount
open ActualCompetitor
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

abbrev Inner := Fin (D.size + C.blockDeep.card)
abbrev Label := Fin (C.ownerCycle.count + (D.size + C.blockDeep.card))

def site : Label C D → Fin C.siteCount :=
  Fin.addCases C.ownerCycle.owner (CentralBlockLabels.site C D)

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
  simp only [site, shellLabel, Fin.addCases_right, CentralBlockLabels.site_shell]

@[simp] theorem site_deep (j : Fin C.blockDeep.card) :
    site C D (deepLabel C D j) = CentralBlockLabels.deep C j := by
  simp only [site, deepLabel, Fin.addCases_right, CentralBlockLabels.site_deep]

theorem owner_mem (i : Fin C.ownerCycle.count) : C.ownerCycle.owner i ∈ C.owners :=
  (C.ownerCycle_exact _).mpr ⟨i, rfl⟩

theorem inner_not_owner (i : Inner C D) : CentralBlockLabels.site C D i ∉ C.owners :=
  mem_interiorSites.mp (C.block_subset_nonowners (CentralBlockLabels.site_mem C D i))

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
      exact congrArg (Fin.natAdd C.ownerCycle.count) (CentralBlockLabels.site_injective C D he)

theorem site_surjective (ha : C.outsideBlock.card = 0) : Function.Surjective (site C D) := by
  intro j
  by_cases ho : j ∈ C.owners
  · obtain ⟨i, hi⟩ := (C.ownerCycle_exact j).mp ho
    exact ⟨ownerLabel C D i, (site_owner C D i).trans hi⟩
  · obtain ⟨i, hi⟩ := CentralBlockLabels.exists_site C D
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
    C.ownerCycle.switch_rods C.covers_actual i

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
    (hp : p = PhaseClosure.Goals.first ∨ p = PhaseClosure.Goals.second ∨
      p = PhaseClosure.Goals.third ∨ p = PhaseClosure.Goals.fourth)
    (h : PhaseClosure.Goals.InParent C p) :
    C.ownerCycle.count + (D.size + C.blockDeep.card) = 27 := by
  have hs : D.size = C.interfaceShell.card := D.size_eq_shell_card
  rw [C.ownerCycle_count, hs]
  obtain ⟨hB, hk, hd, _⟩ := h
  rw [hB, hk, hd]
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

end
end DiskCovering.N27.Classification.ActualPhaseNetwork
