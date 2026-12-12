module

public import DiskCovering.N25.Lower.Classification.B17Exclusion
public import DiskCovering.N25.Lower.Residual.CentralSevenCapacity

@[expose] public section

/-!
The original seven-boundary exclusion, transported to the actual central
block. Every support and responsibility arc is taken from the same cover.
Together with B17Exclusion this yields the actual B16 layer rigidity.
-/

namespace DiskCovering.N25.Lower.Classification.CentralSeven

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.N25.Lower.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N25.Lower.Classification.CapacityGeometry
open scoped Classical BigOperators
noncomputable section

theorem central_boundary_ne_seven {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) : D.size ≠ 7 := by
  intro hsize
  let support (i : Fin D.size) : BoundarySite C := ⟨D.support i,D.support_outer i⟩
  let arc (i : Fin D.size) : ℝ := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerArc C.boundary) (support i)
  have hinj : Function.Injective support := by
    intro i j h
    exact C.central_support_injective_of_seven D hsize (congrArg Subtype.val h)
  have hres := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.support_arc_lower C.boundary support hinj
    (A := (Residual.CapacityWheel.arcCap : ℝ))) (fun i => by
      have h := (C.gap_lt_cap i).le
      simpa only [DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare,Residual.CapacityWheel.arcCap,
        DiskCovering.N25.Lower.Classification.AngularCaps.candidate_cap_binding] using h)
  change 1-((C.boundary.count : ℝ)-(D.size : ℝ))*(Residual.CapacityWheel.arcCap : ℝ) ≤
    ∑ i, arc i at hres
  have hB : (C.boundary.count : ℝ) ≤ 16 := by
    have hb := DiskCovering.N25.Lower.Classification.B17Exclusion.boundary_parent C
    have hn : C.boundary.count ≤ 16 := by omega
    exact_mod_cast hn
  have hA : (0 : ℝ) ≤ Residual.CapacityWheel.arcCap := by
    have hq : (0 : ℚ) < Residual.CapacityWheel.arcCap := (DiskCovering.N25.Lower.Classification.AngularCaps.finite_facts 0).1
    exact_mod_cast hq.le
  have hres9 : 1-9*(Residual.CapacityWheel.arcCap : ℝ) ≤ ∑ i, arc i := by
    have hsizeR : (D.size : ℝ) = 7 := by exact_mod_cast hsize
    have hmul := mul_le_mul_of_nonneg_right
      (show (C.boundary.count : ℝ)-(D.size : ℝ) ≤ 9 by linarith) hA
    linarith
  have hline (i : Fin D.size) :
      DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (D.vertex i))
          (C.center (D.vertex (finRotate D.size i))) ≤
        (813741/5000000 : ℝ)-(48091/100000)*arc i := by
    let k := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex C.boundary) (support i)
    have hs : C.boundary.owner k ∈ (D.outsideFace i).val := by
      rw [show C.boundary.owner k = D.support i from (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex C.boundary) _]
      rw [D.outside_vertices]
      simp
    have hl : D.vertex i ∈ (D.outsideFace i).val := by
      rw [D.outside_vertices]
      simp
    have hr : D.vertex (finRotate D.size i) ∈ (D.outsideFace i).val := by
      rw [D.outside_vertices]
      simp
    have hgeom := boundary_face_basic_F C.boundary C.normalizedCover
      (radius_lt_half C) (cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq
      k (D.outsideFace i) hs _ _ hl hr
    have hphysical := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerArc_physical C.boundary) C.normalizedCover
      (radius_lt_half C) (cover_upper C) (support i)
    have ht := Residual.CentralSevenCapacity.line hphysical
    have hturn := le_abs_self (DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (D.vertex i))
      (C.center (D.vertex (finRotate D.size i))))
    rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn] at hturn
    exact hturn.trans (hgeom.trans ht)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin D.size))) => hline i)
  rw [C.central_boundary_turn_one D] at hsum
  have hsum' : (1 : ℝ) ≤ (7 : ℝ)*(813741/5000000)-
      (48091/100000)*(∑ i, arc i) := by
    simpa [Finset.sum_sub_distrib,Finset.mul_sum,hsize] using hsum
  have hb : (7 : ℝ)*(813741/5000000)-
      (48091/100000)*(1-9*(Residual.CapacityWheel.arcCap : ℝ)) < 1 := by
    norm_num [Residual.CapacityWheel.arcCap,DiskCovering.N25.Lower.Classification.AngularCaps.cap]
  nlinarith

theorem central_boundary_at_least_eight {ρ : ℝ} (C : Prepared25 ρ) :
    8 ≤ C.centralBoundary.size := by
  have h := C.centralBoundary_size_seven
  have hn := central_boundary_ne_seven C C.centralBoundary
  omega

theorem shell_at_least_eight {ρ : ℝ} (C : Prepared25 ρ) :
    8 ≤ (shellSites C.center).card := by
  have hcentral := central_boundary_at_least_eight C
  rw [C.centralBoundary_size] at hcentral
  have hsub : C.centralShell ⊆ shellSites C.center := by
    change C.centralBlock ∩ shellSites C.center ⊆ shellSites C.center
    exact Finset.inter_subset_right
  exact hcentral.trans (Finset.card_le_card hsub)

/-- The actual B16 cover has 25 sites, eight shell sites, and one deep site. -/
theorem b16_layer_counts {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 16) :
    C.m = 25 ∧ (interiorSites C.center).card = 9 ∧
      (shellSites C.center).card = 8 ∧ (deepSites C.center).card = 1 := by
  have hsum := boundary_card_add_interior_card C.center
  have hsplit := shell_card_add_deep_card C.center
  have hbcard := C.boundary.count_eq_boundary_card
  have hi := DiskCovering.N25.Lower.Classification.B17Exclusion.interior_at_least_nine C
  have hs := shell_at_least_eight C
  have hd := Finset.card_pos.mpr C.deep_nonempty
  have hbudget := C.within_budget
  omega

/-- The actual central block has at least eight shell sites and the
distinct deep origin site. -/
theorem central_block_at_least_nine {ρ : ℝ} (C : Prepared25 ρ) :
    9 ≤ C.centralBlock.card := by
  have hshell := central_boundary_at_least_eight C
  rw [C.centralBoundary_size] at hshell
  have hnot : C.originSite.val ∉ C.centralShell := by
    intro h
    exact (Finset.mem_sdiff.mp C.originSite_deep).2 (Finset.mem_inter.mp h).2
  have hsub : insert C.originSite.val C.centralShell ⊆ C.centralBlock :=
    Finset.insert_subset C.central_origin_mem Finset.inter_subset_left
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hcard
  omega

/-- In B16 the central block contains every interior site, its boundary is
the eight original shell sites, and the unique deep site is the origin site. -/
theorem b16_central_rigidity {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 16) :
    C.centralBlock = interiorSites C.center ∧
    C.centralShell = shellSites C.center ∧ C.centralBoundary.size = 8 ∧
    deepSites C.center = {C.originSite.val} := by
  obtain ⟨_,hi,hs,hd⟩ := b16_layer_counts C hB
  have hblock : C.centralBlock = interiorSites C.center := by
    apply Finset.eq_of_subset_of_card_le C.centralCutData.interior
    rw [hi]
    exact central_block_at_least_nine C
  have hshell : C.centralShell = shellSites C.center := by
    change C.centralBlock ∩ shellSites C.center = shellSites C.center
    rw [hblock]
    exact Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  refine ⟨hblock,hshell,?_,DiskCovering.N25.Lower.Classification.B17Exclusion.deep_singleton_of_one C hd⟩
  rw [C.centralBoundary_size,hshell,hs]


end
end DiskCovering.N25.Lower.Classification.CentralSeven
