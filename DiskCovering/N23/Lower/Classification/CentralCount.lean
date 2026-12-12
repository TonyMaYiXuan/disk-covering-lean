module

public import DiskCovering.N23.Lower.Classification.Incidence
public import DiskCovering.Geometry.Circle.UnitCircleCover
public import DiskCovering.Geometry.CentralPatch.CentralRootBlock
public import DiskCovering.Geometry.CentralPatch.CentralBlockContainment
public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
public import DiskCovering.Geometry.CentralPatch.CentralPatchEuler

@[expose] public section

namespace DiskCovering.N23.Lower.Classification
open Root (U U_lt_quarter U_pos)
open Geometry.Radial (radialProjectionAt)
open Geometry.Basic (length restrictCenters sqNorm vsmul)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators Classical
noncomputable section

/-- The analytic circle bound works all the way up to radius `1/2`.
The coarser thirteen-sample bound in `CentralPatchBarrier.seven_block_shell`
does not have enough margin at the N23 threshold. -/
theorem seven_le_of_circle_cover_half {n : ℕ} (c : Fin n → Point) {r : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r < 1 / 2)
    (hc : ∀ p : Point, sqNorm p = 1 → ∃ i, sqDist p (c i) ≤ r ^ 2) :
    7 ≤ n := by
  have ha : Real.arcsin r < Real.pi / 6 :=
    (Real.arcsin_lt_iff_lt_sin
      (show r ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      (show Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)).2
      (by simpa only [Real.sin_pi_div_six] using hrhalf)
  have ha0 : 0 ≤ Real.arcsin r / Real.pi :=
    div_nonneg (Real.arcsin_nonneg.mpr hr0) Real.pi_pos.le
  have ha6 : 6 * (Real.arcsin r / Real.pi) < 1 := by
    have h : Real.arcsin r / Real.pi < 1 / 6 := by
      apply (div_lt_iff₀ Real.pi_pos).mpr
      linarith
    linarith
  have hsum := Geometry.Circle.UnitCircleCover.one_le_sum_arcsin c (fun _ => r)
    (fun _ => hr0) (fun _ => by linarith) hc
  have hsum' : 1 ≤ (n : ℝ) * (Real.arcsin r / Real.pi) := by
    simpa using hsum
  by_contra hn
  have hn6 : n ≤ 6 := by omega
  have hn6' : (n : ℝ) ≤ 6 := by exact_mod_cast hn6
  have hmul := mul_le_mul_of_nonneg_right hn6' ha0
  linarith

theorem seven_block_shell_half {n : ℕ} [NeZero n] {c : Fin n → Point}
    (P : Geometry.CentralPatch.CentralPatchBarrier.CutData c) {r L : ℝ} (hc : covers n c r)
    (hL0 : 0 < L) (hL1 : L ≤ 1) (hmargin : L + 2 * r < 1)
    (hshell : ∀ s ∈ shellSites c, r < length (c s))
    (hsmall : r / L < 1 / 2) : 7 ≤ P.blockShell.card := by
  let centers : Fin P.blockShell.card → Point := fun j =>
    vsmul (1 / L) (radialProjectionAt L (restrictCenters c P.blockShell j))
  apply seven_le_of_circle_cover_half centers (div_nonneg hc.1 hL0.le) hsmall
  intro u hu
  obtain ⟨i, hi, hui⟩ :=
    Geometry.CentralPatch.CentralPatchBarrier.projected_circle_cover P hc hL0 hL1 hmargin hshell u hu
  let j : Fin P.blockShell.card := P.blockShell.equivFin ⟨i, hi⟩
  refine ⟨j, ?_⟩
  simpa [centers, restrictCenters, j] using hui

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

/-- A fixed positive central circle, independent of which strict competitor
was produced by preparation. -/
def centralCircleRadius (_D : StrictVoronoiCover) : ℝ := 1 - 2 * U

theorem centralCircleRadius_pos : 0 < D.centralCircleRadius := by
  dsimp [centralCircleRadius]
  linarith [U_lt_quarter]

theorem centralCircleRadius_le_one : D.centralCircleRadius ≤ 1 := by
  dsimp [centralCircleRadius]
  linarith [U_pos]

theorem centralCircleRadius_margin : D.centralCircleRadius + 2 * D.rho < 1 := by
  dsimp [centralCircleRadius]
  linarith [D.rho_lt]

theorem centralCircleRadius_ratio : D.rho / D.centralCircleRadius < 1 / 2 := by
  apply (div_lt_iff₀ D.centralCircleRadius_pos).mpr
  dsimp [centralCircleRadius]
  linarith [D.rho_lt, U_lt_quarter]

theorem shell_center_farther (i : Fin D.m) (hi : i ∈ shellSites D.center) :
    D.rho < length (D.center i) := by
  have hf := Geometry.CentralPatch.CentralBarrier.shell_far D.covering hi
  linarith [D.rho_quarter]

theorem has_deep_origin :
    ∃ i ∈ deepSites D.center, VoronoiCell D.center i (0, 0) := by
  let : NeZero D.m := ⟨D.positive.ne'⟩
  exact Geometry.CentralPatch.CentralBarrier.deep_contains_origin D.covering D.rho_quarter
    D.centralCircleRadius_pos D.centralCircleRadius_le_one D.centralCircleRadius_margin

def centralRoot : InteriorVertex D.center :=
  ⟨Classical.choose D.has_deep_origin,
    (Finset.mem_sdiff.mp (Classical.choose_spec D.has_deep_origin).1).1⟩

theorem centralRoot_deep : D.centralRoot.val ∈ deepSites D.center :=
  (Classical.choose_spec D.has_deep_origin).1

theorem centralRoot_not_shell : D.centralRoot.val ∉ shellSites D.center :=
  (Finset.mem_sdiff.mp D.centralRoot_deep).2

theorem centralRoot_cell : VoronoiCell D.center D.centralRoot.val (0, 0) :=
  (Classical.choose_spec D.has_deep_origin).2

def centralBlock : Finset (Fin D.m) := originalBlock D.centralRoot
def centralShell : Finset (Fin D.m) := D.centralBlock ∩ shellSites D.center
def centralDeep : Finset (Fin D.m) := D.centralBlock \ shellSites D.center
def outsideCentral : Finset (Fin D.m) := interiorSites D.center \ D.centralBlock

theorem centralBlock_interior : D.centralBlock ⊆ interiorSites D.center :=
  originalBlock_subset D.centralRoot

theorem seven_le_centralShell : 7 ≤ D.centralShell.card := by
  let : NeZero D.m := ⟨D.positive.ne'⟩
  let P := cutData D.centralRoot D.centralRoot_cell (deep_bypass D.normalizedCover)
  have h := seven_block_shell_half P D.covering D.centralCircleRadius_pos
    D.centralCircleRadius_le_one D.centralCircleRadius_margin D.shell_center_farther
    D.centralCircleRadius_ratio
  simpa [P, Geometry.CentralPatch.CentralPatchBarrier.CutData.blockShell, cutData,
    centralBlock, centralShell] using h

theorem one_le_centralDeep : 1 ≤ D.centralDeep.card := by
  apply Finset.one_le_card.mpr
  exact ⟨D.centralRoot.val, Finset.mem_sdiff.mpr
    ⟨origin_mem D.centralRoot, D.centralRoot_not_shell⟩⟩

theorem centralBlock_card : D.centralShell.card + D.centralDeep.card =
    D.centralBlock.card := by
  have hd : Disjoint D.centralShell D.centralDeep := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp hi).2
  have hu : D.centralShell ∪ D.centralDeep = D.centralBlock := by
    ext i
    simp only [centralShell, centralDeep, Finset.mem_union, Finset.mem_inter,
      Finset.mem_sdiff]
    tauto
  rw [← Finset.card_union_of_disjoint hd, hu]

theorem eight_le_centralBlock : 8 ≤ D.centralBlock.card := by
  have hs := D.seven_le_centralShell
  have hz := D.one_le_centralDeep
  have he := D.centralBlock_card
  omega

theorem three_le_originalBlock : 3 ≤ (originalBlock D.centralRoot).card := by
  have h : 8 ≤ (originalBlock D.centralRoot).card := D.eight_le_centralBlock
  omega

theorem interior_card_eq : (interiorSites D.center).card = D.I := by
  rfl

theorem central_count_margin :
    (interiorSites D.center).card < D.centralBlock.card + 4 := by
  rw [D.interior_card_eq]
  have hI := D.interior_count_range
  have hQ := D.eight_le_centralBlock
  omega

theorem all_deep_in_centralBlock : deepSites D.center ⊆ D.centralBlock :=
  all_deep_in_originalBlock D.normalizedCover D.prepared.private_points D.centralRoot
    D.central_count_margin

theorem centralDeep_eq : D.centralDeep = deepSites D.center := by
  ext i
  constructor
  · intro hi
    obtain ⟨hiQ, hiS⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨D.centralBlock_interior hiQ, hiS⟩
  · intro hi
    exact Finset.mem_sdiff.mpr
      ⟨D.all_deep_in_centralBlock hi, (Finset.mem_sdiff.mp hi).2⟩

theorem outsideCentral_shell {i : Fin D.m} (hi : i ∈ D.outsideCentral) :
    i ∈ shellSites D.center :=
  outside_originalBlock_shell D.normalizedCover D.prepared.private_points
    D.centralRoot D.central_count_margin
    (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2

theorem interior_split :
    D.centralShell.card + D.centralDeep.card + D.outsideCentral.card = D.I := by
  rw [D.centralBlock_card, ← D.interior_card_eq]
  have h := Finset.card_sdiff_add_card_eq_card D.centralBlock_interior
  simpa only [outsideCentral, Nat.add_comm] using h

/-- This is the complete *count envelope*, before angular/area exclusions.
No enumerated fan type is inferred from these counts alone. -/
theorem central_count_envelope :
    7 ≤ D.centralShell.card ∧ D.centralShell.card ≤ 9 ∧
    1 ≤ D.centralDeep.card ∧ D.centralDeep.card ≤ 3 ∧
    D.outsideCentral.card ≤ 2 := by
  have hs := D.seven_le_centralShell
  have hz := D.one_le_centralDeep
  have hI := D.interior_count_range
  have he := D.interior_split
  omega

theorem fifteen_owner_central_counts (hB : D.B = 15) :
    D.centralShell.card = 7 ∧ D.centralDeep.card = 1 ∧
    D.outsideCentral.card = 0 := by
  have hI := (D.fifteen_owner_counts hB).2
  have hs := D.seven_le_centralShell
  have hz := D.one_le_centralDeep
  have he := D.interior_split
  omega

/-- The complete oriented rim, with the real inside and outside faces and
real boundary supporters, is constructed from the same original diagram. -/
def centralBoundary : Geometry.CentralPatch.CentralPatchBoundary.Data D.center D.centralBlock :=
  Geometry.CentralPatch.CentralPatchBoundary.of_normalizedCover D.normalizedCover D.centralRoot
    D.centralRoot_not_shell D.all_deep_in_centralBlock
    D.three_le_originalBlock

theorem centralBoundary_size : D.centralBoundary.size = D.centralShell.card :=
  D.centralBoundary.size_eq_shell_card

theorem central_face_count :
    (Geometry.CentralPatch.CentralPatchEuler.faceSets D.center D.centralBlock).card +
      D.centralShell.card + 2 = 2 * D.centralBlock.card := by
  rw [← D.centralBoundary_size]
  exact Geometry.CentralPatch.CentralPatchEuler.face_count D.normalizedCover D.centralRoot
    D.centralRoot_not_shell D.all_deep_in_centralBlock
    D.three_le_originalBlock D.centralBoundary

theorem central_edge_count :
    (Geometry.CentralPatch.CentralPatchEuler.edges D.center D.centralBlock).card +
      D.centralShell.card + 3 = 3 * D.centralBlock.card := by
  rw [← D.centralBoundary_size]
  exact Geometry.CentralPatch.CentralPatchEuler.edge_count D.normalizedCover D.centralRoot
    D.centralRoot_not_shell D.all_deep_in_centralBlock
    D.three_le_originalBlock D.centralBoundary

end StrictVoronoiCover

end
end DiskCovering.N23.Lower.Classification
