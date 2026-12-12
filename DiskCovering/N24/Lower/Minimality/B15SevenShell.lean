module

public import DiskCovering.N24.Lower.Minimality.FewerCenters
public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
public import DiskCovering.Geometry.CentralPatch.CentralPatchEuler
public import DiskCovering.Geometry.CentralPatch.CentralPatchLinkDegree
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding

@[expose] public section

namespace DiskCovering.N24.Lower.Minimality.B15SevenShell
open Geometry.Basic (length sqNorm vsmul)
open Geometry.Radial (RadialStrictVoronoiCover radialProjectionAt)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchBarrier
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary Geometry.UnitDiskVoronoi.VoronoiPatchWinding
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- At radius less than one quarter, the original central block already contains
seven shell sites. The projection fixes the test circle and keeps the site labels. -/
private theorem seven_in_block [NeZero D.m] (cut : CutData D.center) (hu : D.rho < 1/4) :
    7 ≤ cut.blockShell.card := by
  let z (i : {i // i∈cut.blockShell}) :=
    vsmul (1/(1/2:ℝ)) (radialProjectionAt (1/2) (D.center i.val))
  have hg : ∀ i∈shellSites D.center,D.rho<length (D.center i) := by
    intro i hi; linarith [shell_far D.covering hi]
  have hcov (p : Point) (hp : sqNorm p=1) : ∃ i,sqDist p (z i) ≤ (2*D.rho)^2 := by
    obtain ⟨i,hi,h⟩ := projected_circle_cover cut D.covering (by norm_num : (0:ℝ)<1/2)
      (by norm_num) (by linarith) hg p hp
    refine ⟨⟨i,hi⟩,?_⟩
    dsimp only [z]
    convert h using 1; ring
  have hsum := Geometry.Circle.UnitCircleCover.one_le_sum_arcsin z (fun _ => 2*D.rho)
    (fun _ => by linarith [D.radius_nonneg]) (fun _ => by linarith) hcov
  have hn : 1 ≤ (cut.blockShell.card : ℝ)*(Real.arcsin (2*D.rho)/Real.pi) := by
    simpa [nsmul_eq_mul] using hsum
  have ha : Real.arcsin (2*D.rho)<Real.pi/6 := by
    by_contra! h
    have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2)≤Real.pi/6)
      (Real.arcsin_le_pi_div_two _) h
    rw [Real.sin_pi_div_six,Real.sin_arcsin (by linarith [D.radius_nonneg]) (by linarith)] at hs
    linarith
  by_contra! h
  have ht : (cut.blockShell.card : ℝ)≤6 := by exact_mod_cast (show cut.blockShell.card≤6 by omega)
  have hnn : 0≤Real.arcsin (2*D.rho) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin (by linarith [D.radius_nonneg] : 0≤2*D.rho)
  rw [←mul_div_assoc,le_div_iff₀ Real.pi_pos,one_mul] at hn
  linarith [mul_le_mul_of_nonneg_right ht hnn]

/-- A structure built from each genuine small-cardinality competitor.  Its angular
sum and central faces are properties of the same original labelled patch. -/
structure Source where
  root : InteriorVertex D.center
  at_origin : VoronoiCell D.center root.val (0,0)
  unique_deep : deepSites D.center = {root.val}
  all_interior : originalBlock root = interiorSites D.center
  rim : Data D.center (originalBlock root)
  size : rim.size=7
  face_count : (Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock root)).card=7
  turn_sum : (∑ i : Fin rim.size, Geometry.Basic.SignedAngle.turn (D.center (rim.vertex i))
    (D.center (rim.vertex (finRotate rim.size i)))) = 1

/-- Eight actual interior sites force a unique deep site. Its original block has
all eight vertices, seven true exposed shell edges and seven original interior faces. -/
theorem source_of_eight (hu : R ≤ comparisonRadius) (hcard : (interiorSites D.center).card=8) : Nonempty (Source D) := by
  classical
  let : NeZero D.m := ⟨D.positive.ne'⟩
  have hq : D.rho<1/4 := D.rho_lt.trans_le (hu.trans comparison_lt_quarter.le)
  obtain ⟨z,hdeepz,hcell⟩ := deep_contains_origin D.covering hq (by norm_num : (0:ℝ)<1/2)
    (by norm_num) (by linarith)
  let root : InteriorVertex D.center := ⟨z,(Finset.mem_sdiff.mp hdeepz).1⟩
  have hr : root.val∉shellSites D.center := (Finset.mem_sdiff.mp hdeepz).2
  let cut := cutData root hcell (deep_bypass D.normalizedCover)
  have h7 := seven_in_block D cut hq
  have hsubset : cut.blockShell ⊆ shellSites D.center := Finset.inter_subset_right
  have hsz := Finset.card_le_card hsubset
  have hsep := shell_card_add_deep_card D.center
  rw [hcard] at hsep
  have hzpos : 0 < (deepSites D.center).card := Finset.card_pos.mpr ⟨z,hdeepz⟩
  have honly : deepSites D.center = {z} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hdeepz)
    rw [Finset.card_singleton]
    omega
  have hshell : cut.blockShell = shellSites D.center :=
    Finset.eq_of_subset_of_card_le hsubset (by omega)
  have hzmem : root.val∈originalBlock root := origin_mem root
  have all_interior : originalBlock root = interiorSites D.center := by
    apply Finset.Subset.antisymm (originalBlock_subset root)
    intro j hj
    by_cases hs : j∈shellSites D.center
    · rw [←hshell] at hs; exact (Finset.mem_inter.mp hs).1
    · have hjdeep : j∈deepSites D.center := Finset.mem_sdiff.mpr ⟨hj,hs⟩
      rw [honly,Finset.mem_singleton] at hjdeep
      exact hjdeep ▸ hzmem
  have hdeep : deepSites D.center ⊆ originalBlock root := by
    rw [honly]; exact Finset.singleton_subset_iff.mpr hzmem
  have h8 : (originalBlock root).card=8 := by rw [all_interior,hcard]
  obtain ⟨rim⟩ := exists_data D.normalizedCover root hr hdeep (by omega)
  have he : rim.size=7 := by
    have hsize := rim.size_eq_shell_card
    change rim.size = cut.blockShell.card at hsize
    omega
  have hF := Geometry.CentralPatch.CentralPatchEuler.face_count D.normalizedCover root hr hdeep (by omega) rim
  refine ⟨⟨root,hcell,honly,all_interior,rim,he,by omega,?_⟩⟩
  apply central_boundary_turn_one D.normalizedCover D.rho_half D.boundary (originalBlock_subset root) rim
  intro f hf i hi
  by_cases ho : i∈unitBoundaryCells D.center
  · linarith [boundary_center_far D.covering ho]
  by_cases hs : i∈shellSites D.center
  · linarith [shell_far D.covering hs]
  have hv : i∈deepSites D.center := Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr ho,hs⟩
  exact False.elim ((Finset.mem_filter.mp hf).2
    (Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover root (hdeep hv) hs f hi))

theorem source (hu : R ≤ comparisonRadius) (hb : D.B=15) (hm : D.m≤23) : Nonempty (Source D) := by
  have hcard : (interiorSites D.center).card = 8 := by
    have h₁ := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
    have h₂ := eight_le_interior D (D.rho_lt.le.trans hu)
    change D.interiorSites.card = 8
    omega
  exact source_of_eight D hu hcard

end
end DiskCovering.N24.Lower.Minimality.B15SevenShell
