module

public import DiskCovering.N24.Lower.B14.ShellArea
public import DiskCovering.N24.Lower.Minimality.OwnerCount
public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
public import DiskCovering.Geometry.CentralPatch.CentralBlockContainment

@[expose] public section

namespace DiskCovering.N24.Lower.B14
open DiskCovering.N24.Lower.Minimality (comparisonRadius comparison_lt_quarter)
open Geometry.Radial (RadialStrictVoronoiCover radialProjectionAt)
open Geometry.Basic (sqNorm vsmul)
open Geometry.UnitDiskVoronoi (VoronoiCell)
open Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralPatchBarrier
open scoped BigOperators
noncomputable section

/-- Project the actual block-shell cells to the half-unit circle. The exact
arcsine sum yields seven distinct labels for every radius strictly below 1/4. -/
theorem seven_rim {n : ℕ} {r : ℝ} [NeZero n] (c : Fin n → Point) (hc : covers n c r)
    (C : CutData c) (hs : r < 1/4) : 7 ≤ C.blockShell.card := by
  classical
  let L : ℝ := 1/2
  let s := r/L
  have h₀ : 0 ≤ s := div_nonneg hc.1 (by norm_num [L])
  have h₁ : s<1/2 := by dsimp [s,L]; linarith
  let z (i : ↥C.blockShell) := vsmul (1/L) (radialProjectionAt L (c i))
  have hcircle (q : Point) (hq : sqNorm q=1) : ∃ i, sqDist q (z i) ≤ s^2 := by
    obtain ⟨i,hi,h⟩ := projected_circle_cover C hc (L:=L) (by norm_num [L]) (by norm_num [L])
      (by dsimp [L]; linarith) (fun j hj => by linarith [shell_far hc hj]) q hq
    exact ⟨⟨i,hi⟩,h⟩
  have hsum := Geometry.Circle.UnitCircleCover.one_le_sum_arcsin z (fun _ => s)
    (fun _ => h₀) (fun _ => by linarith) hcircle
  have htotal : 1 ≤ (C.blockShell.card:ℝ)*(Real.arcsin s/Real.pi) := by
    simpa [nsmul_eq_mul] using hsum
  have ha : Real.arcsin s < Real.pi/6 := by
    by_contra! h
    have hi := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi/6) (Real.arcsin_le_pi_div_two _) h
    rw [Real.sin_pi_div_six,Real.sin_arcsin (by linarith) (by linarith)] at hi
    linarith
  by_contra h
  have hnum : (C.blockShell.card:ℝ) ≤ 6 := by exact_mod_cast (show C.blockShell.card≤6 by omega)
  have hpos : 0 ≤ Real.arcsin s := by simpa using Real.arcsin_le_arcsin h₀
  have hbound := mul_le_mul_of_nonneg_right hnum hpos
  rw [←mul_div_assoc,le_div_iff₀ Real.pi_pos,one_mul] at htotal
  linarith

/-- The original rooted central cycle exists without any externally supplied
cyclic order, adjacency graph, shell labels or choice of origin-covering site. -/
structure CentralGeometry {R : ℝ} (D : RadialStrictVoronoiCover 24 R) where
  root : InteriorVertex D.center
  originCell : VoronoiCell D.center root.val (0,0)
  rootDeep : root.val ∉ shellSites D.center
  allDeep : deepSites D.center ⊆ originalBlock root
  rim : Data D.center (originalBlock root)
  seven : 7 ≤ rim.size
  upper : rim.size ≤ 9
  patchRange : 8 ≤ (originalBlock root).card ∧ (originalBlock root).card ≤ 10
  allOutsideShell : ∀ i ∈ interiorSites D.center, i ∉ originalBlock root → i ∈ shellSites D.center

theorem original_central_domain_ge {R : ℝ} (D : RadialStrictVoronoiCover 24 R)
    (hb : 14≤D.B) (hρ : D.rho ≤ comparisonRadius) : Nonempty (CentralGeometry D) := by
  classical
  let : NeZero D.m := ⟨Nat.ne_of_gt D.positive⟩
  have hs := hρ.trans_lt comparison_lt_quarter
  obtain ⟨j,hj,hcell⟩ := deep_contains_origin (L:=1/2) D.covering hs (by norm_num)
    (by norm_num) (by linarith)
  have hj' := Finset.mem_sdiff.mp hj
  let root : InteriorVertex D.center := ⟨j,hj'.1⟩
  let C := cutData root hcell (deep_bypass D.normalizedCover)
  have seven := seven_rim D.center D.covering C hs
  change 7 ≤ (originalBlock root ∩ shellSites D.center).card at seven
  have hjQ := origin_mem root
  have g : (originalBlock root ∩ shellSites D.center).card < (originalBlock root).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,?_⟩
    intro eq
    have hm : root.val ∈ originalBlock root ∩ shellSites D.center := eq.symm ▸ hjQ
    exact hj'.2 (Finset.mem_inter.mp hm).2
  have hu : (originalBlock root).card ≤ (interiorSites D.center).card :=
    Finset.card_le_card (originalBlock_subset root)
  have count := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B + (interiorSites D.center).card = D.m at count
  have hn := D.within_budget
  have enough : (interiorSites D.center).card < (originalBlock root).card + 4 := by omega
  have dp := all_deep_in_originalBlock D.normalizedCover D.prepared.private_points root enough
  let S := of_normalizedCover D.normalizedCover root hj'.2 dp (by omega)
  have e := S.size_eq_shell_card
  exact ⟨⟨root,hcell,hj'.2,dp,S,by omega,by omega,⟨by omega,by omega⟩,
    fun _ hi ho => outside_originalBlock_shell D.normalizedCover D.prepared.private_points
      root enough hi ho⟩⟩

theorem original_central_domain {R : ℝ} (D : RadialStrictVoronoiCover 24 R)
    (hb : D.B=14) (hρ : D.rho ≤ comparisonRadius) : Nonempty (CentralGeometry D) :=
  original_central_domain_ge D (by omega) hρ

end
end DiskCovering.N24.Lower.B14
