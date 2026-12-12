module

public import DiskCovering.N26.Lower.Classification.BoundaryCount
public import DiskCovering.Geometry.CentralPatch.CentralBlockContainment
public import DiskCovering.Geometry.CentralPatch.CentralPatchEuler
public import DiskCovering.Geometry.Circle.UnitCircleCover
public import DiskCovering.Geometry.UnitDiskVoronoi.ActualDiagram

@[expose] public section

namespace DiskCovering.N26.Lower.Classification.ActualCentral
open DiskCovering.N26.Lower.Exact (workingUpper_lt_quarter workingUpper noStrictCover_of_le_count)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (length restrictCenters sqNorm sqNorm_scale unitDisk_iff vsmul)
open Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell cell_distance_le)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralPatchBarrier Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open scoped Classical BigOperators
noncomputable section

private def L : ℝ := 9*workingUpper/4

private theorem positive_L : 0 < L := by norm_num [L,workingUpper]
private theorem unit_L : L ≤ 1 := by norm_num [L,workingUpper]

private theorem ratio_lt {σ : ℝ} (hu : σ < workingUpper) : σ/L < 4/9 := by
  apply (div_lt_iff₀ positive_L).2
  have hscale : (4/9:ℝ) * L = workingUpper := by dsimp [L]; ring
  rwa [hscale]
private theorem margin {σ : ℝ} (hu : σ < workingUpper) : L+2*σ < 1 := by
  have h : L+2*workingUpper < 1 := by norm_num [L,workingUpper]
  linarith

private theorem shell_distance {n : ℕ} {d : Fin n → Point} {σ : ℝ}
    (hc : covers n d σ) (hu : σ < workingUpper) (i : Fin n) (hi : i ∈ shellSites d) :
    σ < length (d i) := by
  have h := shell_far hc hi
  have hU := lt_trans hu workingUpper_lt_quarter
  linarith only [h,hU]

/-- All the disks in this cover are indexed by the original block, including the disk
that replaces a branch outside the block at its original separating site. -/
private theorem block_covers {n : ℕ} [NeZero n] {d : Fin n → Point} {σ : ℝ}
    (D : CutData d) (hc : covers n d σ) (hu : σ < workingUpper) :
    covers D.block.card (fun j => vsmul (1/L) (restrictCenters d D.block j)) (σ/L) := by
  refine ⟨div_nonneg hc.1 positive_L.le, ?_⟩
  intro p hp
  let x := vsmul L p
  have hx : x ∈ centralDisk L := by
    change sqNorm (vsmul L p) ≤ L^2
    rw [sqNorm_scale]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ((unitDisk_iff p).mp hp) (sq_nonneg L)
  have hreg := centralDisk_subset_region D hc positive_L unit_L (margin hu)
    (shell_distance hc hu) hx
  have hd : ∃ i ∈ D.block, sqDist x (d i) ≤ σ^2 := by
    rcases hreg with ⟨i,hi,hcell⟩ | ⟨_,i,hi,hx⟩
    · exact ⟨i,hi,cell_distance_le hc hcell⟩
    · exact ⟨i,(Finset.mem_inter.mp hi).1,hx⟩
  obtain ⟨i,hi,hd⟩ := hd
  let j := D.block.equivFin ⟨i,hi⟩
  refine ⟨j, ?_⟩
  have hid : restrictCenters d D.block j = d i := by simp [restrictCenters,j]
  change sqDist p (vsmul (1/L) (restrictCenters d D.block j)) ≤ (σ/L)^2
  rw [hid]
  have hs : sqDist p (vsmul (1/L) (d i)) = sqDist x (d i)/L^2 := by
    dsimp [x,sqDist,vsmul]
    field_simp [positive_L.ne']
  rw [hs,div_pow]
  exact div_le_div_of_nonneg_right hd (sq_nonneg L)

theorem nine_block {n : ℕ} [NeZero n] {d : Fin n → Point} {σ : ℝ}
    (D : CutData d) (hc : covers n d σ) (hu : σ < workingUpper) : 9 ≤ D.block.card := by
  by_contra! hsmall
  have hratio : σ/L < 4/9 := ratio_lt hu
  exact noStrictCover_of_le_count (by omega : D.block.card ≤ 8)
    DiskCovering.N26.Lower.Minimality.noStrictCover_eight_four_ninths _ _ (block_covers D hc hu) hratio

theorem seven_shell {n : ℕ} [NeZero n] {d : Fin n → Point} {σ : ℝ}
    (D : CutData d) (hc : covers n d σ) (hu : σ < workingUpper) : 7 ≤ D.blockShell.card := by
  apply seven_block_shell D hc positive_L unit_L (margin hu) (shell_distance hc hu)
  have hh : σ/L < 4/9 := ratio_lt hu
  have nn : 0 ≤ σ/L := div_nonneg hc.1 positive_L.le
  nlinarith [mul_self_le_mul_self nn hh.le]

/-- The root, rim, inside and exterior faces, and support map all retain their
indices in the input diagram. The radius is that of the submitted strict cover. -/
structure Frame {n : ℕ} (d : Fin n → Point) (σ : ℝ) (C : BoundaryCycle d) where
  diagram : RadialDiagram d σ
  sameCycle : diagram.cycle = C
  root : InteriorVertex d
  rootCell : VoronoiCell d root.val (0,0)
  rootDeep : root.val ∉ shellSites d
  nine : 9 ≤ (originalBlock root).card
  deep : deepSites d ⊆ originalBlock root
  rim : Geometry.CentralPatch.CentralPatchBoundary.Data d (originalBlock root)
  seven : 7 ≤ rim.size
  root_off_rim : rim.size < (originalBlock root).card
  faces : (Geometry.CentralPatch.CentralPatchEuler.faceSets d (originalBlock root)).card + rim.size + 2 =
    2*(originalBlock root).card

theorem exists_frame {n : ℕ} [NeZero n] {d : Fin n → Point} {σ : ℝ}
    (C : BoundaryCycle d) (hs : NormalizedCover d σ) (hu : σ < workingUpper)
    (hp : PrivateWitnesses d σ) (hn : n ≤ C.count+12) : Nonempty (Frame d σ C) := by
  have hhalf : σ < 1/4 := hu.trans (by norm_num [workingUpper])
  obtain ⟨i,hi,hcell⟩ := deep_contains_origin hs.covering hhalf positive_L unit_L (margin hu)
  obtain ⟨hiI,hiS⟩ := Finset.mem_sdiff.mp hi
  let root : InteriorVertex d := ⟨i,hiI⟩
  let D := cutData root hcell (deep_bypass hs)
  have h9 : 9 ≤ (originalBlock root).card := nine_block D hs.covering hu
  have hcard := boundary_card_add_interior_card d
  rw [← C.count_eq_boundary_card] at hcard
  have hd := all_deep_in_originalBlock hs hp root (by omega)
  let R := Geometry.CentralPatch.CentralPatchBoundary.of_normalizedCover hs root hiS hd (by omega)
  have h7 : 7 ≤ R.size := by
    rw [R.size_eq_shell_card]
    exact seven_shell D hs.covering hu
  have hlo : R.size < (originalBlock root).card := by
    rw [R.size_eq_shell_card]
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.inter_subset_left, ?_⟩
    intro heq
    have hin : root.val ∈ originalBlock root ∩ shellSites d := heq.symm ▸ origin_mem root
    exact hiS (Finset.mem_inter.mp hin).2
  exact ⟨⟨⟨hs, by linarith, C⟩, rfl, root, hcell, hiS, h9, hd, R, h7, hlo,
    Geometry.CentralPatch.CentralPatchEuler.face_count hs root hiS hd (by omega) R⟩⟩

theorem frame_of_competitor {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (cap : R ≤ workingUpper) : Nonempty (Frame D.center D.rho D.boundary) := by
  let : NeZero D.m := ⟨D.positive.ne'⟩
  have lo := fourteen_le_boundary D cap
  have hi := D.within_budget
  apply exists_frame D.boundary D.normalizedCover (D.rho_lt.trans_le cap) D.prepared.private_points
  change D.m ≤ D.B+12
  omega

theorem Frame.full_at_nine {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d}
    (A : Frame d σ C) (hc : (interiorSites d).card=9) :
    originalBlock A.root=interiorSites d := by
  apply Finset.eq_of_subset_of_card_le (originalBlock_subset A.root)
  rw [hc]
  exact A.nine

theorem full_at_seventeen {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Frame D.center D.rho D.boundary) (hb : D.B=17) (hm : D.m=26) :
    originalBlock A.root=interiorSites D.center := by
  apply A.full_at_nine
  have hh := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at hh
  omega

end
end DiskCovering.N26.Lower.Classification.ActualCentral
