module

public import DiskCovering.N28.Lower.Classification.OwnerWindow
public import DiskCovering.Geometry.CentralPatch.CentralBlockContainment
public import DiskCovering.Geometry.CentralPatch.CentralPatchEuler
public import DiskCovering.Geometry.Circle.UnitCircleCover
public import DiskCovering.Geometry.UnitDiskVoronoi.ActualDiagram
meta import DiskCovering.N28.Lower.Classification.OwnerWindow
meta import DiskCovering.Geometry.CentralPatch.CentralBlockContainment
meta import DiskCovering.Geometry.CentralPatch.CentralPatchEuler
meta import DiskCovering.Geometry.Circle.UnitCircleCover
meta import DiskCovering.Geometry.UnitDiskVoronoi.ActualDiagram

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.ActualCentral
open Root (upperRadius upperRadiusQ)
open Geometry.Radial (radialProjectionAt)
open Geometry.Basic (length restrictCenters sqNorm sqNorm_scale unitDisk_iff vsmul)
open Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell cell_distance_le)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralPatchBarrier Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open scoped Classical BigOperators
noncomputable section

private def L : ℝ := (121/50)*upperRadius

private theorem positive_L : 0 < L := by norm_num [L,upperRadius,upperRadiusQ]
private theorem unit_L : L ≤ 1 := by norm_num [L,upperRadius,upperRadiusQ]
private theorem margin {σ : ℝ} (hu : σ < upperRadius) : L+2*σ < 1 := by
  have h : L+2*upperRadius < 1 := by norm_num [L,upperRadius,upperRadiusQ]
  linarith

private theorem shell_distance {n : ℕ} {d : Fin n → Point} {σ : ℝ}
    (hc : covers n d σ) (hu : σ < upperRadius) (i : Fin n) (hi : i ∈ shellSites d) :
    σ < length (d i) := by
  have h := shell_far hc hi
  have hU : upperRadius < 1/4 := by norm_num [upperRadius,upperRadiusQ]
  linarith

/-- All the disks in this cover are indexed by the original block, including the disk
that replaces a branch outside the block at its original separating site. -/
private theorem block_covers {n : ℕ} [NeZero n] {d : Fin n → Point} {σ : ℝ}
    (D : CutData d) (hc : covers n d σ) (hu : σ < upperRadius) :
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

theorem ten_block {n : ℕ} [NeZero n] {d : Fin n → Point} {σ : ℝ}
    (D : CutData d) (hc : covers n d σ) (hu : σ < upperRadius) : 10 ≤ D.block.card := by
  by_contra h
  obtain ⟨e,he⟩ := DiskCovering.N28.Lower.Classification.OwnerWindow.extend_to_nine (block_covers D hc hu) (by omega)
  have hratio : σ/L < 50/121 := (div_lt_iff₀ positive_L).mpr (by dsimp [L]; linarith)
  have hroot : (50/121:ℝ) < Real.sqrt 2 - 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]
  exact DiskCovering.N28.Lower.Classification.OwnerWindow.nine_blocker e _ he (hratio.trans hroot)

private theorem seventh_sine : Exact.Interval.RationalTrig50.checkSmallSinPi (1/7)
    ⟨4338/10000,4340/10000⟩ = true := by native_decide

theorem eight_shell {n : ℕ} [NeZero n] {d : Fin n → Point} {σ : ℝ}
    (D : CutData d) (hc : covers n d σ) (hu : σ < upperRadius) :
    8 ≤ D.blockShell.card := by
  let p : ↥D.blockShell → Point := fun i => vsmul (1/L) (radialProjectionAt L (d i))
  have hr : σ/L < 50/121 := (div_lt_iff₀ positive_L).mpr (by dsimp [L]; linarith)
  have h0 := div_nonneg hc.1 positive_L.le
  have hcircle := Geometry.Circle.UnitCircleCover.one_le_sum_arcsin p (fun _ => σ/L)
    (fun _ => h0) (fun _ => by linarith) (by
      intro u hu'
      obtain ⟨i,hi,hd⟩ := projected_circle_cover D hc positive_L unit_L (margin hu)
        (shell_distance hc hu) u hu'
      exact ⟨⟨i,hi⟩,hd⟩)
  have hsum : 1 ≤ (D.blockShell.card:ℝ)*(Real.arcsin (σ/L)/Real.pi) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hcircle
  have hsin := DiskCovering.N28.Lower.Classification.OwnerWindow.asin_lt_phase (x:=σ/L) (a:=1/7) ⟨by linarith,by linarith⟩
    (by norm_num) seventh_sine (by norm_num; linarith)
  norm_num at hsin
  have he : Real.arcsin (σ/L)/Real.pi < 1/7 :=
    (div_lt_iff₀ Real.pi_pos).mpr (by linarith)
  have hpos : 0 ≤ Real.arcsin (σ/L)/Real.pi :=
    div_nonneg (Real.arcsin_nonneg.mpr h0) Real.pi_pos.le
  by_contra h
  have h7 : D.blockShell.card ≤ 7 := by omega
  have h7r : (D.blockShell.card:ℝ) ≤ 7 := by exact_mod_cast h7
  linarith [mul_le_mul_of_nonneg_right h7r hpos]

/-- The root, rim, inside and exterior faces, and support map all retain their
indices in the input diagram. The radius is that of the submitted strict cover. -/
structure Frame {n : ℕ} (d : Fin n → Point) (σ : ℝ) (C : BoundaryCycle d) where
  diagram : RadialDiagram d σ
  sameCycle : diagram.cycle = C
  root : InteriorVertex d
  rootCell : VoronoiCell d root.val (0,0)
  rootDeep : root.val ∉ shellSites d
  ten : 10 ≤ (originalBlock root).card
  deep : deepSites d ⊆ originalBlock root
  rim : Geometry.CentralPatch.CentralPatchBoundary.Data d (originalBlock root)
  eight : 8 ≤ rim.size
  root_off_rim : rim.size < (originalBlock root).card
  faces : (Geometry.CentralPatch.CentralPatchEuler.faceSets d (originalBlock root)).card + rim.size + 2 =
    2*(originalBlock root).card

theorem exists_frame {n : ℕ} [NeZero n] {d : Fin n → Point} {σ : ℝ}
    (C : BoundaryCycle d) (hs : NormalizedCover d σ) (hu : σ < upperRadius)
    (hp : PrivateWitnesses d σ) (hn : n ≤ C.count+13) : Nonempty (Frame d σ C) := by
  have hhalf : σ < 1/4 := hu.trans (by norm_num [upperRadius,upperRadiusQ])
  obtain ⟨i,hi,hcell⟩ := deep_contains_origin hs.covering hhalf positive_L unit_L (margin hu)
  obtain ⟨hiI,hiS⟩ := Finset.mem_sdiff.mp hi
  let root : InteriorVertex d := ⟨i,hiI⟩
  let D := cutData root hcell (deep_bypass hs)
  have h10 : 10 ≤ (originalBlock root).card := ten_block D hs.covering hu
  have hcard := boundary_card_add_interior_card d
  rw [← C.count_eq_boundary_card] at hcard
  have hd := all_deep_in_originalBlock hs hp root (by omega)
  let R := Geometry.CentralPatch.CentralPatchBoundary.of_normalizedCover hs root hiS hd (by omega)
  have h8 : 8 ≤ R.size := by
    rw [R.size_eq_shell_card]
    exact eight_shell D hs.covering hu
  have hlo : R.size < (originalBlock root).card := by
    rw [R.size_eq_shell_card]
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.inter_subset_left, ?_⟩
    intro heq
    have hin : root.val ∈ originalBlock root ∩ shellSites d := heq.symm ▸ origin_mem root
    exact hiS (Finset.mem_inter.mp hin).2
  exact ⟨⟨⟨hs, by linarith, C⟩, rfl, root, hcell, hiS, h10, hd, R, h8, hlo,
    Geometry.CentralPatch.CentralPatchEuler.face_count hs root hiS hd (by omega) R⟩⟩

theorem Frame.saturated {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d}
    (A : Frame d σ C) (hb : n = C.count+10) :
    originalBlock A.root = interiorSites d ∧
      ((A.rim.size = 8 ∧ (deepSites d).card = 2) ∨
       (A.rim.size = 9 ∧ (deepSites d).card = 1)) := by
  have hc := boundary_card_add_interior_card d
  rw [← C.count_eq_boundary_card] at hc
  have hI : (interiorSites d).card = 10 := by omega
  have hQ := Finset.eq_of_subset_of_card_le (originalBlock_subset A.root)
    (by rw [hI]; exact A.ten)
  have hS : shellSites d ⊆ interiorSites d := Finset.filter_subset _ _
  have hk : A.rim.size = (shellSites d).card := calc
    _ = (originalBlock A.root ∩ shellSites d).card := A.rim.size_eq_shell_card
    _ = (shellSites d).card := by rw [hQ, Finset.inter_eq_right.mpr hS]
  have hsize : A.rim.size < 10 := A.root_off_rim.trans_le
    (by rw [hQ, hI])
  have hsum := shell_card_add_deep_card d
  have h8 := A.eight
  exact ⟨hQ,by omega⟩

end
end DiskCovering.N28.Lower.Classification.ActualCentral
