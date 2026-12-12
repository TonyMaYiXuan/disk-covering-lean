module

public import DiskCovering.N30.Lower.Classification.TwoFanAttachments
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Model
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanAttached
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (length_vsmul_nonneg)
open DiskCovering.Geometry.Basic (Rotation length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_scale unitDisk_iff vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le closest_cell_exists unitBoundaryCells)
open DiskCovering.Geometry.Circle (sqDist_scale)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

/-- Coverage by the original block alone forces its only deep centre into
the same eccentricity interval even with exterior attachments. -/
theorem eccentricity_radial {z : Fin M.diagram.m}
    (hshell : ∀ i∈originalBlock M.root, i≠z → 1-3*M.diagram.rho≤length (M.diagram.center i)) :
    length (M.diagram.center z)≤5*upperRadius-1 := by
  let D := M.diagram
  let L := 1-4*upperRadius
  have hL : 0<L := by norm_num [L,upperRadius,upperRadiusQ]
  have hU := D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨q,u,hu,haxis⟩ := DiskCovering.N30.Lower.Classification.TenDisk.alignment (D.center z)
  let p := q.inverse.apply (-L,0)
  have hp : length p=L := by
    dsimp only [p]
    rw [length,q.inverse.sqNorm_apply]
    simp [sqNorm,Real.sqrt_sq_eq_abs,abs_of_pos hL]
  have htarget : p∈centralDisk (1-2*D.rho) := by
    change sqNorm p≤(1-2*D.rho)^2
    rw [←length_sq,hp]
    exact pow_le_pow_left₀ hL.le (by dsimp [L]; linarith [D.radius_nonneg]) 2
  obtain ⟨i,hi,hrod⟩ := M.autonomous htarget
  have hiz : i=z := by
    by_contra he
    have hfar := hshell i hi he
    have hnear := length_le_radius_of_sqDist_le D.radius_nonneg hrod
    have ht := length_vsub_triangle (D.center i) p (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (D.center i) p,hp] at ht
    dsimp only [L] at ht
    linarith only [ht,hfar,hnear,hU]
  rw [hiz] at hrod
  have he := q.sqDist_apply p (D.center z)
  rw [show q.apply p=(-L,0) from q.apply_inverse _,haxis] at he
  have hdist : (L + u)^2 ≤ D.rho^2 := by
    change sqDist p (D.center z) ≤ D.rho^2 at hrod
    rw [←he] at hrod
    dsimp [sqDist] at hrod
    nlinarith only [hrod]
  have hdu : L+u≤D.rho := by nlinarith only [hdist,hL,hu,D.radius_nonneg]
  have len : length (D.center z)=u := by
    unfold length
    rw [←q.sqNorm_apply (D.center z),haxis]
    simp [sqNorm,Real.sqrt_sq_eq_abs,abs_of_nonneg hu]
  rw [len]
  dsimp only [L] at hdu
  linarith only [hdu,hU]

theorem eccentricity {z : Fin M.diagram.m}
    (hshell : ∀ i∈originalBlock M.root, i≠z → i∈shellSites M.diagram.center) :
    length (M.diagram.center z)≤5*upperRadius-1 :=
  eccentricity_radial M (fun i hi ne=>shell_far M.diagram.covering (hshell i hi ne))

def centers (q : Rotation) (i : Fin M.diagram.m) : Point := vsmul 45820 (q.apply (M.diagram.center i))
def inverseSample (q : Rotation) (p : Point) : Point := q.inverse.apply (vsmul (1/45820) p)

private theorem scale_sample (q : Rotation) (p : Point) :
    vsmul 45820 (q.apply (inverseSample q p))=p := by
  rw [inverseSample,q.apply_inverse]
  ext <;> simp [vsmul]

theorem center_norm (q : Rotation) (i : Fin M.diagram.m) :
    sqNorm (centers M q i)=45820^2*sqNorm (M.diagram.center i) := by
  simp only [centers,sqNorm_scale,q.sqNorm_apply]

private theorem rod (q : Rotation) (p : Point) (i : Fin M.diagram.m)
    (h : sqDist (inverseSample q p) (M.diagram.center i)≤M.diagram.rho^2) :
    sqDist p (centers M q i)≤(45820*M.diagram.rho)^2 := by
  calc
    _ = sqDist (vsmul 45820 (q.apply (inverseSample q p))) (centers M q i) := by rw [scale_sample]
    _ = 45820^2*sqDist (inverseSample q p) (M.diagram.center i) := by rw [centers,sqDist_scale,q.sqDist_apply]
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem scaled_radius : 45820*M.diagram.rho≤9991 := by
  have h := M.diagram.rho_lt.trans radius_lt_upperRadius
  norm_num [upperRadius,upperRadiusQ] at h
  linarith

theorem field_cover (q : Rotation) (p : Point) (hp : sqNorm p≤45820^2) :
    ∃ i, sqDist p (centers M q i)≤10000^2 := by
  have hunit : inUnitDisk (inverseSample q p) := by
    rw [unitDisk_iff,inverseSample,q.inverse.sqNorm_apply,sqNorm_scale]
    linarith only [hp]
  obtain ⟨i,h⟩ := M.diagram.covering.2 _ hunit
  refine ⟨i,(rod M q p i h).trans ?_⟩
  apply pow_le_pow_left₀ (mul_nonneg (by norm_num) M.diagram.radius_nonneg)
  linarith only [scaled_radius M]

theorem inner_cover (q : Rotation) (p : Point) (hp : sqNorm p≤25820^2) :
    ∃ i∈originalBlock M.root, sqDist p (centers M q i)≤10000^2 := by
  have hm : inverseSample q p∈centralDisk (1-2*M.diagram.rho) := by
    change sqNorm (inverseSample q p)≤(1-2*M.diagram.rho)^2
    rw [inverseSample,q.inverse.sqNorm_apply,sqNorm_scale]
    calc
      (1/45820:ℝ)^2*sqNorm p ≤ (1/45820:ℝ)^2*25820^2 := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ = (25820/45820:ℝ)^2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [scaled_radius M]) 2
  obtain ⟨i,hi,h⟩ := M.autonomous hm
  exact ⟨i,hi,(rod M q p i h).trans (pow_le_pow_left₀ (mul_nonneg (by norm_num) M.diagram.radius_nonneg)
    (by linarith only [scaled_radius M]) 2)⟩

theorem boundary_cover (q : Rotation) (p : Point) (hl : 45811^2≤sqNorm p) (hh : sqNorm p≤45820^2) :
    ∃ i∈unitBoundaryCells M.diagram.center, sqDist p (centers M q i)≤10000^2 := by
  let D := M.diagram
  let : NeZero D.m := ⟨D.positive.ne'⟩
  have hp : 45811≤length p := by nlinarith only [hl,length_sq p,length_nonneg p]
  have hp' := length_le_of_sq_le (by norm_num : (0:ℝ)≤45820) hh
  let u := DiskCovering.Geometry.Rod.AngularWitness.unitize p
  have hu : sqNorm u=1 := DiskCovering.Geometry.Rod.AngularWitness.unitize_sqNorm (by linarith only [hp])
  have hut : length u=1 := DiskCovering.Geometry.Rod.AngularWitness.unitize_length (by linarith only [hp])
  let x := q.inverse.apply u
  have hx : sqNorm x=1 := q.inverse.sqNorm_apply u |>.trans hu
  obtain ⟨i,hcell⟩ := closest_cell_exists D.center x ((unitDisk_iff _).mpr hx.le)
  have hO : i∈unitBoundaryCells D.center := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,hcell⟩
  let w := vsmul 45820 u
  have hinv : inverseSample q w=x := by
    change q.inverse.apply (vsmul (1/45820) (vsmul 45820 u))=q.inverse.apply u
    congr 1
    ext <;> dsimp [vsmul] <;> ring
  have hd := rod M q w i (hinv.symm ▸ cell_distance_le D.covering hcell)
  have hd' := length_le_radius_of_sqDist_le (mul_nonneg (by norm_num) D.radius_nonneg) hd
  have he : vsmul (length p) u=p := by
    have hn : length p≠0 := by linarith only [hp]
    ext <;> dsimp [u,DiskCovering.Geometry.Rod.AngularWitness.unitize,vsmul] <;> field_simp [hn]
  have diff : vsub w p=vsmul (45820-length p) u := by
    calc
      vsub w p = vsub w (vsmul (length p) u) := by rw [he]
      _ = _ := by ext <;> dsimp [w,vsub,vsmul] <;> ring
  have near : length (vsub p w)≤9 := by
    rw [length_vsub_swap,diff,length_vsmul_nonneg _ _ (by linarith only [hp']),hut,mul_one]
    linarith only [hp]
  have tri := length_vsub_triangle p w (centers M q i)
  have hb : length (vsub p (centers M q i))≤10000 := by linarith only [tri,near,hd',scaled_radius M]
  refine ⟨i, hO, ?_⟩
  change sqNorm (vsub p (centers M q i)) ≤ (10000 : ℝ)^2
  rw [←length_sq]
  exact pow_le_pow_left₀ (length_nonneg _) hb 2

end
end DiskCovering.N30.Lower.Classification.TwoFanAttached
