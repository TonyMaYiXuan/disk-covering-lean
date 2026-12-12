module

public import DiskCovering.N30.Lower.Classification.EightRim

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ProtectedCore
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification.PhysicalRim
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ}

theorem served_by_deep (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {p : Point} (hp : length p ≤ 1-4*upperRadius) :
    ∃ i ∈ deepSites D.center, sqDist p (D.center i) ≤ D.rho^2 := by
  have hU0 : 0 < upperRadius := by norm_num [upperRadius,upperRadiusQ]
  obtain ⟨i,hi,hd⟩ := central_point_has_interior_owner D.covering
    (show 1-4*upperRadius≤1 by linarith) (by linarith) hp
  refine ⟨i,Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr hi,?_⟩,hd⟩
  intro hs
  have hlen := length_le_radius_of_sqDist_le D.radius_nonneg hd
  have htri := length_vsub_triangle (D.center i) p (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (D.center i) p] at htri
  linarith only [shell_far D.covering hs,htri,hlen,hp,hU]

/-- The single genuine deep disk covers the closed central protected disk,
including the antipodal point on the line of its center. -/
theorem eccentricity (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {z : Fin D.m} (hz : deepSites D.center={z}) : length (D.center z) ≤ 5*upperRadius-1 := by
  let L := 1-4*upperRadius
  have hpos : 0 < L := by norm_num [L,upperRadius,upperRadiusQ]
  obtain ⟨q,u,hu,haxis⟩ := DiskCovering.N30.Lower.Classification.TenDisk.alignment (D.center z)
  let p : Point := q.inverse.apply (-L,0)
  have hp : length p=L := by
    dsimp only [p]
    rw [length,q.inverse.sqNorm_apply]
    simp [sqNorm,Real.sqrt_sq_eq_abs,abs_of_pos hpos]
  obtain ⟨i,hi,hrods⟩ := served_by_deep D hU hp.le
  rw [hz,Finset.mem_singleton] at hi
  subst i
  have hdist := q.sqDist_apply p (D.center z)
  rw [show q.apply p=(-L,0) from q.apply_inverse _,haxis] at hdist
  have hfar : (L+u)^2 ≤ D.rho^2 := by
    change (-L - u)^2 + (0 - 0)^2 = sqDist p (D.center z) at hdist
    nlinarith only [hdist,hrods]
  have hcenter : length (D.center z)=u := by
    have hs := q.sqNorm_apply (D.center z)
    rw [haxis] at hs
    unfold length
    rw [←hs]
    simp [sqNorm,Real.sqrt_sq_eq_abs,abs_of_nonneg hu]
  rw [hcenter]
  have he : L+u ≤ D.rho := by nlinarith only [hfar,D.radius_nonneg,hu,hpos]
  dsimp [L] at he
  linarith only [he,hU]

theorem card_of_rim (D : RadialStrictVoronoiCover n R)
    (root : InteriorVertex D.center) (hQ : originalBlock root=interiorSites D.center)
    (hN : D.m=D.B+11) (P : Data D.center (originalBlock root)) :
    (deepSites D.center).card+P.size=11 := by
  have hs : shellSites D.center ⊆ interiorSites D.center := Finset.filter_subset _ _
  have he := P.size_eq_shell_card
  have hrim : P.size = (interiorSites D.center ∩ shellSites D.center).card :=
    he.trans (congrArg (fun s => (s ∩ shellSites D.center).card) hQ)
  rw [Finset.inter_eq_right.mpr hs] at hrim
  have ho : D.B = (unitBoundaryCells D.center).card := D.boundary.count_eq_boundary_card
  have hn := boundary_card_add_interior_card D.center
  have hd := shell_card_add_deep_card D.center
  omega

end
end DiskCovering.N30.Lower.Classification.ProtectedCore
