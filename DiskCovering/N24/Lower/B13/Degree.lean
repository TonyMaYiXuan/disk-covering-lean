module

public import DiskCovering.N24.Lower.B13.StarPrices
public import DiskCovering.N24.Lower.Minimality.B13OwnerArea
public import DiskCovering.N24.Lower.B14.ShellArea
public import DiskCovering.Geometry.FiniteComplex.FiniteSubcomplexFilling
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar

@[expose] public section

namespace DiskCovering.N24.Lower.B13.Degree
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice
open scoped BigOperators Classical
noncomputable section

private theorem height_at (t : ℝ) :
    DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice.area t (Real.pi/2-t/2) (Real.pi/2-t/2)=height t := by
  rw [DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice.area,height,Real.sin_pi_div_two_sub]
  have H : Real.cos t=2*(Real.cos (t/2))^2-1 := by
    convert Real.cos_two_mul (t/2) using 1; ring_nf
  rw [H]; ring

private theorem shape (C : Certificate) (ok : C.check=true) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) Real.pi)
    (hb : C.b.price=0) (hc : C.c.price=0) : height t+(C.a.price:ℝ)*t≤(C.upper:ℝ) := by
  have half : 0≤Real.pi/2-t/2 := by linarith only [ht.2]
  have H := certificate_sound C ok ht.1 half half (by ring : t+(Real.pi/2-t/2)+(Real.pi/2-t/2)=Real.pi)
  simpa only [height_at,hb,hc,Rat.cast_zero,zero_mul,add_zero] using H

theorem positive_height {t : ℝ} (ht : t∈Set.Icc (0:ℝ) Real.pi) :
    height t+t/2≤1873268/1000000 := by
  have h := shape DiskCovering.N24.Lower.B13.StarPrices.positive DiskCovering.N24.Lower.B13.StarPrices.positive_checked ht rfl rfl
  norm_num [DiskCovering.N24.Lower.B13.StarPrices.positive] at h
  linarith only [h]

theorem negative_height {t : ℝ} (ht : t∈Set.Icc (0:ℝ) Real.pi) :
    height t-t/2≤822291/1000000 := by
  have h := shape DiskCovering.N24.Lower.B13.StarPrices.negative DiskCovering.N24.Lower.B13.StarPrices.negative_checked ht rfl rfl
  norm_num [DiskCovering.N24.Lower.B13.StarPrices.negative] at h
  linarith only [h]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem positive_radius : 0<D.rho := by
  let i : Fin D.B := ⟨0,D.boundary.count_pos⟩
  exact (Real.sin_pos_of_pos_of_lt_pi (D.halfArc_pos i)
    ((D.halfArc_lt_pi_div_six i).trans (by linarith [Real.pi_pos]))).trans_le (D.halfArc_sine_le i)

theorem total_loss (hR : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) :
    (∑ f : VoronoiFace D.center, (A*D.rho^2-Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)) < (6493/10000)*D.rho^2 := by
  have hf := Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half
  change (voronoiFaces D.center).card+D.B+2=2*D.m at hf
  have hsize : Fintype.card (VoronoiFace D.center)=33 := by rw [Fintype.card_coe]; omega
  have hl := Minimality.B13OwnerArea.sharp_area_actual D hR hb
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,hsize,nsmul_eq_mul,Nat.cast_ofNat]
  have ha := mul_le_mul_of_nonneg_right DiskCovering.N24.Lower.B14.coarse_A (sq_nonneg D.rho)
  linarith only [hl,ha,sq_pos_of_pos (positive_radius D)]

private theorem within_total (v : Fin D.m) :
    (∑ f : IncidentFace D.center v, (A*D.rho^2-Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val)) ≤
      ∑ f : VoronoiFace D.center, (A*D.rho^2-Geometry.UnitDiskVoronoi.VoronoiStarArea.area f) := by
  rw [Geometry.FiniteComplex.FiniteCycleFilling.sum_predicate (fun f : VoronoiFace D.center => v∈f.val)
    (fun f => A*D.rho^2-Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun f _ _ => sub_nonneg.mpr (DiskCovering.N24.Lower.B14.original_face_area_le D.normalizedCover f))

/-- All full original interior stars have 5, 6 or 7 sites on their links. -/
theorem range (hR : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24)
    (v : Fin D.m) (hi : v∉unitBoundaryCells D.center) :
    5≤(neighbors D.center v).card ∧ (neighbors D.center v).card≤7 := by
  have total := (within_total D v).trans_lt (total_loss D hR hb hm)
  have hmin := interior_degree_at_least_four D.normalizedCover D.prepared.private_points v hi
  have hr := sq_pos_of_pos (positive_radius D)
  constructor
  · by_contra! hn
    have hd : (neighbors D.center v).card=4 := by omega
    have H := Geometry.UnitDiskVoronoi.VoronoiStarArea.sum_affine D.normalizedCover hi (-(1/2)) (1873268/1000000)
      (fun x hx=> by linarith only [positive_height hx])
    rw [hd] at H
    have ha : (1298/1000:ℝ) ≤ A := by
      have hs := (Real.le_sqrt (by norm_num : (0:ℝ)≤1731/1000) (by norm_num : (0:ℝ)≤3)).mpr
        (by norm_num : ((1731/1000:ℝ)^2≤3))
      unfold A; linarith only [hs]
    have H₁ := mul_le_mul_of_nonneg_right ha hr.le
    have H₂ := mul_lt_mul_of_pos_right Real.pi_gt_d20 hr
    have hsum :
        (4*(A-1873268/1000000)+(1/2)*(2*Real.pi))*D.rho^2 ≤
          ∑ f : IncidentFace D.center v, (A*D.rho^2-Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val) := by
      convert H using 1; ring
    nlinarith only [total, hsum, H₁, H₂, hr]
  · by_contra! hn
    have H := Geometry.UnitDiskVoronoi.VoronoiStarArea.eight_le_loss D.normalizedCover hi (by omega)
    linarith only [total,H,hr]

end
end DiskCovering.N24.Lower.B13.Degree
