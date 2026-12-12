module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalNetwork
public import DiskCovering.N30.Lower.Classification.OwnerAreaBudget
public import DiskCovering.N30.Lower.Classification.StrictCases
public import DiskCovering.N30.Lower.B16.Individual.RimFlux

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineArea
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)

open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi B16.StarFaceGeometry B16.TwoFiveStars
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff Energy.Schur.Exact.HermitianSchur
open scoped BigOperators Classical
noncomputable section

theorem maximum_upper : maximumArea≤(maximum:ℝ) := by
  have h : Real.sqrt 3 < (17320508076/10^10:ℝ) := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3), Real.sqrt_nonneg 3]
  norm_num [maximum,maximumArea]
  linarith only [h]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem amount (f : D.Face) : area f D.rho≤(maximum:ℝ) :=
  (sub_nonneg.mp (tax_nonneg D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f)).trans maximum_upper

theorem faces_bound (u : Finset D.Face) (hr : D.rho≤(U:ℝ)) :
    D.rho^2 * (∑f∈u,area f D.rho) ≤ ((u.card:ℝ)*(maximum:ℝ))*(U:ℝ)^2 := by
  have h:= Finset.sum_le_sum (s:=u) (fun f _ => amount D f)
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  have square:=pow_le_pow_left₀ D.radius_nonneg hr 2
  have pos : 0≤(maximum:ℝ):=by norm_num [maximum]
  calc
    _ ≤ D.rho^2*((u.card:ℝ)*(maximum:ℝ)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = ((u.card:ℝ)*(maximum:ℝ))*D.rho^2 := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left square (mul_nonneg (Nat.cast_nonneg _) pos)

/-- Remove only distinct actual positive faces. The fee is exactly that of the other original faces. -/
theorem complement {d : ℕ} (f : Fin d ↪ D.Face) (hb : D.B=17) (hm : D.m=30)
    (hr : D.rho≤(U:ℝ)) :
    Classification.OwnerAreaBudget.flux D/2 - D.rho^2*(∑j,area (f j) D.rho)
      ≤ ((41-d:ℕ):ℝ)*(maximum:ℝ)*(U:ℝ)^2 := by
  let kept:=Finset.univ.image f
  let other:=(Finset.univ : Finset D.Face)\kept
  have keepCard : kept.card=d:=by simp [kept,Finset.card_image_of_injective _ f.injective]
  have restCard : other.card+(kept.card)=Fintype.card D.Face:=by
    change ((Finset.univ : Finset D.Face) \ kept).card + kept.card = Fintype.card D.Face
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
  have card:=Classification.UnifiedKernels.OriginalNetwork.face_count D
  have size : other.card=41-d:=by omega
  have split:=Finset.sum_sdiff (f:=fun f : D.Face=>area f D.rho) (Finset.subset_univ kept)
  rw [show (∑z∈kept,area z D.rho)=∑j,area (f j) D.rho from Finset.sum_image f.injective.injOn] at split
  change (∑z∈other,area z D.rho)+(∑j,area (f j) D.rho)=_ at split
  have h:=faces_bound D other hr
  rw [size] at h
  rw [Classification.OwnerAreaBudget.flux_eq,←split]
  linarith only [h]

/-- The shell loop encloses precisely the original triangles defining its central patch. -/
theorem shell {Q : Finset (Fin D.m)} (P : Data D.center Q) (hr : D.rho≤(U:ℝ)) :
    B16.Individual.RimFlux.flux D P/2 ≤
      (((faces D.center Q).card:ℝ)*(maximum:ℝ))*(U:ℝ)^2 := by
  have sum := B16.Individual.RimFlux.flux_eq D P
  change _=∑f∈faces D.center Q,∑e∈DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f),
    cross (D.center e.1) (D.center e.2) at sum
  simp_rw [Classification.OwnerAreaBudget.face_flux_eq D] at sum
  rw [←Finset.mul_sum] at sum
  have h:=faces_bound D (faces D.center Q) hr
  linarith only [sum,h]

/-- No normalization or orientation assumption is needed for the radius upper bound itself. -/
theorem original_radius {ρ : ℝ} (M : StrictModel ρ) : M.diagram.rho≤(U:ℝ) :=
  (M.diagram.rho_lt.trans radius_lt_upperRadius).le

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineArea
