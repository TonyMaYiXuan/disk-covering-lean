module

public import DiskCovering.N24.Lower.Classification.CaseCover

@[expose] public section

namespace DiskCovering.N24.Lower.Classification
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Proof (NoStrictCover)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

def Excluded (R : ℝ) (k : Layer) : Prop :=
  ∀ (ρ : ℝ) (D : RadialStrictVoronoiCover 24 R), ρ < R → Realizes R ρ k D → False

theorem no_strict_cover_of_layers {R : ℝ} (hR : R ≤ comparisonRadius)
    (h13 : Excluded R .b13) (h14 : Excluded R .b14)
    (h15 : Excluded R .b15) (h16 : Excluded R .b16) : NoStrictCover 24 R := by
  apply (classify R hR).no_strict_cover
  intro ρ k D hρ h
  cases k with
  | b13 => exact h13 ρ D hρ h
  | b14 => exact h14 ρ D hρ h
  | b15 => exact h15 ρ D hρ h
  | b16 => exact h16 ρ D hρ h

end DiskCovering.N24.Lower.Classification
