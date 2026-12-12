module

public import DiskCovering.Proof.BranchRefutation
public import DiskCovering.N19.Lower.Classification.RawAssembly
public import DiskCovering.N19.Lower.Classification.ActualCensus
public import DiskCovering.N19.Lower.Energy.Scalar.Foundation

@[expose] public section

namespace DiskCovering.N19.Lower.Classification
open Root (radius)
open DiskCovering.Proof (StrictCaseCover)

open DiskCovering.N19.Lower.Classification.Model

inductive CircleBranch where
  | firstFour
  | hexagon

abbrev CircleModel (ρ : ℝ) := {circle : RawAssembly.NormalizedCircle ρ // FilledCircle circle.raw}

/-- The filling retains the labels, owners, and face witnesses of its raw circle. -/
def CircleRealization (ρ : ℝ) (branch : CircleBranch)
    (model : CircleModel ρ) : Prop :=
  match branch with
  | .firstFour => FirstFourFamilies model.1.raw
  | .hexagon => HexagonFamily model.1.raw

theorem actual_case_cover : StrictCaseCover 19 radius CircleRealization := by
  apply Proof.BranchRefutation.caseCover_of_prepared
  · intro centers r hcover hsmall
    obtain ⟨ρ, hrρ, hρ, ⟨circle⟩⟩ := RawAssembly.geometry_with_normalization hcover hsmall
    exact ⟨ρ, ⟨circle, ActualCensus.filled DiskCovering.N19.Lower.Energy.Scalar.Foundation.actual circle.raw⟩, hrρ, hρ⟩
  · intro ρ model _
    rcases model.2.families with hfour | hhexagon
    · exact ⟨.firstFour, hfour⟩
    · exact ⟨.hexagon, hhexagon⟩

end DiskCovering.N19.Lower.Classification
