module

public import DiskCovering.Geometry.Basic.PreparedCover
public import DiskCovering.Proof.CaseCover

@[expose] public section

namespace DiskCovering.Proof.StrictCaseCover
open Geometry.Basic (PreparedRadialCover prepare_strict_radial_cover)

/-- Use the common radial normalization on an arbitrary strict competitor.
The case proof receives the irredundant prepared cover at its actual radius
and constructs the model that its branch exclusion will consume. -/
theorem of_prepared_radial {Case : Type*} {Model : ℝ → Type*}
    {n : ℕ} {R : ℝ} {realizes : ∀ ρ, Case → Model ρ → Prop} (hR : R < 1)
    (classify : ∀ ρ, PreparedRadialCover n ρ → ρ < R → ∃ k model, realizes ρ k model) :
    StrictCaseCover n R realizes := by
  intro centers r hc hr
  obtain ⟨ρ, hrρ, hρ, ⟨cover⟩⟩ := prepare_strict_radial_cover hc hr hR
  obtain ⟨k, model, realized⟩ := classify ρ cover hρ
  exact ⟨ρ, k, model, hrρ, hρ, realized⟩

end DiskCovering.Proof.StrictCaseCover
