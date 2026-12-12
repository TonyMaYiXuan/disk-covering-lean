module

public import DiskCovering.Proof.BranchRefutation

@[expose] public section

namespace DiskCovering.Proof.RepresentativeTransport

open DiskCovering.Proof.BranchRefutation

variable {Case Index : Type*} {Model : ℝ → Type*}
  {Representative : Index → ℝ → Type*}

/-- Each source model gives a representative realization at the same radius,
in the complete domain of that very representative's certificate. -/
def Reaches (R : ℝ) (realizes source : Domain Case Model)
    (certifiedDomain : ∀ i ρ, Representative i ρ → Prop) : Prop :=
  ∀ ρ k model, ρ < R → realizes ρ k model → source ρ k model →
    ∃ (i : Index) (target : Representative i ρ), certifiedDomain i ρ target

theorem excludes {R : ℝ} {realizes source : Domain Case Model}
    {certifiedDomain : ∀ i ρ, Representative i ρ → Prop}
    (transport : Reaches R realizes source certifiedDomain)
    (reject : ∀ i ρ (target : Representative i ρ), ρ < R → certifiedDomain i ρ target → False) :
    Excludes R realizes source := by
  intro ρ k model hρ hmodel hsource
  obtain ⟨i, target, htarget⟩ := transport ρ k model hρ hmodel hsource
  exact reject i ρ target hρ htarget

end DiskCovering.Proof.RepresentativeTransport
