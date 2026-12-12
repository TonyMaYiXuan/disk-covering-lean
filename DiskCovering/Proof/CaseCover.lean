module

public import DiskCovering.Proof.StrictCompetitor

@[expose] public section

namespace DiskCovering.Proof

/-- A strict covering supplies an actual realization in one classified branch.
The model can depend on the prepared radius, which retains both strict
inequalities. Branch refutations consume that very model at that radius. -/
def StrictCaseCover {Case : Type*} {Model : ℝ → Type*} (n : ℕ) (R : ℝ)
    (realizes : ∀ ρ, Case → Model ρ → Prop) : Prop :=
  ∀ (centers : Fin n → Point) (r : ℝ), covers n centers r → r < R →
    ∃ (ρ : ℝ) (k : Case) (m : Model ρ), r < ρ ∧ ρ < R ∧ realizes ρ k m

namespace StrictCaseCover

theorem no_strict_cover {Case : Type*} {Model : ℝ → Type*} {n : ℕ} {R : ℝ}
    {realizes : ∀ ρ, Case → Model ρ → Prop}
    (classify : StrictCaseCover n R realizes)
    (refute : ∀ ρ k m, ρ < R → realizes ρ k m → False) : NoStrictCover n R := by
  intro centers r hcover hr
  obtain ⟨ρ, k, m, _, hρ, hrealizes⟩ := classify centers r hcover hr
  exact refute ρ k m hρ hrealizes

/-- Dispatch an actual realization to the distinguished candidate or the
remaining branches. Membership and all geometric hypotheses are kept by
the same realization predicate in both arms. -/
theorem no_strict_cover_of_candidate {Case : Type*} {Model : ℝ → Type*}
    {n : ℕ} {R : ℝ} {realizes : ∀ ρ, Case → Model ρ → Prop}
    (classify : StrictCaseCover n R realizes) (candidate : Case)
    (candidate_excluded : ∀ ρ m, ρ < R → realizes ρ candidate m → False)
    (residual_excluded : ∀ ρ k m, k ≠ candidate → ρ < R → realizes ρ k m → False) :
    NoStrictCover n R := by
  classical
  apply classify.no_strict_cover
  intro ρ k m hρ hrealizes
  by_cases hk : k = candidate
  · subst k
    exact candidate_excluded ρ m hρ hrealizes
  · exact residual_excluded ρ k m hk hρ hrealizes

end StrictCaseCover
end DiskCovering.Proof
