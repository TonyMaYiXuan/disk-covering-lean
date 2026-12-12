module

public import DiskCovering.Proof.CaseCover

@[expose] public section

namespace DiskCovering.Proof.BranchRefutation

abbrev Domain (Case : Type*) (Model : ℝ → Type*) := ∀ ρ, Case → Model ρ → Prop

variable {Case : Type*} {Model : ℝ → Type*}

theorem caseCover_of_prepared {n : ℕ} {R : ℝ} {realizes : Domain Case Model}
    (prepare : ∀ centers r, covers n centers r → r < R →
      ∃ (ρ : ℝ) (_ : Model ρ), r < ρ ∧ ρ < R)
    (complete : ∀ ρ (model : Model ρ), ρ < R → ∃ k, realizes ρ k model) :
    StrictCaseCover n R realizes := by
  intro centers r hc hr
  obtain ⟨ρ, model, hslack, hbelow⟩ := prepare centers r hc hr
  obtain ⟨k, hmodel⟩ := complete ρ model hbelow
  exact ⟨ρ, k, model, hslack, hbelow, hmodel⟩

def Excludes (R : ℝ) (realizes domain : Domain Case Model) : Prop :=
  ∀ ρ k model, ρ < R → realizes ρ k model → domain ρ k model → False

/-- A split must cover the full source domain on the same realized model. -/
theorem excludes_of_cover {R : ℝ} {realizes source : Domain Case Model} {I : Type*}
    (domains : I → Domain Case Model)
    (cover : ∀ ρ k model, ρ < R → realizes ρ k model → source ρ k model →
      ∃ i, domains i ρ k model) (exclude : ∀ i, Excludes R realizes (domains i)) :
    Excludes R realizes source := by
  intro ρ k model hρ hmodel hsource
  obtain ⟨i, hdomain⟩ := cover ρ k model hρ hmodel hsource
  exact exclude i ρ k model hρ hmodel hdomain

/-- Localization or relaxation must send each source realization into the
excluded domain, while retaining its classified model and radius. -/
theorem excludes_of_transport {R : ℝ} {realizes source target : Domain Case Model}
    (transport : ∀ ρ k model, ρ < R → realizes ρ k model →
      source ρ k model → target ρ k model) (exclude : Excludes R realizes target) :
    Excludes R realizes source :=
  fun ρ k model hρ hmodel hsource =>
    exclude ρ k model hρ hmodel (transport ρ k model hρ hmodel hsource)

variable {Certificate Source : Type*}

/-- Construct a realized source of the given certificate from the same
classified model. The source identity and geometric realization travel together. -/
def Binds (R : ℝ) (realizes domain : Domain Case Model)
    (inInput : Certificate → Source → Prop)
    (inputRealization : ∀ ρ, Case → Model ρ → Source → Prop) (cert : Certificate) : Prop :=
  ∀ ρ k model, ρ < R → realizes ρ k model → domain ρ k model →
    ∃ G, inInput cert G ∧ inputRealization ρ k model G

def Sound (R : ℝ) (check : Certificate → Bool)
    (inInput : Certificate → Source → Prop)
    (inputRealization conclusion : ∀ ρ, Case → Model ρ → Source → Prop) : Prop :=
  ∀ cert, check cert = true → ∀ ρ k model G, ρ < R →
    inInput cert G → inputRealization ρ k model G → conclusion ρ k model G

/-- Continue with the checked conclusion on the same source and realization. -/
theorem excludes_of_checked_then {R : ℝ} {realizes domain : Domain Case Model}
    {check : Certificate → Bool} {inInput : Certificate → Source → Prop}
    {inputRealization conclusion : ∀ ρ, Case → Model ρ → Source → Prop} {cert : Certificate}
    (source : Binds R realizes domain inInput inputRealization cert)
    (sound : Sound R check inInput inputRealization conclusion) (checked : check cert = true)
    (reject : ∀ ρ k model G, ρ < R → inputRealization ρ k model G →
      conclusion ρ k model G → False) :
    Excludes R realizes domain := by
  intro ρ k model hρ hmodel hdomain
  obtain ⟨G, hrow, hrealized⟩ := source ρ k model hρ hmodel hdomain
  exact reject ρ k model G hρ hrealized (sound cert checked ρ k model G hρ hrow hrealized)

theorem excludes_of_checked {R : ℝ} {realizes domain : Domain Case Model}
    {check : Certificate → Bool} {inInput : Certificate → Source → Prop}
    {inputRealization : ∀ ρ, Case → Model ρ → Source → Prop} {cert : Certificate}
    (source : Binds R realizes domain inInput inputRealization cert)
    (sound : Sound R check inInput inputRealization (fun _ _ _ _ => False))
    (checked : check cert = true) : Excludes R realizes domain :=
  excludes_of_checked_then source sound checked (fun _ _ _ _ _ _ h => h)

end DiskCovering.Proof.BranchRefutation
