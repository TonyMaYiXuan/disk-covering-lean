module

public import DiskCovering.N16.Lower.Classification.CaseRealization
public import DiskCovering.N16.Lower.Classification.FanCaseAll
public import DiskCovering.Proof.CaseCover

@[expose] public section

/-! Transport an actual strict cover to one of the 34 retained fan targets,
retaining the case identity for the downstream exclusions. -/

namespace DiskCovering.N16.Classification

open DiskCovering.N16.Root DiskCovering.N16.Residual.Forest

open DiskCovering
open DiskCovering.N16
open DiskCovering.N16.Classification.Model
open DiskCovering.N16.Classification

noncomputable section

def FanSourceGoal : Prop :=
  ∀ (ρ : ℝ) (s : TwoCoreInput ρ),
    ∃ (key : FanKey) (source : ℕ → ℕ) (start : ℕ) (reverse : Bool),
      key ∈ fanDomain ∧ key.boundary = s.B ∧ start < s.B ∧
      (∀ i < s.B, source i =
        twoCoreTurnAnchorIndex s.B (cyclicTurnIndex s.B start i reverse)) ∧
      (∀ e ∈ auxiliary key.boundary (fanFaces key),
        (source e.1,source e.2) ∈ auxiliary s.B s.faces ∨
        (source e.2,source e.1) ∈ auxiliary s.B s.faces) ∧
      RetainedFanModels key

theorem target_case_of_fan_source (prepare : GeometryGoal) (smallCycle : SmallCycleGoal)
    (extract : FanSourceGoal)
    (centers : Fin 16 → Point) (r : ℝ) (hcover : covers 16 centers r) (hr : r < radius) :
    ∃ (ρ : ℝ) (k : Fin 176) (u : Fin 16 → ℝ) (z : ℕ → Point),
      r < ρ ∧ ρ < radius ∧ k ∈ actual34 ∧ CaseRealization k u z ρ := by
  obtain ⟨ρ,hrρ,hρ,⟨s⟩⟩ := prepare smallCycle centers r hcover hr
  obtain ⟨key,source,start,reverse,hmem,hB,hstart,hanchor,hsource,hretained⟩ := extract ρ s
  obtain ⟨k,u,z,htarget,hcase⟩ :=
    fan_domain_target_case ρ s key hmem hB hretained source start hstart reverse hanchor hsource
  exact ⟨ρ,k,u,z,hrρ,hρ,htarget,hcase⟩

def FanCaseRealization (ρ : ℝ) (k : Fin 176)
    (model : (Fin 16 → ℝ) × (ℕ → Point)) : Prop :=
  k ∈ actual34 ∧ CaseRealization k model.1 model.2 ρ

theorem case_cover_of_fan_source (prepare : GeometryGoal) (smallCycle : SmallCycleGoal)
    (extract : FanSourceGoal) : StrictCaseCover 16 radius FanCaseRealization := by
  intro centers r hcover hr
  obtain ⟨ρ, k, u, z, hrρ, hρ, htarget, hcase⟩ :=
    target_case_of_fan_source prepare smallCycle extract centers r hcover hr
  exact ⟨ρ, k, (u, z), hrρ, hρ, htarget, hcase⟩

end
end DiskCovering.N16.Classification
