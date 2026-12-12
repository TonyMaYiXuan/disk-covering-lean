module

public import DiskCovering.N21.Configuration
public import DiskCovering.N21.Root.Actual
public import DiskCovering.N21.Lower.Classification.HighBoundary
public import DiskCovering.N21.Lower.Classification.SupportedCore
public import DiskCovering.Proof.CaseCover

@[expose] public section

/-!
Stable mathematical interface for the 21-disk proof.

The actual root bounds drive the boundary count. The three branch goals
quantify over the same normalized strict competitor and physical support
cycle. Completion supplies the covering and the branch exclusions.
-/

namespace DiskCovering.N21.Lower.Classification.ProofInterface
open DiskCovering.Proof (StrictCaseCover)


noncomputable section

theorem radius_le_upperRadius : radius≤(upperRadius : ℝ) := by
  exact Root.root_radius_bounds.2.le.trans (by norm_num [Root.radiusUpper,upperRadius])

/-- All physical B12 strict competitors, without an assumed inner type. -/
def Boundary12Goal : Prop :=
  ∀ D : StrictVoronoiCover radius, D.ActualAngularCycle → D.B = 12 → False

/-- The sharp B13 exit permits equality only at or above the same radius.
Its proof also excludes every noncandidate B13 branch. -/
def Boundary13Goal : Prop :=
  ∀ D : StrictVoronoiCover radius, D.ActualAngularCycle → D.B = 13 → radius ≤ D.rho

/-- All physical B14 strict competitors, without assumed wheel/kernel data. -/
def Boundary14Goal : Prop :=
  ∀ D : StrictVoronoiCover radius, D.ActualAngularCycle → D.B = 14 → False

abbrev SupportedCover := Σ D : StrictVoronoiCover radius, D.ActualAngularCycle

def BoundaryRealization (ρ : ℝ) (k : Fin 3) (model : SupportedCover) : Prop :=
  model.1.rho = ρ ∧ model.1.B = 12 + k.val

theorem actual_case_cover : StrictCaseCover 21 radius BoundaryRealization := by
  intro c r hc hr
  have hR := radius_le_upperRadius.trans_lt upperRadius_lt_half
  obtain ⟨D, hrD⟩ := reduce_strict_cover hc hr hR
  obtain ⟨C⟩ := D.actual_angular_cycle_exists radius_le_upperRadius
  rcases D.boundary_cases radius_le_upperRadius with hB | hB | hB
  · exact ⟨D.rho, 0, ⟨D, C⟩, hrD, D.rho_lt, rfl, hB⟩
  · exact ⟨D.rho, 1, ⟨D, C⟩, hrD, D.rho_lt, rfl, hB⟩
  · exact ⟨D.rho, 2, ⟨D, C⟩, hrD, D.rho_lt, rfl, hB⟩

/-- Actual strict-cover normalization and the proved low/high boundary
exclusions reduce every original 21-disk competitor to exactly these
three supplied branch theorems. -/
theorem no_strict_cover_of_branches
    (h12 : Boundary12Goal) (h13 : Boundary13Goal) (h14 : Boundary14Goal)
    {c : Fin 21→Point} {s : ℝ} (hc : covers 21 c s) (hs : s<radius) : False := by
  refine actual_case_cover.no_strict_cover ?_ c s hc hs
  rintro ρ k ⟨D, C⟩ hρ ⟨hmodel, hB⟩
  fin_cases k
  · exact h12 D C hB
  · exact (not_lt_of_ge (h13 D C hB)) (hmodel.trans_lt hρ)
  · exact h14 D C hB

end
end DiskCovering.N21.Lower.Classification.ProofInterface
