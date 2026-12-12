module

public import DiskCovering.N11.Lower.Residual.Data
public import DiskCovering.N11.Lower.Candidate.Geometry

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.ResidualGeometry
open Geometry.Basic (length vsub)
noncomputable section

/-! Fixed realizations for the actual 54 residual slots.  A realization may
come from a perturbed, relabelled minimal subcover; it need not retain the
original covering's centers.  Only the auxiliary rods are used downstream. -/

abbrev Angle := Fin 10 → ℝ

def angleAt (θ : Angle) (i : ℕ) : ℝ :=
  if h : i < 10 then θ ⟨i, h⟩ else 2 * Real.pi

def gap (c : CaseData) (θ : Angle) (i : Fin 10) : ℝ :=
  (if i.val + 1 < c.boundaryCount then angleAt θ (i.val + 1)
    else 2 * Real.pi) - θ i

def OrderedDomain (c : CaseData) (θ : Angle) : Prop :=
  θ 0 = 0 ∧ ∀ i : Fin 10, i.val < c.boundaryCount →
    0 ≤ gap c θ i ∧ gap c θ i ≤ (Candidate.CandidateInput.gapCap : ℝ)

def Realization (c : CaseData) (θ : Angle) (z : ℕ → Point) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ OrderedDomain c θ ∧
    (∀ i : Fin 10, i.val < c.boundaryCount →
      z i.val = (Real.cos (θ i), Real.sin (θ i))) ∧
    (∀ e ∈ completeEdges c, length (vsub (z e.1) (z e.2)) ≤ ρ)

/-- The center argument is kept only for the existing composition interface.
The witness itself is allowed to use the slack-radius perturbation. -/
def residualCase (key : DiskCovering.N11.Lower.Residual.ResidualInput.CaseKey)
    (_centers : Fin 11 → Point) (ρ : ℝ) : Prop :=
  ∃ k : Fin 54, key = DiskCovering.N11.Lower.Residual.ResidualInput.residualTypes k ∧
    ∃ (θ : Angle) (z : ℕ → Point), Realization (actualCases k) θ z ρ

/-- The complete candidate has 51 rods; only the 45-rod core is required by
the compressed lower bound. Rotation and relabelling belong to this bridge. -/
def CandidateCoreBridgeGoal : Prop :=
  ∀ (θ : Angle) (z : ℕ → Point) (ρ : ℝ),
    Realization candidateCase θ z ρ →
    ∃ (θc : DiskCovering.N11.Lower.Candidate.Angle) (zc : DiskCovering.N11.Lower.Candidate.Node → Point),
      DiskCovering.N11.Lower.Candidate.OrderedDomain θc ∧ DiskCovering.N11.Lower.Candidate.AnchorAgreement zc θc ∧
        DiskCovering.N11.Lower.Candidate.CoreRods zc ρ


end
end DiskCovering.N11.Lower.Residual.ResidualGeometry
