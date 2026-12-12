module

public import DiskCovering.N18.Lower.Classification.ActualClassification
public import DiskCovering.N18.Lower.Classification.PhysicalCapFanRods
public import DiskCovering.N18.Lower.Classification.WindowRodPaths
public import DiskCovering.N18.Lower.Classification.ModelRealization
public import DiskCovering.N18.Lower.Classification.Prepared
public import DiskCovering.N18.Root.Definition
public import DiskCovering.Proof.RadialCaseCover

@[expose] public section

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Root (radius_nonneg)

open DiskCovering.N18.Lower.Classification.Census Census.PhysicalAngleBase

noncomputable section

variable {R : ℝ} {P : StrictInput R} {L : RawInnerLabeling P}

namespace RawCapFanLabeling

variable (A : RawCapFanLabeling P L)

/-- The complete short-window domain and every rod refer to the same
actual points constructed by the cap/fan labeling. -/
def modelRealization (hkernel : (⟨L.branch,L.core P⟩ : Kernel)∈kernels) :
    ModelRealization A.model P.rho where
  point := A.physicalPoint
  theta := A.anchorTheta
  anchors := A.physicalPoint_anchor
  rods := A.physicalPoint_rods
  radius_nonneg := P.rho_nonneg
  angles := angleRealizationOfPhysicalModel (A.model_admissible hkernel) A.boundary_pos
    P.rho_nonneg P.below_threshold.le A.physicalPoint A.anchorTheta
    A.physicalPoint_anchor A.physicalPoint_rods A.anchor_gaps
  angles_eq := fun _ => rfl

end RawCapFanLabeling

end
end DiskCovering.N18.Lower.Classification.ActualDisk

namespace DiskCovering.N18.Lower.Classification
open Root (radius radius_lt_U thresholdU_lt_half)
open DiskCovering.Proof (StrictCaseCover)

open DiskCovering.N18.Lower.Classification.Census

abbrev CapFanCover (ρ : ℝ) := Σ m : NormalForm, ModelRealization m ρ

/-- The selected normal form includes the actual kernel and fan words.
Its angles and positions are the realization passed to the original forest. -/
def CapFanRealization (ρ : ℝ) (m : NormalForm) (M : CapFanCover ρ) : Prop :=
  M.1 = m ∧ Admissible m

theorem classified_cap_fan_cover (P : StrictInput radius) (C : ActualClassification P) :
    ∃ m M, CapFanRealization P.rho m M :=
  ⟨C.annulus.model, ⟨C.annulus.model, C.annulus.modelRealization C.kernel_mem⟩,
    rfl, C.annulus.model_admissible C.kernel_mem⟩

theorem actual_case_cover : StrictCaseCover 18 radius CapFanRealization := by
  apply Proof.StrictCaseCover.of_prepared_radial (radius_lt_U.trans (by linarith [thresholdU_lt_half]))
  intro ρ cover below
  let P : StrictInput radius := ⟨ρ, cover, below, below.trans radius_lt_U⟩
  obtain ⟨C⟩ := actual_classification P
  exact classified_cap_fan_cover P C

end DiskCovering.N18.Lower.Classification
