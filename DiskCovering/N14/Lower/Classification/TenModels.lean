module

public import DiskCovering.N14.Lower.Classification.ModelInput
public import DiskCovering.N14.Lower.Classification.ModelRealization
meta import DiskCovering.N14.Lower.Classification.ModelInput
meta import DiskCovering.N14.Lower.Classification.ModelRealization

@[expose] public section
/-! The ten outcomes retain one full physical realization of the original
prepared cover. Each realization carries all sites, all faces, one frame,
the complete closed angle domain and every original model rod. -/
namespace DiskCovering.N14.Lower.Classification
open DiskCovering.N14.Lower.Classification.ModelInput

def TenModels {ρ : ℝ} (D : ActualBoundaryData ρ) : Prop :=
  Nonempty (FullModelRealization D model440746) ∨
  Nonempty (FullModelRealization D model444052) ∨
  Nonempty (FullModelRealization D model555423) ∨
  Nonempty (FullModelRealization D model555433) ∨
  Nonempty (FullModelRealization D model555523) ∨
  Nonempty (FullModelRealization D model245787) ∨
  Nonempty (FullModelRealization D model189521) ∨
  Nonempty (FullModelRealization D model208689) ∨
  Nonempty (FullModelRealization D model222142) ∨
  Nonempty (FullModelRealization D model195838)

def isB10Model (M : ModelTransport.Model 10 16) : Prop :=
  M=model440746 ∨ M=model444052 ∨ M=model555423 ∨ M=model555433 ∨ M=model555523

def isB11Model (M : ModelTransport.Model 11 15) : Prop :=
  M=model245787 ∨ M=model189521 ∨ M=model208689 ∨ M=model222142 ∨ M=model195838

instance (M : ModelTransport.Model 10 16) : Decidable (isB10Model M) := by
  unfold isB10Model
  infer_instance

instance (M : ModelTransport.Model 11 15) : Decidable (isB11Model M) := by
  unfold isB11Model
  infer_instance

theorem fan_target_check : fanRows.all (fun r => decide (isB10Model r.target))=true := by
  native_decide

theorem ear_target_check : earRows.all (fun r => decide (isB11Model r.target))=true := by
  native_decide

theorem TenModels.of_B10 {ρ : ℝ} {D : ActualBoundaryData ρ}
    {M : ModelTransport.Model 10 16} (hM : isB10Model M)
    (R : FullModelRealization D M) : TenModels D := by
  rcases hM with h|h|h|h|h
  · exact Or.inl ⟨h ▸ R⟩
  · exact Or.inr (Or.inl ⟨h ▸ R⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h ▸ R⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h ▸ R⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h ▸ R⟩))))

theorem TenModels.of_B11 {ρ : ℝ} {D : ActualBoundaryData ρ}
    {M : ModelTransport.Model 11 15} (hM : isB11Model M)
    (R : FullModelRealization D M) : TenModels D := by
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  rcases hM with h|h|h|h|h
  · exact Or.inl ⟨h ▸ R⟩
  · exact Or.inr (Or.inl ⟨h ▸ R⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h ▸ R⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h ▸ R⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h ▸ R⟩)))

theorem TenModels.of_fan_row {ρ : ℝ} {D : ActualBoundaryData ρ}
    (row : FanRow) (hr : row∈fanRows) (R : FullModelRealization D row.target) :
    TenModels D :=
  TenModels.of_B10 (of_decide_eq_true (List.all_eq_true.mp fan_target_check row hr)) R

theorem TenModels.of_ear_row {ρ : ℝ} {D : ActualBoundaryData ρ}
    (row : EarRow) (hr : row∈earRows) (R : FullModelRealization D row.target) :
    TenModels D :=
  TenModels.of_B11 (of_decide_eq_true (List.all_eq_true.mp ear_target_check row hr)) R

end DiskCovering.N14.Lower.Classification
