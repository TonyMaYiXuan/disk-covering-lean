module

public import DiskCovering.N14.Lower.Classification.TenModels
public import DiskCovering.N14.Lower.Classification.B11GapBudgets
public import DiskCovering.N14.Lower.Residual.UnitFanModel440746
public import DiskCovering.N14.Lower.Residual.UnitFanModel444052
public import DiskCovering.N14.Lower.Residual.EnergyModel555423
public import DiskCovering.N14.Lower.Residual.EnergyModel555523
public import DiskCovering.N14.Lower.Candidate.Consumer
public import DiskCovering.N14.Root.Realization

@[expose] public section

/-! Every one of the ten genuine model outcomes contradicts a strict
competing radius. The candidate uses the original 44 rods and same root;
the other nine use their bound original proposal and complete real domains.
This file is the consumer. The geometric producer is a separate theorem. -/
namespace DiskCovering.N14.Lower.Classification

theorem ten_models_impossible {ρ : ℝ} {D : ActualBoundaryData ρ}
    (hρ : ρ<radius) (h : TenModels D) : False := by
  have hU : ρ<radiusMajorant := hρ.trans (radius_lt_majorant Root.rootGoal)
  unfold TenModels at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  all_goals obtain ⟨R⟩ := h
  · exact DiskCovering.N14.Lower.Residual.UnitFan.Model440746.impossible R hU
  · exact DiskCovering.N14.Lower.Residual.UnitFan.Model444052.impossible R hU
  · exact DiskCovering.N14.Lower.Residual.Model555423.impossible R hU
  · exact Candidate.Consumer.candidate_impossible R hρ
  · exact DiskCovering.N14.Lower.Residual.Model555523.impossible R hU
  · exact Residual.Model245787.impossible R hU
  · exact Residual.Model189521.impossible R hU
  · exact Residual.Model208689.impossible R hU
  · exact Residual.Model222142.impossible R hU
  · exact Residual.Model195838.impossible R hU

end DiskCovering.N14.Lower.Classification
