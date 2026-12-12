module

public import DiskCovering.N14.Lower.Residual.UnitFanConsumer
public import DiskCovering.N14.Lower.Classification.ModelInput
meta import DiskCovering.N14.Lower.Residual.UnitFanConsumer
meta import DiskCovering.N14.Lower.Classification.ModelInput

@[expose] public section
namespace DiskCovering.N14.Lower.Residual.UnitFan.Model440746
open DiskCovering.N14.Lower.Classification Classification.ModelInput

-- Composed from the original semantic fan-to-model transport and the
-- original common 28-node interface. All 35 rods retain shared endpoints.
def binding : Binding where
  node := (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | 6 => 8 | 7 => 9 | 8 => 0 | 9 => 1 | 10 => 12 | 11 => 13 | 12 => 14 | 13 => 15 | 14 => 16 | 15 => 17 | 16 => 18 | 17 => 19 | 18 => 10 | 19 => 11 | 20 => 20 | 21 => 23 | 22 => 22 | 23 => 26 | 24 => 29 | 25 => 35 | 26 => 34 | _ => 37)
  shift := 2
  reversed := false

theorem binding_check : checkBinding model440746 binding=true := by native_decide

theorem impossible {rho : ℝ} {D : ActualBoundaryData rho}
    (R : FullModelRealization D model440746) (hrho : rho<radiusMajorant) : False :=
  excludes_model model440746 binding binding_check R hrho

end DiskCovering.N14.Lower.Residual.UnitFan.Model440746
