module

public import DiskCovering.N14.Lower.Residual.UnitFanConsumer
public import DiskCovering.N14.Lower.Classification.ModelInput
meta import DiskCovering.N14.Lower.Residual.UnitFanConsumer
meta import DiskCovering.N14.Lower.Classification.ModelInput

@[expose] public section
namespace DiskCovering.N14.Lower.Residual.UnitFan.Model444052
open DiskCovering.N14.Lower.Classification Classification.ModelInput

-- Composed from the original semantic fan-to-model transport and the
-- original common 28-node interface. All 35 rods retain shared endpoints.
def binding : Binding where
  node := (fun i => match i.val with | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 8 | 4 => 9 | 5 => 0 | 6 => 1 | 7 => 2 | 8 => 3 | 9 => 4 | 10 => 15 | 11 => 16 | 12 => 17 | 13 => 18 | 14 => 19 | 15 => 10 | 16 => 11 | 17 => 12 | 18 => 13 | 19 => 14 | 20 => 21 | 21 => 20 | 22 => 23 | 23 => 30 | 24 => 33 | 25 => 24 | 26 => 37 | _ => 28)
  shift := 5
  reversed := false

theorem binding_check : checkBinding model444052 binding=true := by native_decide

theorem impossible {rho : ℝ} {D : ActualBoundaryData rho}
    (R : FullModelRealization D model444052) (hrho : rho<radiusMajorant) : False :=
  excludes_model model444052 binding binding_check R hrho

end DiskCovering.N14.Lower.Residual.UnitFan.Model444052
