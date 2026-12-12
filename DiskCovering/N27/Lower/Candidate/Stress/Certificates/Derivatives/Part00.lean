module

public import DiskCovering.N27.Root.CircuitDerivatives.Part00
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v0 v1 v10 v133 v2 v3 v4)

theorem drv0_0 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v0 (Function.update z (0 : Fin 8) t)) (v10 z) (z 0) :=
  by simpa only [v0, v10, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_self z 0

theorem drv0_1 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v0 (Function.update z (1 : Fin 8) t)) (v133 z) (z 1) :=
  by simpa only [v0, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 1 0 (by decide)

theorem drv0_2 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v0 (Function.update z (2 : Fin 8) t)) (v133 z) (z 2) :=
  by simpa only [v0, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 2 0 (by decide)

theorem drv0_3 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v0 (Function.update z (3 : Fin 8) t)) (v133 z) (z 3) :=
  by simpa only [v0, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 3 0 (by decide)

theorem drv0_4 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v0 (Function.update z (4 : Fin 8) t)) (v133 z) (z 4) :=
  by simpa only [v0, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 4 0 (by decide)

theorem drv1_0 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v1 (Function.update z (0 : Fin 8) t)) (v133 z) (z 0) :=
  by simpa only [v1, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 0 1 (by decide)

theorem drv1_1 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v1 (Function.update z (1 : Fin 8) t)) (v10 z) (z 1) :=
  by simpa only [v1, v10, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_self z 1

theorem drv1_2 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v1 (Function.update z (2 : Fin 8) t)) (v133 z) (z 2) :=
  by simpa only [v1, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 2 1 (by decide)

theorem drv1_3 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v1 (Function.update z (3 : Fin 8) t)) (v133 z) (z 3) :=
  by simpa only [v1, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 3 1 (by decide)

theorem drv1_4 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v1 (Function.update z (4 : Fin 8) t)) (v133 z) (z 4) :=
  by simpa only [v1, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 4 1 (by decide)

theorem drv2_0 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v2 (Function.update z (0 : Fin 8) t)) (v133 z) (z 0) :=
  by simpa only [v2, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 0 2 (by decide)

theorem drv2_1 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v2 (Function.update z (1 : Fin 8) t)) (v133 z) (z 1) :=
  by simpa only [v2, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 1 2 (by decide)

theorem drv2_2 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v2 (Function.update z (2 : Fin 8) t)) (v10 z) (z 2) :=
  by simpa only [v2, v10, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_self z 2

theorem drv2_3 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v2 (Function.update z (3 : Fin 8) t)) (v133 z) (z 3) :=
  by simpa only [v2, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 3 2 (by decide)

theorem drv2_4 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v2 (Function.update z (4 : Fin 8) t)) (v133 z) (z 4) :=
  by simpa only [v2, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 4 2 (by decide)

theorem drv3_0 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v3 (Function.update z (0 : Fin 8) t)) (v133 z) (z 0) :=
  by simpa only [v3, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 0 3 (by decide)

theorem drv3_1 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v3 (Function.update z (1 : Fin 8) t)) (v133 z) (z 1) :=
  by simpa only [v3, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 1 3 (by decide)

theorem drv3_2 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v3 (Function.update z (2 : Fin 8) t)) (v133 z) (z 2) :=
  by simpa only [v3, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 2 3 (by decide)

theorem drv3_3 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v3 (Function.update z (3 : Fin 8) t)) (v10 z) (z 3) :=
  by simpa only [v3, v10, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_self z 3

theorem drv3_4 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v3 (Function.update z (4 : Fin 8) t)) (v133 z) (z 4) :=
  by simpa only [v3, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 4 3 (by decide)

theorem drv4_0 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v4 (Function.update z (0 : Fin 8) t)) (v133 z) (z 0) :=
  by simpa only [v4, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 0 4 (by decide)

theorem drv4_1 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v4 (Function.update z (1 : Fin 8) t)) (v133 z) (z 1) :=
  by simpa only [v4, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 1 4 (by decide)

theorem drv4_2 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v4 (Function.update z (2 : Fin 8) t)) (v133 z) (z 2) :=
  by simpa only [v4, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 2 4 (by decide)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v0 v10 v11 v12 v133 v222 v223 v224 v283 v284 v285 v4 v8 v9)

theorem drv4_3 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v4 (Function.update z (3 : Fin 8) t)) (v133 z) (z 3) :=
  by simpa only [v4, v133, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_other z 3 4 (by decide)

theorem drv4_4 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v4 (Function.update z (4 : Fin 8) t)) (v10 z) (z 4) :=
  by simpa only [v4, v10, Rat.cast_one, Rat.cast_zero] using Root.CircuitDerivatives.Circuit.update_input_self z 4

theorem drv8_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v8 (Function.update z (0 : Fin 8) t)) (v222 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v0 v0 (v10 z) (v10 z)
    (drv0_0 z hz) (drv0_0 z hz)

theorem drv8_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v8 (Function.update z (1 : Fin 8) t)) (v283 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v0 v0 (v133 z) (v133 z)
    (drv0_1 z hz) (drv0_1 z hz)

theorem drv8_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v8 (Function.update z (2 : Fin 8) t)) (v283 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v0 v0 (v133 z) (v133 z)
    (drv0_2 z hz) (drv0_2 z hz)

theorem drv8_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v8 (Function.update z (3 : Fin 8) t)) (v283 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v0 v0 (v133 z) (v133 z)
    (drv0_3 z hz) (drv0_3 z hz)

theorem drv8_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v8 (Function.update z (4 : Fin 8) t)) (v283 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v0 v0 (v133 z) (v133 z)
    (drv0_4 z hz) (drv0_4 z hz)

theorem drv9_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v9 (Function.update z (0 : Fin 8) t)) (v223 z) (z 0) :=
  (drv8_0 z hz).add (drv0_0 z hz)

theorem drv9_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v9 (Function.update z (1 : Fin 8) t)) (v284 z) (z 1) :=
  (drv8_1 z hz).add (drv0_1 z hz)

theorem drv9_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v9 (Function.update z (2 : Fin 8) t)) (v284 z) (z 2) :=
  (drv8_2 z hz).add (drv0_2 z hz)

theorem drv9_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v9 (Function.update z (3 : Fin 8) t)) (v284 z) (z 3) :=
  (drv8_3 z hz).add (drv0_3 z hz)

theorem drv9_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v9 (Function.update z (4 : Fin 8) t)) (v284 z) (z 4) :=
  (drv8_4 z hz).add (drv0_4 z hz)

theorem drv10_0 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v10 (Function.update z (0 : Fin 8) t)) (v133 z) (z 0) :=
  by simpa only [v10, v133, Rat.cast_zero] using hasDerivAt_const (z 0) ((1 : ℚ) : ℝ)

theorem drv10_1 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v10 (Function.update z (1 : Fin 8) t)) (v133 z) (z 1) :=
  by simpa only [v10, v133, Rat.cast_zero] using hasDerivAt_const (z 1) ((1 : ℚ) : ℝ)

theorem drv10_2 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v10 (Function.update z (2 : Fin 8) t)) (v133 z) (z 2) :=
  by simpa only [v10, v133, Rat.cast_zero] using hasDerivAt_const (z 2) ((1 : ℚ) : ℝ)

theorem drv10_3 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v10 (Function.update z (3 : Fin 8) t)) (v133 z) (z 3) :=
  by simpa only [v10, v133, Rat.cast_zero] using hasDerivAt_const (z 3) ((1 : ℚ) : ℝ)

theorem drv10_4 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v10 (Function.update z (4 : Fin 8) t)) (v133 z) (z 4) :=
  by simpa only [v10, v133, Rat.cast_zero] using hasDerivAt_const (z 4) ((1 : ℚ) : ℝ)

theorem drv11_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v11 (Function.update z (0 : Fin 8) t)) (v224 z) (z 0) :=
  (drv9_0 z hz).add (drv10_0 z hz)

theorem drv11_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v11 (Function.update z (1 : Fin 8) t)) (v285 z) (z 1) :=
  (drv9_1 z hz).add (drv10_1 z hz)

theorem drv11_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v11 (Function.update z (2 : Fin 8) t)) (v285 z) (z 2) :=
  (drv9_2 z hz).add (drv10_2 z hz)

theorem drv11_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v11 (Function.update z (3 : Fin 8) t)) (v285 z) (z 3) :=
  (drv9_3 z hz).add (drv10_3 z hz)

theorem drv11_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v11 (Function.update z (4 : Fin 8) t)) (v285 z) (z 4) :=
  (drv9_4 z hz).add (drv10_4 z hz)

theorem drv12_0 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v12 (Function.update z (0 : Fin 8) t)) (v133 z) (z 0) :=
  by simpa only [v12, v133, Rat.cast_zero] using hasDerivAt_const (z 0) ((3 : ℚ) : ℝ)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1 v10 v12 v13 v133 v14 v15 v16 v239 v242 v246 v295 v298 v302)

theorem drv12_1 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v12 (Function.update z (1 : Fin 8) t)) (v133 z) (z 1) :=
  by simpa only [v12, v133, Rat.cast_zero] using hasDerivAt_const (z 1) ((3 : ℚ) : ℝ)

theorem drv12_2 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v12 (Function.update z (2 : Fin 8) t)) (v133 z) (z 2) :=
  by simpa only [v12, v133, Rat.cast_zero] using hasDerivAt_const (z 2) ((3 : ℚ) : ℝ)

theorem drv12_3 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v12 (Function.update z (3 : Fin 8) t)) (v133 z) (z 3) :=
  by simpa only [v12, v133, Rat.cast_zero] using hasDerivAt_const (z 3) ((3 : ℚ) : ℝ)

theorem drv12_4 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v12 (Function.update z (4 : Fin 8) t)) (v133 z) (z 4) :=
  by simpa only [v12, v133, Rat.cast_zero] using hasDerivAt_const (z 4) ((3 : ℚ) : ℝ)

theorem drv13_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v13 (Function.update z (0 : Fin 8) t)) (v239 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v12 v1 (v133 z) (v133 z)
    (drv12_0 z hz) (drv1_0 z hz)

theorem drv13_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v13 (Function.update z (1 : Fin 8) t)) (v295 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v12 v1 (v133 z) (v10 z)
    (drv12_1 z hz) (drv1_1 z hz)

theorem drv13_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v13 (Function.update z (2 : Fin 8) t)) (v239 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v12 v1 (v133 z) (v133 z)
    (drv12_2 z hz) (drv1_2 z hz)

theorem drv13_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v13 (Function.update z (3 : Fin 8) t)) (v239 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v12 v1 (v133 z) (v133 z)
    (drv12_3 z hz) (drv1_3 z hz)

theorem drv13_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v13 (Function.update z (4 : Fin 8) t)) (v239 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v12 v1 (v133 z) (v133 z)
    (drv12_4 z hz) (drv1_4 z hz)

theorem drv14_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v14 (Function.update z (0 : Fin 8) t)) (v242 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v13 v1 (v239 z) (v133 z)
    (drv13_0 z hz) (drv1_0 z hz)

theorem drv14_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v14 (Function.update z (1 : Fin 8) t)) (v298 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v13 v1 (v295 z) (v10 z)
    (drv13_1 z hz) (drv1_1 z hz)

theorem drv14_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v14 (Function.update z (2 : Fin 8) t)) (v242 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v13 v1 (v239 z) (v133 z)
    (drv13_2 z hz) (drv1_2 z hz)

theorem drv14_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v14 (Function.update z (3 : Fin 8) t)) (v242 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v13 v1 (v239 z) (v133 z)
    (drv13_3 z hz) (drv1_3 z hz)

theorem drv14_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v14 (Function.update z (4 : Fin 8) t)) (v242 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v13 v1 (v239 z) (v133 z)
    (drv13_4 z hz) (drv1_4 z hz)

theorem drv15_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v15 (Function.update z (0 : Fin 8) t)) (v246 z) (z 0) :=
  (drv10_0 z hz).add (drv14_0 z hz)

theorem drv15_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v15 (Function.update z (1 : Fin 8) t)) (v302 z) (z 1) :=
  (drv10_1 z hz).add (drv14_1 z hz)

theorem drv15_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v15 (Function.update z (2 : Fin 8) t)) (v246 z) (z 2) :=
  (drv10_2 z hz).add (drv14_2 z hz)

theorem drv15_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v15 (Function.update z (3 : Fin 8) t)) (v246 z) (z 3) :=
  (drv10_3 z hz).add (drv14_3 z hz)

theorem drv15_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v15 (Function.update z (4 : Fin 8) t)) (v246 z) (z 4) :=
  (drv10_4 z hz).add (drv14_4 z hz)

theorem drv16_0 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v16 (Function.update z (0 : Fin 8) t)) (v133 z) (z 0) :=
  by simpa only [v16, v133, Rat.cast_zero] using hasDerivAt_const (z 0) ((2 : ℚ) : ℝ)

theorem drv16_1 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v16 (Function.update z (1 : Fin 8) t)) (v133 z) (z 1) :=
  by simpa only [v16, v133, Rat.cast_zero] using hasDerivAt_const (z 1) ((2 : ℚ) : ℝ)

theorem drv16_2 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v16 (Function.update z (2 : Fin 8) t)) (v133 z) (z 2) :=
  by simpa only [v16, v133, Rat.cast_zero] using hasDerivAt_const (z 2) ((2 : ℚ) : ℝ)

theorem drv16_3 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v16 (Function.update z (3 : Fin 8) t)) (v133 z) (z 3) :=
  by simpa only [v16, v133, Rat.cast_zero] using hasDerivAt_const (z 3) ((2 : ℚ) : ℝ)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open Links.Upper.StressChart.Circuit (b11 range11)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v0 v10 v11 v133 v16 v17 v18 v19 v20 v21 v216 v218 v227 v229 v255 v277 v279 v288 v290 v311)
open Exact.Interval (deriv_inv_form)

theorem drv16_4 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v16 (Function.update z (4 : Fin 8) t)) (v133 z) (z 4) :=
  by simpa only [v16, v133, Rat.cast_zero] using hasDerivAt_const (z 4) ((2 : ℚ) : ℝ)

theorem drv17_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v17 (Function.update z (0 : Fin 8) t)) (v216 z) (z 0) :=
  (drv0_0 z hz).add (drv16_0 z hz)

theorem drv17_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v17 (Function.update z (1 : Fin 8) t)) (v277 z) (z 1) :=
  (drv0_1 z hz).add (drv16_1 z hz)

theorem drv17_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v17 (Function.update z (2 : Fin 8) t)) (v277 z) (z 2) :=
  (drv0_2 z hz).add (drv16_2 z hz)

theorem drv17_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v17 (Function.update z (3 : Fin 8) t)) (v277 z) (z 3) :=
  (drv0_3 z hz).add (drv16_3 z hz)

theorem drv17_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v17 (Function.update z (4 : Fin 8) t)) (v277 z) (z 4) :=
  (drv0_4 z hz).add (drv16_4 z hz)

theorem drv18_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v18 (Function.update z (0 : Fin 8) t)) (v218 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v0 v17 (v10 z) (v216 z)
    (drv0_0 z hz) (drv17_0 z hz)

theorem drv18_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v18 (Function.update z (1 : Fin 8) t)) (v279 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v0 v17 (v133 z) (v277 z)
    (drv0_1 z hz) (drv17_1 z hz)

theorem drv18_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v18 (Function.update z (2 : Fin 8) t)) (v279 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v0 v17 (v133 z) (v277 z)
    (drv0_2 z hz) (drv17_2 z hz)

theorem drv18_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v18 (Function.update z (3 : Fin 8) t)) (v279 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v0 v17 (v133 z) (v277 z)
    (drv0_3 z hz) (drv17_3 z hz)

theorem drv18_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v18 (Function.update z (4 : Fin 8) t)) (v279 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v0 v17 (v133 z) (v277 z)
    (drv0_4 z hz) (drv17_4 z hz)

theorem drv19_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v19 (Function.update z (0 : Fin 8) t)) (v227 z) (z 0) :=
  by
    have hn : v11 (Function.update z (0 : Fin 8) (z 0)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b11).lo ∨ (b11).hi < 0) (range11 z hz)
    have h := deriv_inv_form (drv11_0 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv19_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v19 (Function.update z (1 : Fin 8) t)) (v288 z) (z 1) :=
  by
    have hn : v11 (Function.update z (1 : Fin 8) (z 1)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b11).lo ∨ (b11).hi < 0) (range11 z hz)
    have h := deriv_inv_form (drv11_1 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv19_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v19 (Function.update z (2 : Fin 8) t)) (v288 z) (z 2) :=
  by
    have hn : v11 (Function.update z (2 : Fin 8) (z 2)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b11).lo ∨ (b11).hi < 0) (range11 z hz)
    have h := deriv_inv_form (drv11_2 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv19_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v19 (Function.update z (3 : Fin 8) t)) (v288 z) (z 3) :=
  by
    have hn : v11 (Function.update z (3 : Fin 8) (z 3)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b11).lo ∨ (b11).hi < 0) (range11 z hz)
    have h := deriv_inv_form (drv11_3 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv19_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v19 (Function.update z (4 : Fin 8) t)) (v288 z) (z 4) :=
  by
    have hn : v11 (Function.update z (4 : Fin 8) (z 4)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b11).lo ∨ (b11).hi < 0) (range11 z hz)
    have h := deriv_inv_form (drv11_4 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv20_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v20 (Function.update z (0 : Fin 8) t)) (v229 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v18 v19 (v218 z) (v227 z)
    (drv18_0 z hz) (drv19_0 z hz)

theorem drv20_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v20 (Function.update z (1 : Fin 8) t)) (v290 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v18 v19 (v279 z) (v288 z)
    (drv18_1 z hz) (drv19_1 z hz)

theorem drv20_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v20 (Function.update z (2 : Fin 8) t)) (v290 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v18 v19 (v279 z) (v288 z)
    (drv18_2 z hz) (drv19_2 z hz)

theorem drv20_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v20 (Function.update z (3 : Fin 8) t)) (v290 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v18 v19 (v279 z) (v288 z)
    (drv18_3 z hz) (drv19_3 z hz)

theorem drv20_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v20 (Function.update z (4 : Fin 8) t)) (v290 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v18 v19 (v279 z) (v288 z)
    (drv18_4 z hz) (drv19_4 z hz)

theorem drv21_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v21 (Function.update z (0 : Fin 8) t)) (v255 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v17 v19 (v216 z) (v227 z)
    (drv17_0 z hz) (drv19_0 z hz)

theorem drv21_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v21 (Function.update z (1 : Fin 8) t)) (v311 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v17 v19 (v277 z) (v288 z)
    (drv17_1 z hz) (drv19_1 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open Links.Upper.StressChart.Circuit (b16 range16)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v16 v17 v19 v21 v22 v23 v230 v231 v235 v237 v24 v243 v25 v26 v277 v288 v291 v292 v294 v311)
open Exact.Interval (deriv_inv_form)

theorem drv21_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v21 (Function.update z (2 : Fin 8) t)) (v311 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v17 v19 (v277 z) (v288 z)
    (drv17_2 z hz) (drv19_2 z hz)

theorem drv21_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v21 (Function.update z (3 : Fin 8) t)) (v311 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v17 v19 (v277 z) (v288 z)
    (drv17_3 z hz) (drv19_3 z hz)

theorem drv21_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v21 (Function.update z (4 : Fin 8) t)) (v311 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v17 v19 (v277 z) (v288 z)
    (drv17_4 z hz) (drv19_4 z hz)

theorem drv22_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v22 (Function.update z (0 : Fin 8) t)) (v230 z) (z 0) :=
  (drv20_0 z hz).neg

theorem drv22_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v22 (Function.update z (1 : Fin 8) t)) (v291 z) (z 1) :=
  (drv20_1 z hz).neg

theorem drv22_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v22 (Function.update z (2 : Fin 8) t)) (v291 z) (z 2) :=
  (drv20_2 z hz).neg

theorem drv22_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v22 (Function.update z (3 : Fin 8) t)) (v291 z) (z 3) :=
  (drv20_3 z hz).neg

theorem drv22_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v22 (Function.update z (4 : Fin 8) t)) (v291 z) (z 4) :=
  (drv20_4 z hz).neg

theorem drv23_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v23 (Function.update z (0 : Fin 8) t)) (v231 z) (z 0) :=
  (drv10_0 z hz).add (drv22_0 z hz)

theorem drv23_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v23 (Function.update z (1 : Fin 8) t)) (v292 z) (z 1) :=
  (drv10_1 z hz).add (drv22_1 z hz)

theorem drv23_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v23 (Function.update z (2 : Fin 8) t)) (v292 z) (z 2) :=
  (drv10_2 z hz).add (drv22_2 z hz)

theorem drv23_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v23 (Function.update z (3 : Fin 8) t)) (v292 z) (z 3) :=
  (drv10_3 z hz).add (drv22_3 z hz)

theorem drv23_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v23 (Function.update z (4 : Fin 8) t)) (v292 z) (z 4) :=
  (drv10_4 z hz).add (drv22_4 z hz)

theorem drv24_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v24 (Function.update z (0 : Fin 8) t)) (v235 z) (z 0) :=
  by
    have hn : v16 (Function.update z (0 : Fin 8) (z 0)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b16).lo ∨ (b16).hi < 0) (range16 z hz)
    have h := deriv_inv_form (drv16_0 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv24_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v24 (Function.update z (1 : Fin 8) t)) (v235 z) (z 1) :=
  by
    have hn : v16 (Function.update z (1 : Fin 8) (z 1)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b16).lo ∨ (b16).hi < 0) (range16 z hz)
    have h := deriv_inv_form (drv16_1 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv24_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v24 (Function.update z (2 : Fin 8) t)) (v235 z) (z 2) :=
  by
    have hn : v16 (Function.update z (2 : Fin 8) (z 2)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b16).lo ∨ (b16).hi < 0) (range16 z hz)
    have h := deriv_inv_form (drv16_2 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv24_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v24 (Function.update z (3 : Fin 8) t)) (v235 z) (z 3) :=
  by
    have hn : v16 (Function.update z (3 : Fin 8) (z 3)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b16).lo ∨ (b16).hi < 0) (range16 z hz)
    have h := deriv_inv_form (drv16_3 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv24_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v24 (Function.update z (4 : Fin 8) t)) (v235 z) (z 4) :=
  by
    have hn : v16 (Function.update z (4 : Fin 8) (z 4)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b16).lo ∨ (b16).hi < 0) (range16 z hz)
    have h := deriv_inv_form (drv16_4 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv25_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v25 (Function.update z (0 : Fin 8) t)) (v237 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v23 v24 (v231 z) (v235 z)
    (drv23_0 z hz) (drv24_0 z hz)

theorem drv25_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v25 (Function.update z (1 : Fin 8) t)) (v294 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v23 v24 (v292 z) (v235 z)
    (drv23_1 z hz) (drv24_1 z hz)

theorem drv25_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v25 (Function.update z (2 : Fin 8) t)) (v294 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v23 v24 (v292 z) (v235 z)
    (drv23_2 z hz) (drv24_2 z hz)

theorem drv25_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v25 (Function.update z (3 : Fin 8) t)) (v294 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v23 v24 (v292 z) (v235 z)
    (drv23_3 z hz) (drv24_3 z hz)

theorem drv25_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v25 (Function.update z (4 : Fin 8) t)) (v294 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v23 v24 (v292 z) (v235 z)
    (drv23_4 z hz) (drv24_4 z hz)

theorem drv26_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v26 (Function.update z (0 : Fin 8) t)) (v243 z) (z 0) :=
  (drv14_0 z hz).neg

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open Links.Upper.StressChart.Circuit (b15 range15)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v15 v243 v244 v249 v251 v252 v26 v27 v28 v29 v299 v30 v300 v305 v307 v308 v318)
open Exact.Interval (deriv_inv_form)

theorem drv26_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v26 (Function.update z (1 : Fin 8) t)) (v299 z) (z 1) :=
  (drv14_1 z hz).neg

theorem drv26_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v26 (Function.update z (2 : Fin 8) t)) (v243 z) (z 2) :=
  (drv14_2 z hz).neg

theorem drv26_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v26 (Function.update z (3 : Fin 8) t)) (v243 z) (z 3) :=
  (drv14_3 z hz).neg

theorem drv26_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v26 (Function.update z (4 : Fin 8) t)) (v243 z) (z 4) :=
  (drv14_4 z hz).neg

theorem drv27_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v27 (Function.update z (0 : Fin 8) t)) (v244 z) (z 0) :=
  (drv10_0 z hz).add (drv26_0 z hz)

theorem drv27_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v27 (Function.update z (1 : Fin 8) t)) (v300 z) (z 1) :=
  (drv10_1 z hz).add (drv26_1 z hz)

theorem drv27_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v27 (Function.update z (2 : Fin 8) t)) (v244 z) (z 2) :=
  (drv10_2 z hz).add (drv26_2 z hz)

theorem drv27_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v27 (Function.update z (3 : Fin 8) t)) (v244 z) (z 3) :=
  (drv10_3 z hz).add (drv26_3 z hz)

theorem drv27_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v27 (Function.update z (4 : Fin 8) t)) (v244 z) (z 4) :=
  (drv10_4 z hz).add (drv26_4 z hz)

theorem drv28_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v28 (Function.update z (0 : Fin 8) t)) (v249 z) (z 0) :=
  by
    have hn : v15 (Function.update z (0 : Fin 8) (z 0)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b15).lo ∨ (b15).hi < 0) (range15 z hz)
    have h := deriv_inv_form (drv15_0 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv28_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v28 (Function.update z (1 : Fin 8) t)) (v305 z) (z 1) :=
  by
    have hn : v15 (Function.update z (1 : Fin 8) (z 1)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b15).lo ∨ (b15).hi < 0) (range15 z hz)
    have h := deriv_inv_form (drv15_1 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv28_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v28 (Function.update z (2 : Fin 8) t)) (v249 z) (z 2) :=
  by
    have hn : v15 (Function.update z (2 : Fin 8) (z 2)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b15).lo ∨ (b15).hi < 0) (range15 z hz)
    have h := deriv_inv_form (drv15_2 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv28_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v28 (Function.update z (3 : Fin 8) t)) (v249 z) (z 3) :=
  by
    have hn : v15 (Function.update z (3 : Fin 8) (z 3)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b15).lo ∨ (b15).hi < 0) (range15 z hz)
    have h := deriv_inv_form (drv15_3 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv28_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v28 (Function.update z (4 : Fin 8) t)) (v249 z) (z 4) :=
  by
    have hn : v15 (Function.update z (4 : Fin 8) (z 4)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b15).lo ∨ (b15).hi < 0) (range15 z hz)
    have h := deriv_inv_form (drv15_4 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv29_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v29 (Function.update z (0 : Fin 8) t)) (v251 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v27 v28 (v244 z) (v249 z)
    (drv27_0 z hz) (drv28_0 z hz)

theorem drv29_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v29 (Function.update z (1 : Fin 8) t)) (v307 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v27 v28 (v300 z) (v305 z)
    (drv27_1 z hz) (drv28_1 z hz)

theorem drv29_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v29 (Function.update z (2 : Fin 8) t)) (v251 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v27 v28 (v244 z) (v249 z)
    (drv27_2 z hz) (drv28_2 z hz)

theorem drv29_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v29 (Function.update z (3 : Fin 8) t)) (v251 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v27 v28 (v244 z) (v249 z)
    (drv27_3 z hz) (drv28_3 z hz)

theorem drv29_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v29 (Function.update z (4 : Fin 8) t)) (v251 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v27 v28 (v244 z) (v249 z)
    (drv27_4 z hz) (drv28_4 z hz)

theorem drv30_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v30 (Function.update z (0 : Fin 8) t)) (v252 z) (z 0) :=
  (drv25_0 z hz).add (drv29_0 z hz)

theorem drv30_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v30 (Function.update z (1 : Fin 8) t)) (v308 z) (z 1) :=
  (drv25_1 z hz).add (drv29_1 z hz)

theorem drv30_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v30 (Function.update z (2 : Fin 8) t)) (v318 z) (z 2) :=
  (drv25_2 z hz).add (drv29_2 z hz)

theorem drv30_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v30 (Function.update z (3 : Fin 8) t)) (v318 z) (z 3) :=
  (drv25_3 z hz).add (drv29_3 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1 v10 v133 v16 v212 v235 v24 v249 v28 v30 v305 v31 v318 v32 v33 v34 v35 v399 v402 v403 v406 v413 v415 v416 v419)

theorem drv30_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v30 (Function.update z (4 : Fin 8) t)) (v318 z) (z 4) :=
  (drv25_4 z hz).add (drv29_4 z hz)

theorem drv31_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v31 (Function.update z (0 : Fin 8) t)) (v212 z) (z 0) :=
  (drv10_0 z hz).neg

theorem drv31_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v31 (Function.update z (1 : Fin 8) t)) (v212 z) (z 1) :=
  (drv10_1 z hz).neg

theorem drv31_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v31 (Function.update z (2 : Fin 8) t)) (v212 z) (z 2) :=
  (drv10_2 z hz).neg

theorem drv31_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v31 (Function.update z (3 : Fin 8) t)) (v212 z) (z 3) :=
  (drv10_3 z hz).neg

theorem drv31_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v31 (Function.update z (4 : Fin 8) t)) (v212 z) (z 4) :=
  (drv10_4 z hz).neg

theorem drv32_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v32 (Function.update z (0 : Fin 8) t)) (v399 z) (z 0) :=
  (drv20_0 z hz).add (drv31_0 z hz)

theorem drv32_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v32 (Function.update z (1 : Fin 8) t)) (v413 z) (z 1) :=
  (drv20_1 z hz).add (drv31_1 z hz)

theorem drv32_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v32 (Function.update z (2 : Fin 8) t)) (v413 z) (z 2) :=
  (drv20_2 z hz).add (drv31_2 z hz)

theorem drv32_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v32 (Function.update z (3 : Fin 8) t)) (v413 z) (z 3) :=
  (drv20_3 z hz).add (drv31_3 z hz)

theorem drv32_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v32 (Function.update z (4 : Fin 8) t)) (v413 z) (z 4) :=
  (drv20_4 z hz).add (drv31_4 z hz)

theorem drv33_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v33 (Function.update z (0 : Fin 8) t)) (v402 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v32 v24 (v399 z) (v235 z)
    (drv32_0 z hz) (drv24_0 z hz)

theorem drv33_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v33 (Function.update z (1 : Fin 8) t)) (v415 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v32 v24 (v413 z) (v235 z)
    (drv32_1 z hz) (drv24_1 z hz)

theorem drv33_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v33 (Function.update z (2 : Fin 8) t)) (v415 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v32 v24 (v413 z) (v235 z)
    (drv32_2 z hz) (drv24_2 z hz)

theorem drv33_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v33 (Function.update z (3 : Fin 8) t)) (v415 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v32 v24 (v413 z) (v235 z)
    (drv32_3 z hz) (drv24_3 z hz)

theorem drv33_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v33 (Function.update z (4 : Fin 8) t)) (v415 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v32 v24 (v413 z) (v235 z)
    (drv32_4 z hz) (drv24_4 z hz)

theorem drv34_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v34 (Function.update z (0 : Fin 8) t)) (v403 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v16 v1 (v133 z) (v133 z)
    (drv16_0 z hz) (drv1_0 z hz)

theorem drv34_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v34 (Function.update z (1 : Fin 8) t)) (v416 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v16 v1 (v133 z) (v10 z)
    (drv16_1 z hz) (drv1_1 z hz)

theorem drv34_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v34 (Function.update z (2 : Fin 8) t)) (v403 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v16 v1 (v133 z) (v133 z)
    (drv16_2 z hz) (drv1_2 z hz)

theorem drv34_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v34 (Function.update z (3 : Fin 8) t)) (v403 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v16 v1 (v133 z) (v133 z)
    (drv16_3 z hz) (drv1_3 z hz)

theorem drv34_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v34 (Function.update z (4 : Fin 8) t)) (v403 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v16 v1 (v133 z) (v133 z)
    (drv16_4 z hz) (drv1_4 z hz)

theorem drv35_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v35 (Function.update z (0 : Fin 8) t)) (v406 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v34 v28 (v403 z) (v249 z)
    (drv34_0 z hz) (drv28_0 z hz)

theorem drv35_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v35 (Function.update z (1 : Fin 8) t)) (v419 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v34 v28 (v416 z) (v305 z)
    (drv34_1 z hz) (drv28_1 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v12 v133 v249 v28 v34 v35 v36 v37 v38 v39 v403 v406 v407 v420 v430 v458 v459 v462 v466 v467 v469 v473 v474 v476)

theorem drv35_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v35 (Function.update z (2 : Fin 8) t)) (v406 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v34 v28 (v403 z) (v249 z)
    (drv34_2 z hz) (drv28_2 z hz)

theorem drv35_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v35 (Function.update z (3 : Fin 8) t)) (v406 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v34 v28 (v403 z) (v249 z)
    (drv34_3 z hz) (drv28_3 z hz)

theorem drv35_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v35 (Function.update z (4 : Fin 8) t)) (v406 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v34 v28 (v403 z) (v249 z)
    (drv34_4 z hz) (drv28_4 z hz)

theorem drv36_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v36 (Function.update z (0 : Fin 8) t)) (v407 z) (z 0) :=
  (drv33_0 z hz).add (drv35_0 z hz)

theorem drv36_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v36 (Function.update z (1 : Fin 8) t)) (v420 z) (z 1) :=
  (drv33_1 z hz).add (drv35_1 z hz)

theorem drv36_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v36 (Function.update z (2 : Fin 8) t)) (v430 z) (z 2) :=
  (drv33_2 z hz).add (drv35_2 z hz)

theorem drv36_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v36 (Function.update z (3 : Fin 8) t)) (v430 z) (z 3) :=
  (drv33_3 z hz).add (drv35_3 z hz)

theorem drv36_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v36 (Function.update z (4 : Fin 8) t)) (v430 z) (z 4) :=
  (drv33_4 z hz).add (drv35_4 z hz)

theorem drv37_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v37 (Function.update z (0 : Fin 8) t)) (v458 z) (z 0) :=
  (drv30_0 z hz).neg

theorem drv37_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v37 (Function.update z (1 : Fin 8) t)) (v466 z) (z 1) :=
  (drv30_1 z hz).neg

theorem drv37_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v37 (Function.update z (2 : Fin 8) t)) (v473 z) (z 2) :=
  (drv30_2 z hz).neg

theorem drv37_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v37 (Function.update z (3 : Fin 8) t)) (v473 z) (z 3) :=
  (drv30_3 z hz).neg

theorem drv37_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v37 (Function.update z (4 : Fin 8) t)) (v473 z) (z 4) :=
  (drv30_4 z hz).neg

theorem drv38_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v38 (Function.update z (0 : Fin 8) t)) (v459 z) (z 0) :=
  (drv22_0 z hz).add (drv37_0 z hz)

theorem drv38_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v38 (Function.update z (1 : Fin 8) t)) (v467 z) (z 1) :=
  (drv22_1 z hz).add (drv37_1 z hz)

theorem drv38_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v38 (Function.update z (2 : Fin 8) t)) (v474 z) (z 2) :=
  (drv22_2 z hz).add (drv37_2 z hz)

theorem drv38_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v38 (Function.update z (3 : Fin 8) t)) (v474 z) (z 3) :=
  (drv22_3 z hz).add (drv37_3 z hz)

theorem drv38_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v38 (Function.update z (4 : Fin 8) t)) (v474 z) (z 4) :=
  (drv22_4 z hz).add (drv37_4 z hz)

theorem drv39_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v39 (Function.update z (0 : Fin 8) t)) (v462 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v12 v36 (v133 z) (v407 z)
    (drv12_0 z hz) (drv36_0 z hz)

theorem drv39_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v39 (Function.update z (1 : Fin 8) t)) (v469 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v12 v36 (v133 z) (v420 z)
    (drv12_1 z hz) (drv36_1 z hz)

theorem drv39_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v39 (Function.update z (2 : Fin 8) t)) (v476 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v12 v36 (v133 z) (v430 z)
    (drv12_2 z hz) (drv36_2 z hz)

theorem drv39_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v39 (Function.update z (3 : Fin 8) t)) (v476 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v12 v36 (v133 z) (v430 z)
    (drv12_3 z hz) (drv36_3 z hz)

theorem drv39_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v39 (Function.update z (4 : Fin 8) t)) (v476 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v12 v36 (v133 z) (v430 z)
    (drv12_4 z hz) (drv36_4 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v10 v12 v133 v137 v140 v141 v142 v154 v157 v158 v3 v40 v41 v42 v43 v44 v463 v470 v477)

theorem drv40_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v40 (Function.update z (0 : Fin 8) t)) (v463 z) (z 0) :=
  (drv38_0 z hz).add (drv39_0 z hz)

theorem drv40_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v40 (Function.update z (1 : Fin 8) t)) (v470 z) (z 1) :=
  (drv38_1 z hz).add (drv39_1 z hz)

theorem drv40_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v40 (Function.update z (2 : Fin 8) t)) (v477 z) (z 2) :=
  (drv38_2 z hz).add (drv39_2 z hz)

theorem drv40_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v40 (Function.update z (3 : Fin 8) t)) (v477 z) (z 3) :=
  (drv38_3 z hz).add (drv39_3 z hz)

theorem drv40_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v40 (Function.update z (4 : Fin 8) t)) (v477 z) (z 4) :=
  (drv38_4 z hz).add (drv39_4 z hz)

theorem drv41_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v41 (Function.update z (0 : Fin 8) t)) (v137 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v12 v3 (v133 z) (v133 z)
    (drv12_0 z hz) (drv3_0 z hz)

theorem drv41_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v41 (Function.update z (1 : Fin 8) t)) (v137 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v12 v3 (v133 z) (v133 z)
    (drv12_1 z hz) (drv3_1 z hz)

theorem drv41_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v41 (Function.update z (2 : Fin 8) t)) (v137 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v12 v3 (v133 z) (v133 z)
    (drv12_2 z hz) (drv3_2 z hz)

theorem drv41_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v41 (Function.update z (3 : Fin 8) t)) (v154 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v12 v3 (v133 z) (v10 z)
    (drv12_3 z hz) (drv3_3 z hz)

theorem drv41_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v41 (Function.update z (4 : Fin 8) t)) (v137 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v12 v3 (v133 z) (v133 z)
    (drv12_4 z hz) (drv3_4 z hz)

theorem drv42_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v42 (Function.update z (0 : Fin 8) t)) (v140 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v41 v3 (v137 z) (v133 z)
    (drv41_0 z hz) (drv3_0 z hz)

theorem drv42_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v42 (Function.update z (1 : Fin 8) t)) (v140 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v41 v3 (v137 z) (v133 z)
    (drv41_1 z hz) (drv3_1 z hz)

theorem drv42_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v42 (Function.update z (2 : Fin 8) t)) (v140 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v41 v3 (v137 z) (v133 z)
    (drv41_2 z hz) (drv3_2 z hz)

theorem drv42_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v42 (Function.update z (3 : Fin 8) t)) (v157 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v41 v3 (v154 z) (v10 z)
    (drv41_3 z hz) (drv3_3 z hz)

theorem drv42_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v42 (Function.update z (4 : Fin 8) t)) (v140 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v41 v3 (v137 z) (v133 z)
    (drv41_4 z hz) (drv3_4 z hz)

theorem drv43_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v43 (Function.update z (0 : Fin 8) t)) (v141 z) (z 0) :=
  (drv42_0 z hz).neg

theorem drv43_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v43 (Function.update z (1 : Fin 8) t)) (v141 z) (z 1) :=
  (drv42_1 z hz).neg

theorem drv43_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v43 (Function.update z (2 : Fin 8) t)) (v141 z) (z 2) :=
  (drv42_2 z hz).neg

theorem drv43_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v43 (Function.update z (3 : Fin 8) t)) (v158 z) (z 3) :=
  (drv42_3 z hz).neg

theorem drv43_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v43 (Function.update z (4 : Fin 8) t)) (v141 z) (z 4) :=
  (drv42_4 z hz).neg

theorem drv44_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v44 (Function.update z (0 : Fin 8) t)) (v142 z) (z 0) :=
  (drv10_0 z hz).add (drv43_0 z hz)

theorem drv44_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v44 (Function.update z (1 : Fin 8) t)) (v142 z) (z 1) :=
  (drv10_1 z hz).add (drv43_1 z hz)

theorem drv44_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v44 (Function.update z (2 : Fin 8) t)) (v142 z) (z 2) :=
  (drv10_2 z hz).add (drv43_2 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open Links.Upper.StressChart.Circuit (b45 range45)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v10 v133 v142 v144 v147 v149 v159 v16 v161 v164 v166 v175 v178 v182 v3 v44 v45 v46 v47 v48 v49)
open Exact.Interval (deriv_inv_form)

theorem drv44_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v44 (Function.update z (3 : Fin 8) t)) (v159 z) (z 3) :=
  (drv10_3 z hz).add (drv43_3 z hz)

theorem drv44_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v44 (Function.update z (4 : Fin 8) t)) (v142 z) (z 4) :=
  (drv10_4 z hz).add (drv43_4 z hz)

theorem drv45_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v45 (Function.update z (0 : Fin 8) t)) (v144 z) (z 0) :=
  (drv10_0 z hz).add (drv42_0 z hz)

theorem drv45_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v45 (Function.update z (1 : Fin 8) t)) (v144 z) (z 1) :=
  (drv10_1 z hz).add (drv42_1 z hz)

theorem drv45_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v45 (Function.update z (2 : Fin 8) t)) (v144 z) (z 2) :=
  (drv10_2 z hz).add (drv42_2 z hz)

theorem drv45_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v45 (Function.update z (3 : Fin 8) t)) (v161 z) (z 3) :=
  (drv10_3 z hz).add (drv42_3 z hz)

theorem drv45_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v45 (Function.update z (4 : Fin 8) t)) (v144 z) (z 4) :=
  (drv10_4 z hz).add (drv42_4 z hz)

theorem drv46_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v46 (Function.update z (0 : Fin 8) t)) (v147 z) (z 0) :=
  by
    have hn : v45 (Function.update z (0 : Fin 8) (z 0)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b45).lo ∨ (b45).hi < 0) (range45 z hz)
    have h := deriv_inv_form (drv45_0 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv46_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v46 (Function.update z (1 : Fin 8) t)) (v147 z) (z 1) :=
  by
    have hn : v45 (Function.update z (1 : Fin 8) (z 1)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b45).lo ∨ (b45).hi < 0) (range45 z hz)
    have h := deriv_inv_form (drv45_1 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv46_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v46 (Function.update z (2 : Fin 8) t)) (v147 z) (z 2) :=
  by
    have hn : v45 (Function.update z (2 : Fin 8) (z 2)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b45).lo ∨ (b45).hi < 0) (range45 z hz)
    have h := deriv_inv_form (drv45_2 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv46_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v46 (Function.update z (3 : Fin 8) t)) (v164 z) (z 3) :=
  by
    have hn : v45 (Function.update z (3 : Fin 8) (z 3)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b45).lo ∨ (b45).hi < 0) (range45 z hz)
    have h := deriv_inv_form (drv45_3 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv46_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v46 (Function.update z (4 : Fin 8) t)) (v147 z) (z 4) :=
  by
    have hn : v45 (Function.update z (4 : Fin 8) (z 4)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b45).lo ∨ (b45).hi < 0) (range45 z hz)
    have h := deriv_inv_form (drv45_4 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv47_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v47 (Function.update z (0 : Fin 8) t)) (v149 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v44 v46 (v142 z) (v147 z)
    (drv44_0 z hz) (drv46_0 z hz)

theorem drv47_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v47 (Function.update z (1 : Fin 8) t)) (v149 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v44 v46 (v142 z) (v147 z)
    (drv44_1 z hz) (drv46_1 z hz)

theorem drv47_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v47 (Function.update z (2 : Fin 8) t)) (v149 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v44 v46 (v142 z) (v147 z)
    (drv44_2 z hz) (drv46_2 z hz)

theorem drv47_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v47 (Function.update z (3 : Fin 8) t)) (v166 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v44 v46 (v159 z) (v164 z)
    (drv44_3 z hz) (drv46_3 z hz)

theorem drv47_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v47 (Function.update z (4 : Fin 8) t)) (v149 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v44 v46 (v142 z) (v147 z)
    (drv44_4 z hz) (drv46_4 z hz)

theorem drv48_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v48 (Function.update z (0 : Fin 8) t)) (v175 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v16 v3 (v133 z) (v133 z)
    (drv16_0 z hz) (drv3_0 z hz)

theorem drv48_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v48 (Function.update z (1 : Fin 8) t)) (v175 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v16 v3 (v133 z) (v133 z)
    (drv16_1 z hz) (drv3_1 z hz)

theorem drv48_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v48 (Function.update z (2 : Fin 8) t)) (v175 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v16 v3 (v133 z) (v133 z)
    (drv16_2 z hz) (drv3_2 z hz)

theorem drv48_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v48 (Function.update z (3 : Fin 8) t)) (v182 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v16 v3 (v133 z) (v10 z)
    (drv16_3 z hz) (drv3_3 z hz)

theorem drv48_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v48 (Function.update z (4 : Fin 8) t)) (v175 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v16 v3 (v133 z) (v133 z)
    (drv16_4 z hz) (drv3_4 z hz)

theorem drv49_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v49 (Function.update z (0 : Fin 8) t)) (v178 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v48 v46 (v175 z) (v147 z)
    (drv48_0 z hz) (drv46_0 z hz)

theorem drv49_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v49 (Function.update z (1 : Fin 8) t)) (v178 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v48 v46 (v175 z) (v147 z)
    (drv48_1 z hz) (drv46_1 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v10 v12 v133 v147 v164 v175 v178 v182 v185 v2 v257 v260 v261 v262 v319 v322 v323 v324 v46 v48 v49 v50 v51 v52 v53)

theorem drv49_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v49 (Function.update z (2 : Fin 8) t)) (v178 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v48 v46 (v175 z) (v147 z)
    (drv48_2 z hz) (drv46_2 z hz)

theorem drv49_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v49 (Function.update z (3 : Fin 8) t)) (v185 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v48 v46 (v182 z) (v164 z)
    (drv48_3 z hz) (drv46_3 z hz)

theorem drv49_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v49 (Function.update z (4 : Fin 8) t)) (v178 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v48 v46 (v175 z) (v147 z)
    (drv48_4 z hz) (drv46_4 z hz)

theorem drv50_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v50 (Function.update z (0 : Fin 8) t)) (v257 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v12 v2 (v133 z) (v133 z)
    (drv12_0 z hz) (drv2_0 z hz)

theorem drv50_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v50 (Function.update z (1 : Fin 8) t)) (v257 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v12 v2 (v133 z) (v133 z)
    (drv12_1 z hz) (drv2_1 z hz)

theorem drv50_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v50 (Function.update z (2 : Fin 8) t)) (v319 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v12 v2 (v133 z) (v10 z)
    (drv12_2 z hz) (drv2_2 z hz)

theorem drv50_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v50 (Function.update z (3 : Fin 8) t)) (v257 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v12 v2 (v133 z) (v133 z)
    (drv12_3 z hz) (drv2_3 z hz)

theorem drv50_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v50 (Function.update z (4 : Fin 8) t)) (v257 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v12 v2 (v133 z) (v133 z)
    (drv12_4 z hz) (drv2_4 z hz)

theorem drv51_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v51 (Function.update z (0 : Fin 8) t)) (v260 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v50 v2 (v257 z) (v133 z)
    (drv50_0 z hz) (drv2_0 z hz)

theorem drv51_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v51 (Function.update z (1 : Fin 8) t)) (v260 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v50 v2 (v257 z) (v133 z)
    (drv50_1 z hz) (drv2_1 z hz)

theorem drv51_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v51 (Function.update z (2 : Fin 8) t)) (v322 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v50 v2 (v319 z) (v10 z)
    (drv50_2 z hz) (drv2_2 z hz)

theorem drv51_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v51 (Function.update z (3 : Fin 8) t)) (v260 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v50 v2 (v257 z) (v133 z)
    (drv50_3 z hz) (drv2_3 z hz)

theorem drv51_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v51 (Function.update z (4 : Fin 8) t)) (v260 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v50 v2 (v257 z) (v133 z)
    (drv50_4 z hz) (drv2_4 z hz)

theorem drv52_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v52 (Function.update z (0 : Fin 8) t)) (v261 z) (z 0) :=
  (drv51_0 z hz).neg

theorem drv52_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v52 (Function.update z (1 : Fin 8) t)) (v261 z) (z 1) :=
  (drv51_1 z hz).neg

theorem drv52_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v52 (Function.update z (2 : Fin 8) t)) (v323 z) (z 2) :=
  (drv51_2 z hz).neg

theorem drv52_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v52 (Function.update z (3 : Fin 8) t)) (v261 z) (z 3) :=
  (drv51_3 z hz).neg

theorem drv52_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v52 (Function.update z (4 : Fin 8) t)) (v261 z) (z 4) :=
  (drv51_4 z hz).neg

theorem drv53_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v53 (Function.update z (0 : Fin 8) t)) (v262 z) (z 0) :=
  (drv10_0 z hz).add (drv52_0 z hz)

theorem drv53_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v53 (Function.update z (1 : Fin 8) t)) (v262 z) (z 1) :=
  (drv10_1 z hz).add (drv52_1 z hz)

theorem drv53_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v53 (Function.update z (2 : Fin 8) t)) (v324 z) (z 2) :=
  (drv10_2 z hz).add (drv52_2 z hz)

theorem drv53_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v53 (Function.update z (3 : Fin 8) t)) (v262 z) (z 3) :=
  (drv10_3 z hz).add (drv52_3 z hz)

theorem drv53_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v53 (Function.update z (4 : Fin 8) t)) (v262 z) (z 4) :=
  (drv10_4 z hz).add (drv52_4 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open Links.Upper.StressChart.Circuit (b54 range54)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v10 v133 v16 v2 v262 v264 v267 v269 v324 v326 v329 v331 v395 v398 v426 v429 v53 v54 v55 v56 v57 v58)
open Exact.Interval (deriv_inv_form)

theorem drv54_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v54 (Function.update z (0 : Fin 8) t)) (v264 z) (z 0) :=
  (drv10_0 z hz).add (drv51_0 z hz)

theorem drv54_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v54 (Function.update z (1 : Fin 8) t)) (v264 z) (z 1) :=
  (drv10_1 z hz).add (drv51_1 z hz)

theorem drv54_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v54 (Function.update z (2 : Fin 8) t)) (v326 z) (z 2) :=
  (drv10_2 z hz).add (drv51_2 z hz)

theorem drv54_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v54 (Function.update z (3 : Fin 8) t)) (v264 z) (z 3) :=
  (drv10_3 z hz).add (drv51_3 z hz)

theorem drv54_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v54 (Function.update z (4 : Fin 8) t)) (v264 z) (z 4) :=
  (drv10_4 z hz).add (drv51_4 z hz)

theorem drv55_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v55 (Function.update z (0 : Fin 8) t)) (v267 z) (z 0) :=
  by
    have hn : v54 (Function.update z (0 : Fin 8) (z 0)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b54).lo ∨ (b54).hi < 0) (range54 z hz)
    have h := deriv_inv_form (drv54_0 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv55_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v55 (Function.update z (1 : Fin 8) t)) (v267 z) (z 1) :=
  by
    have hn : v54 (Function.update z (1 : Fin 8) (z 1)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b54).lo ∨ (b54).hi < 0) (range54 z hz)
    have h := deriv_inv_form (drv54_1 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv55_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v55 (Function.update z (2 : Fin 8) t)) (v329 z) (z 2) :=
  by
    have hn : v54 (Function.update z (2 : Fin 8) (z 2)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b54).lo ∨ (b54).hi < 0) (range54 z hz)
    have h := deriv_inv_form (drv54_2 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv55_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v55 (Function.update z (3 : Fin 8) t)) (v267 z) (z 3) :=
  by
    have hn : v54 (Function.update z (3 : Fin 8) (z 3)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b54).lo ∨ (b54).hi < 0) (range54 z hz)
    have h := deriv_inv_form (drv54_3 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv55_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v55 (Function.update z (4 : Fin 8) t)) (v267 z) (z 4) :=
  by
    have hn : v54 (Function.update z (4 : Fin 8) (z 4)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b54).lo ∨ (b54).hi < 0) (range54 z hz)
    have h := deriv_inv_form (drv54_4 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv56_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v56 (Function.update z (0 : Fin 8) t)) (v269 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v53 v55 (v262 z) (v267 z)
    (drv53_0 z hz) (drv55_0 z hz)

theorem drv56_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v56 (Function.update z (1 : Fin 8) t)) (v269 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v53 v55 (v262 z) (v267 z)
    (drv53_1 z hz) (drv55_1 z hz)

theorem drv56_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v56 (Function.update z (2 : Fin 8) t)) (v331 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v53 v55 (v324 z) (v329 z)
    (drv53_2 z hz) (drv55_2 z hz)

theorem drv56_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v56 (Function.update z (3 : Fin 8) t)) (v269 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v53 v55 (v262 z) (v267 z)
    (drv53_3 z hz) (drv55_3 z hz)

theorem drv56_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v56 (Function.update z (4 : Fin 8) t)) (v269 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v53 v55 (v262 z) (v267 z)
    (drv53_4 z hz) (drv55_4 z hz)

theorem drv57_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v57 (Function.update z (0 : Fin 8) t)) (v395 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v16 v2 (v133 z) (v133 z)
    (drv16_0 z hz) (drv2_0 z hz)

theorem drv57_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v57 (Function.update z (1 : Fin 8) t)) (v395 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v16 v2 (v133 z) (v133 z)
    (drv16_1 z hz) (drv2_1 z hz)

theorem drv57_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v57 (Function.update z (2 : Fin 8) t)) (v426 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v16 v2 (v133 z) (v10 z)
    (drv16_2 z hz) (drv2_2 z hz)

theorem drv57_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v57 (Function.update z (3 : Fin 8) t)) (v395 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v16 v2 (v133 z) (v133 z)
    (drv16_3 z hz) (drv2_3 z hz)

theorem drv57_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v57 (Function.update z (4 : Fin 8) t)) (v395 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v16 v2 (v133 z) (v133 z)
    (drv16_4 z hz) (drv2_4 z hz)

theorem drv58_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v58 (Function.update z (0 : Fin 8) t)) (v398 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v57 v55 (v395 z) (v267 z)
    (drv57_0 z hz) (drv55_0 z hz)

theorem drv58_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v58 (Function.update z (1 : Fin 8) t)) (v398 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v57 v55 (v395 z) (v267 z)
    (drv57_1 z hz) (drv55_1 z hz)

theorem drv58_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v58 (Function.update z (2 : Fin 8) t)) (v429 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v57 v55 (v426 z) (v329 z)
    (drv57_2 z hz) (drv55_2 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v10 v133 v149 v151 v152 v166 v168 v169 v171 v172 v178 v180 v185 v187 v189 v199 v267 v270 v312 v332 v395 v398 v4 v47 v49 v55 v57 v58 v59 v60 v61 v62 v63)

theorem drv58_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v58 (Function.update z (3 : Fin 8) t)) (v398 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v57 v55 (v395 z) (v267 z)
    (drv57_3 z hz) (drv55_3 z hz)

theorem drv58_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v58 (Function.update z (4 : Fin 8) t)) (v398 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v57 v55 (v395 z) (v267 z)
    (drv57_4 z hz) (drv55_4 z hz)

theorem drv59_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v59 (Function.update z (0 : Fin 8) t)) (v270 z) (z 0) :=
  (drv21_0 z hz).add (drv56_0 z hz)

theorem drv59_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v59 (Function.update z (1 : Fin 8) t)) (v312 z) (z 1) :=
  (drv21_1 z hz).add (drv56_1 z hz)

theorem drv59_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v59 (Function.update z (2 : Fin 8) t)) (v332 z) (z 2) :=
  (drv21_2 z hz).add (drv56_2 z hz)

theorem drv59_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v59 (Function.update z (3 : Fin 8) t)) (v312 z) (z 3) :=
  (drv21_3 z hz).add (drv56_3 z hz)

theorem drv59_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v59 (Function.update z (4 : Fin 8) t)) (v312 z) (z 4) :=
  (drv21_4 z hz).add (drv56_4 z hz)

theorem drv60_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v60 (Function.update z (0 : Fin 8) t)) (v151 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v4 v47 (v133 z) (v149 z)
    (drv4_0 z hz) (drv47_0 z hz)

theorem drv60_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v60 (Function.update z (1 : Fin 8) t)) (v151 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v4 v47 (v133 z) (v149 z)
    (drv4_1 z hz) (drv47_1 z hz)

theorem drv60_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v60 (Function.update z (2 : Fin 8) t)) (v151 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v4 v47 (v133 z) (v149 z)
    (drv4_2 z hz) (drv47_2 z hz)

theorem drv60_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v60 (Function.update z (3 : Fin 8) t)) (v168 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v4 v47 (v133 z) (v166 z)
    (drv4_3 z hz) (drv47_3 z hz)

theorem drv60_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v60 (Function.update z (4 : Fin 8) t)) (v171 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v4 v47 (v10 z) (v149 z)
    (drv4_4 z hz) (drv47_4 z hz)

theorem drv61_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v61 (Function.update z (0 : Fin 8) t)) (v152 z) (z 0) :=
  (drv10_0 z hz).add (drv60_0 z hz)

theorem drv61_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v61 (Function.update z (1 : Fin 8) t)) (v152 z) (z 1) :=
  (drv10_1 z hz).add (drv60_1 z hz)

theorem drv61_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v61 (Function.update z (2 : Fin 8) t)) (v152 z) (z 2) :=
  (drv10_2 z hz).add (drv60_2 z hz)

theorem drv61_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v61 (Function.update z (3 : Fin 8) t)) (v169 z) (z 3) :=
  (drv10_3 z hz).add (drv60_3 z hz)

theorem drv61_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v61 (Function.update z (4 : Fin 8) t)) (v172 z) (z 4) :=
  (drv10_4 z hz).add (drv60_4 z hz)

theorem drv62_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v62 (Function.update z (0 : Fin 8) t)) (v180 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v4 v49 (v133 z) (v178 z)
    (drv4_0 z hz) (drv49_0 z hz)

theorem drv62_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v62 (Function.update z (1 : Fin 8) t)) (v180 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v4 v49 (v133 z) (v178 z)
    (drv4_1 z hz) (drv49_1 z hz)

theorem drv62_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v62 (Function.update z (2 : Fin 8) t)) (v180 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v4 v49 (v133 z) (v178 z)
    (drv4_2 z hz) (drv49_2 z hz)

theorem drv62_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v62 (Function.update z (3 : Fin 8) t)) (v187 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v4 v49 (v133 z) (v185 z)
    (drv4_3 z hz) (drv49_3 z hz)

theorem drv62_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v62 (Function.update z (4 : Fin 8) t)) (v189 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v4 v49 (v10 z) (v178 z)
    (drv4_4 z hz) (drv49_4 z hz)

theorem drv63_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v63 (Function.update z (0 : Fin 8) t)) (v199 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v61 v61 (v152 z) (v152 z)
    (drv61_0 z hz) (drv61_0 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v12 v133 v152 v16 v169 v172 v180 v187 v189 v192 v199 v202 v205 v206 v339 v346 v348 v351 v352 v364 v371 v373 v376 v377 v61 v62 v63 v64 v65 v66 v67)

theorem drv63_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v63 (Function.update z (1 : Fin 8) t)) (v199 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v61 v61 (v152 z) (v152 z)
    (drv61_1 z hz) (drv61_1 z hz)

theorem drv63_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v63 (Function.update z (2 : Fin 8) t)) (v199 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v61 v61 (v152 z) (v152 z)
    (drv61_2 z hz) (drv61_2 z hz)

theorem drv63_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v63 (Function.update z (3 : Fin 8) t)) (v346 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v61 v61 (v169 z) (v169 z)
    (drv61_3 z hz) (drv61_3 z hz)

theorem drv63_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v63 (Function.update z (4 : Fin 8) t)) (v371 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v61 v61 (v172 z) (v172 z)
    (drv61_4 z hz) (drv61_4 z hz)

theorem drv64_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v64 (Function.update z (0 : Fin 8) t)) (v202 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v12 v62 (v133 z) (v180 z)
    (drv12_0 z hz) (drv62_0 z hz)

theorem drv64_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v64 (Function.update z (1 : Fin 8) t)) (v202 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v12 v62 (v133 z) (v180 z)
    (drv12_1 z hz) (drv62_1 z hz)

theorem drv64_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v64 (Function.update z (2 : Fin 8) t)) (v202 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v12 v62 (v133 z) (v180 z)
    (drv12_2 z hz) (drv62_2 z hz)

theorem drv64_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v64 (Function.update z (3 : Fin 8) t)) (v348 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v12 v62 (v133 z) (v187 z)
    (drv12_3 z hz) (drv62_3 z hz)

theorem drv64_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v64 (Function.update z (4 : Fin 8) t)) (v373 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v12 v62 (v133 z) (v189 z)
    (drv12_4 z hz) (drv62_4 z hz)

theorem drv65_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v65 (Function.update z (0 : Fin 8) t)) (v205 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v64 v62 (v202 z) (v180 z)
    (drv64_0 z hz) (drv62_0 z hz)

theorem drv65_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v65 (Function.update z (1 : Fin 8) t)) (v205 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v64 v62 (v202 z) (v180 z)
    (drv64_1 z hz) (drv62_1 z hz)

theorem drv65_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v65 (Function.update z (2 : Fin 8) t)) (v205 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v64 v62 (v202 z) (v180 z)
    (drv64_2 z hz) (drv62_2 z hz)

theorem drv65_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v65 (Function.update z (3 : Fin 8) t)) (v351 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v64 v62 (v348 z) (v187 z)
    (drv64_3 z hz) (drv62_3 z hz)

theorem drv65_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v65 (Function.update z (4 : Fin 8) t)) (v376 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v64 v62 (v373 z) (v189 z)
    (drv64_4 z hz) (drv62_4 z hz)

theorem drv66_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v66 (Function.update z (0 : Fin 8) t)) (v206 z) (z 0) :=
  (drv63_0 z hz).add (drv65_0 z hz)

theorem drv66_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v66 (Function.update z (1 : Fin 8) t)) (v206 z) (z 1) :=
  (drv63_1 z hz).add (drv65_1 z hz)

theorem drv66_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v66 (Function.update z (2 : Fin 8) t)) (v206 z) (z 2) :=
  (drv63_2 z hz).add (drv65_2 z hz)

theorem drv66_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v66 (Function.update z (3 : Fin 8) t)) (v352 z) (z 3) :=
  (drv63_3 z hz).add (drv65_3 z hz)

theorem drv66_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v66 (Function.update z (4 : Fin 8) t)) (v377 z) (z 4) :=
  (drv63_4 z hz).add (drv65_4 z hz)

theorem drv67_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v67 (Function.update z (0 : Fin 8) t)) (v192 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v16 v61 (v133 z) (v152 z)
    (drv16_0 z hz) (drv61_0 z hz)

theorem drv67_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v67 (Function.update z (1 : Fin 8) t)) (v192 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v16 v61 (v133 z) (v152 z)
    (drv16_1 z hz) (drv61_1 z hz)

theorem drv67_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v67 (Function.update z (2 : Fin 8) t)) (v192 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v16 v61 (v133 z) (v152 z)
    (drv16_2 z hz) (drv61_2 z hz)

theorem drv67_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v67 (Function.update z (3 : Fin 8) t)) (v339 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v16 v61 (v133 z) (v169 z)
    (drv16_3 z hz) (drv61_3 z hz)

theorem drv67_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v67 (Function.update z (4 : Fin 8) t)) (v364 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v16 v61 (v133 z) (v172 z)
    (drv16_4 z hz) (drv61_4 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open Links.Upper.StressChart.Circuit (b66 range66)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v152 v169 v172 v180 v192 v195 v209 v211 v213 v339 v342 v355 v357 v358 v364 v367 v380 v382 v383 v389 v61 v62 v66 v67 v68 v69 v70 v71 v72)
open Exact.Interval (deriv_inv_form)

theorem drv68_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v68 (Function.update z (0 : Fin 8) t)) (v195 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v67 v61 (v192 z) (v152 z)
    (drv67_0 z hz) (drv61_0 z hz)

theorem drv68_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v68 (Function.update z (1 : Fin 8) t)) (v195 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v67 v61 (v192 z) (v152 z)
    (drv67_1 z hz) (drv61_1 z hz)

theorem drv68_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v68 (Function.update z (2 : Fin 8) t)) (v195 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v67 v61 (v192 z) (v152 z)
    (drv67_2 z hz) (drv61_2 z hz)

theorem drv68_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v68 (Function.update z (3 : Fin 8) t)) (v342 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v67 v61 (v339 z) (v169 z)
    (drv67_3 z hz) (drv61_3 z hz)

theorem drv68_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v68 (Function.update z (4 : Fin 8) t)) (v367 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v67 v61 (v364 z) (v172 z)
    (drv67_4 z hz) (drv61_4 z hz)

theorem drv69_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v69 (Function.update z (0 : Fin 8) t)) (v209 z) (z 0) :=
  by
    have hn : v66 (Function.update z (0 : Fin 8) (z 0)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b66).lo ∨ (b66).hi < 0) (range66 z hz)
    have h := deriv_inv_form (drv66_0 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv69_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v69 (Function.update z (1 : Fin 8) t)) (v209 z) (z 1) :=
  by
    have hn : v66 (Function.update z (1 : Fin 8) (z 1)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b66).lo ∨ (b66).hi < 0) (range66 z hz)
    have h := deriv_inv_form (drv66_1 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv69_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v69 (Function.update z (2 : Fin 8) t)) (v209 z) (z 2) :=
  by
    have hn : v66 (Function.update z (2 : Fin 8) (z 2)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b66).lo ∨ (b66).hi < 0) (range66 z hz)
    have h := deriv_inv_form (drv66_2 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv69_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v69 (Function.update z (3 : Fin 8) t)) (v355 z) (z 3) :=
  by
    have hn : v66 (Function.update z (3 : Fin 8) (z 3)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b66).lo ∨ (b66).hi < 0) (range66 z hz)
    have h := deriv_inv_form (drv66_3 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv69_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v69 (Function.update z (4 : Fin 8) t)) (v380 z) (z 4) :=
  by
    have hn : v66 (Function.update z (4 : Fin 8) (z 4)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b66).lo ∨ (b66).hi < 0) (range66 z hz)
    have h := deriv_inv_form (drv66_4 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv70_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v70 (Function.update z (0 : Fin 8) t)) (v211 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v68 v69 (v195 z) (v209 z)
    (drv68_0 z hz) (drv69_0 z hz)

theorem drv70_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v70 (Function.update z (1 : Fin 8) t)) (v211 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v68 v69 (v195 z) (v209 z)
    (drv68_1 z hz) (drv69_1 z hz)

theorem drv70_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v70 (Function.update z (2 : Fin 8) t)) (v211 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v68 v69 (v195 z) (v209 z)
    (drv68_2 z hz) (drv69_2 z hz)

theorem drv70_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v70 (Function.update z (3 : Fin 8) t)) (v357 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v68 v69 (v342 z) (v355 z)
    (drv68_3 z hz) (drv69_3 z hz)

theorem drv70_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v70 (Function.update z (4 : Fin 8) t)) (v382 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v68 v69 (v367 z) (v380 z)
    (drv68_4 z hz) (drv69_4 z hz)

theorem drv71_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v71 (Function.update z (0 : Fin 8) t)) (v213 z) (z 0) :=
  (drv70_0 z hz).add (drv31_0 z hz)

theorem drv71_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v71 (Function.update z (1 : Fin 8) t)) (v213 z) (z 1) :=
  (drv70_1 z hz).add (drv31_1 z hz)

theorem drv71_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v71 (Function.update z (2 : Fin 8) t)) (v213 z) (z 2) :=
  (drv70_2 z hz).add (drv31_2 z hz)

theorem drv71_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v71 (Function.update z (3 : Fin 8) t)) (v358 z) (z 3) :=
  (drv70_3 z hz).add (drv31_3 z hz)

theorem drv71_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v71 (Function.update z (4 : Fin 8) t)) (v383 z) (z 4) :=
  (drv70_4 z hz).add (drv31_4 z hz)

theorem drv72_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v72 (Function.update z (0 : Fin 8) t)) (v389 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v67 v62 (v192 z) (v180 z)
    (drv67_0 z hz) (drv62_0 z hz)

theorem drv72_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v72 (Function.update z (1 : Fin 8) t)) (v389 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v67 v62 (v192 z) (v180 z)
    (drv67_1 z hz) (drv62_1 z hz)

theorem drv72_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v72 (Function.update z (2 : Fin 8) t)) (v389 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v67 v62 (v192 z) (v180 z)
    (drv67_2 z hz) (drv62_2 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v10 v133 v187 v189 v209 v271 v272 v274 v275 v313 v314 v316 v333 v334 v336 v339 v355 v359 v361 v364 v380 v385 v389 v392 v4 v438 v441 v449 v452 v62 v67 v69 v72 v73 v74 v75 v76 v77)

theorem drv72_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v72 (Function.update z (3 : Fin 8) t)) (v438 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v67 v62 (v339 z) (v187 z)
    (drv67_3 z hz) (drv62_3 z hz)

theorem drv72_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v72 (Function.update z (4 : Fin 8) t)) (v449 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v67 v62 (v364 z) (v189 z)
    (drv67_4 z hz) (drv62_4 z hz)

theorem drv73_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v73 (Function.update z (0 : Fin 8) t)) (v392 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v72 v69 (v389 z) (v209 z)
    (drv72_0 z hz) (drv69_0 z hz)

theorem drv73_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v73 (Function.update z (1 : Fin 8) t)) (v392 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v72 v69 (v389 z) (v209 z)
    (drv72_1 z hz) (drv69_1 z hz)

theorem drv73_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v73 (Function.update z (2 : Fin 8) t)) (v392 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v72 v69 (v389 z) (v209 z)
    (drv72_2 z hz) (drv69_2 z hz)

theorem drv73_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v73 (Function.update z (3 : Fin 8) t)) (v441 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v72 v69 (v438 z) (v355 z)
    (drv72_3 z hz) (drv69_3 z hz)

theorem drv73_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v73 (Function.update z (4 : Fin 8) t)) (v452 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v72 v69 (v449 z) (v380 z)
    (drv72_4 z hz) (drv69_4 z hz)

theorem drv74_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v74 (Function.update z (0 : Fin 8) t)) (v271 z) (z 0) :=
  (drv59_0 z hz).neg

theorem drv74_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v74 (Function.update z (1 : Fin 8) t)) (v313 z) (z 1) :=
  (drv59_1 z hz).neg

theorem drv74_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v74 (Function.update z (2 : Fin 8) t)) (v333 z) (z 2) :=
  (drv59_2 z hz).neg

theorem drv74_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v74 (Function.update z (3 : Fin 8) t)) (v313 z) (z 3) :=
  (drv59_3 z hz).neg

theorem drv74_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v74 (Function.update z (4 : Fin 8) t)) (v313 z) (z 4) :=
  (drv59_4 z hz).neg

theorem drv75_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v75 (Function.update z (0 : Fin 8) t)) (v272 z) (z 0) :=
  (drv30_0 z hz).add (drv74_0 z hz)

theorem drv75_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v75 (Function.update z (1 : Fin 8) t)) (v314 z) (z 1) :=
  (drv30_1 z hz).add (drv74_1 z hz)

theorem drv75_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v75 (Function.update z (2 : Fin 8) t)) (v334 z) (z 2) :=
  (drv30_2 z hz).add (drv74_2 z hz)

theorem drv75_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v75 (Function.update z (3 : Fin 8) t)) (v359 z) (z 3) :=
  (drv30_3 z hz).add (drv74_3 z hz)

theorem drv75_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v75 (Function.update z (4 : Fin 8) t)) (v359 z) (z 4) :=
  (drv30_4 z hz).add (drv74_4 z hz)

theorem drv76_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v76 (Function.update z (0 : Fin 8) t)) (v274 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v4 v75 (v133 z) (v272 z)
    (drv4_0 z hz) (drv75_0 z hz)

theorem drv76_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v76 (Function.update z (1 : Fin 8) t)) (v316 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v4 v75 (v133 z) (v314 z)
    (drv4_1 z hz) (drv75_1 z hz)

theorem drv76_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v76 (Function.update z (2 : Fin 8) t)) (v336 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v4 v75 (v133 z) (v334 z)
    (drv4_2 z hz) (drv75_2 z hz)

theorem drv76_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v76 (Function.update z (3 : Fin 8) t)) (v361 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v4 v75 (v133 z) (v359 z)
    (drv4_3 z hz) (drv75_3 z hz)

theorem drv76_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v76 (Function.update z (4 : Fin 8) t)) (v385 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v4 v75 (v10 z) (v359 z)
    (drv4_4 z hz) (drv75_4 z hz)

theorem drv77_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v77 (Function.update z (0 : Fin 8) t)) (v275 z) (z 0) :=
  (drv71_0 z hz).add (drv76_0 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v133 v317 v337 v362 v386 v393 v4 v408 v409 v411 v421 v422 v424 v431 v432 v434 v442 v443 v445 v453 v77 v78 v79 v80 v81)

theorem drv77_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v77 (Function.update z (1 : Fin 8) t)) (v317 z) (z 1) :=
  (drv71_1 z hz).add (drv76_1 z hz)

theorem drv77_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v77 (Function.update z (2 : Fin 8) t)) (v337 z) (z 2) :=
  (drv71_2 z hz).add (drv76_2 z hz)

theorem drv77_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v77 (Function.update z (3 : Fin 8) t)) (v362 z) (z 3) :=
  (drv71_3 z hz).add (drv76_3 z hz)

theorem drv77_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v77 (Function.update z (4 : Fin 8) t)) (v386 z) (z 4) :=
  (drv71_4 z hz).add (drv76_4 z hz)

theorem drv78_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v78 (Function.update z (0 : Fin 8) t)) (v393 z) (z 0) :=
  (drv73_0 z hz).neg

theorem drv78_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v78 (Function.update z (1 : Fin 8) t)) (v393 z) (z 1) :=
  (drv73_1 z hz).neg

theorem drv78_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v78 (Function.update z (2 : Fin 8) t)) (v393 z) (z 2) :=
  (drv73_2 z hz).neg

theorem drv78_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v78 (Function.update z (3 : Fin 8) t)) (v442 z) (z 3) :=
  (drv73_3 z hz).neg

theorem drv78_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v78 (Function.update z (4 : Fin 8) t)) (v453 z) (z 4) :=
  (drv73_4 z hz).neg

theorem drv79_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v79 (Function.update z (0 : Fin 8) t)) (v408 z) (z 0) :=
  (drv36_0 z hz).neg

theorem drv79_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v79 (Function.update z (1 : Fin 8) t)) (v421 z) (z 1) :=
  (drv36_1 z hz).neg

theorem drv79_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v79 (Function.update z (2 : Fin 8) t)) (v431 z) (z 2) :=
  (drv36_2 z hz).neg

theorem drv79_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v79 (Function.update z (3 : Fin 8) t)) (v431 z) (z 3) :=
  (drv36_3 z hz).neg

theorem drv79_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v79 (Function.update z (4 : Fin 8) t)) (v431 z) (z 4) :=
  (drv36_4 z hz).neg

theorem drv80_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v80 (Function.update z (0 : Fin 8) t)) (v409 z) (z 0) :=
  (drv58_0 z hz).add (drv79_0 z hz)

theorem drv80_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v80 (Function.update z (1 : Fin 8) t)) (v422 z) (z 1) :=
  (drv58_1 z hz).add (drv79_1 z hz)

theorem drv80_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v80 (Function.update z (2 : Fin 8) t)) (v432 z) (z 2) :=
  (drv58_2 z hz).add (drv79_2 z hz)

theorem drv80_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v80 (Function.update z (3 : Fin 8) t)) (v443 z) (z 3) :=
  (drv58_3 z hz).add (drv79_3 z hz)

theorem drv80_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v80 (Function.update z (4 : Fin 8) t)) (v443 z) (z 4) :=
  (drv58_4 z hz).add (drv79_4 z hz)

theorem drv81_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v81 (Function.update z (0 : Fin 8) t)) (v411 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v4 v80 (v133 z) (v409 z)
    (drv4_0 z hz) (drv80_0 z hz)

theorem drv81_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v81 (Function.update z (1 : Fin 8) t)) (v424 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v4 v80 (v133 z) (v422 z)
    (drv4_1 z hz) (drv80_1 z hz)

theorem drv81_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v81 (Function.update z (2 : Fin 8) t)) (v434 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v4 v80 (v133 z) (v432 z)
    (drv4_2 z hz) (drv80_2 z hz)

theorem drv81_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v81 (Function.update z (3 : Fin 8) t)) (v445 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v4 v80 (v133 z) (v443 z)
    (drv4_3 z hz) (drv80_3 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v10 v133 v20 v229 v252 v290 v30 v308 v318 v36 v4 v40 v407 v412 v420 v425 v435 v443 v446 v455 v456 v463 v465 v470 v472 v477 v479 v481 v484 v486 v488 v491 v493 v495 v497 v499 v501 v80 v81 v82 v83 v84 v85 v86)

theorem drv81_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v81 (Function.update z (4 : Fin 8) t)) (v455 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v4 v80 (v10 z) (v443 z)
    (drv4_4 z hz) (drv80_4 z hz)

theorem drv82_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v82 (Function.update z (0 : Fin 8) t)) (v412 z) (z 0) :=
  (drv78_0 z hz).add (drv81_0 z hz)

theorem drv82_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v82 (Function.update z (1 : Fin 8) t)) (v425 z) (z 1) :=
  (drv78_1 z hz).add (drv81_1 z hz)

theorem drv82_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v82 (Function.update z (2 : Fin 8) t)) (v435 z) (z 2) :=
  (drv78_2 z hz).add (drv81_2 z hz)

theorem drv82_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v82 (Function.update z (3 : Fin 8) t)) (v446 z) (z 3) :=
  (drv78_3 z hz).add (drv81_3 z hz)

theorem drv82_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v82 (Function.update z (4 : Fin 8) t)) (v456 z) (z 4) :=
  (drv78_4 z hz).add (drv81_4 z hz)

theorem drv83_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v83 (Function.update z (0 : Fin 8) t)) (v465 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v4 v40 (v133 z) (v463 z)
    (drv4_0 z hz) (drv40_0 z hz)

theorem drv83_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v83 (Function.update z (1 : Fin 8) t)) (v472 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v4 v40 (v133 z) (v470 z)
    (drv4_1 z hz) (drv40_1 z hz)

theorem drv83_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v83 (Function.update z (2 : Fin 8) t)) (v479 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v4 v40 (v133 z) (v477 z)
    (drv4_2 z hz) (drv40_2 z hz)

theorem drv83_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v83 (Function.update z (3 : Fin 8) t)) (v479 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v4 v40 (v133 z) (v477 z)
    (drv4_3 z hz) (drv40_3 z hz)

theorem drv83_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v83 (Function.update z (4 : Fin 8) t)) (v481 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v4 v40 (v10 z) (v477 z)
    (drv4_4 z hz) (drv40_4 z hz)

theorem drv84_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v84 (Function.update z (0 : Fin 8) t)) (v484 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v4 v20 (v133 z) (v229 z)
    (drv4_0 z hz) (drv20_0 z hz)

theorem drv84_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v84 (Function.update z (1 : Fin 8) t)) (v486 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v4 v20 (v133 z) (v290 z)
    (drv4_1 z hz) (drv20_1 z hz)

theorem drv84_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v84 (Function.update z (2 : Fin 8) t)) (v486 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v4 v20 (v133 z) (v290 z)
    (drv4_2 z hz) (drv20_2 z hz)

theorem drv84_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v84 (Function.update z (3 : Fin 8) t)) (v486 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v4 v20 (v133 z) (v290 z)
    (drv4_3 z hz) (drv20_3 z hz)

theorem drv84_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v84 (Function.update z (4 : Fin 8) t)) (v488 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v4 v20 (v10 z) (v290 z)
    (drv4_4 z hz) (drv20_4 z hz)

theorem drv85_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v85 (Function.update z (0 : Fin 8) t)) (v491 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v4 v30 (v133 z) (v252 z)
    (drv4_0 z hz) (drv30_0 z hz)

theorem drv85_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v85 (Function.update z (1 : Fin 8) t)) (v493 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v4 v30 (v133 z) (v308 z)
    (drv4_1 z hz) (drv30_1 z hz)

theorem drv85_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v85 (Function.update z (2 : Fin 8) t)) (v495 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v4 v30 (v133 z) (v318 z)
    (drv4_2 z hz) (drv30_2 z hz)

theorem drv85_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v85 (Function.update z (3 : Fin 8) t)) (v495 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v4 v30 (v133 z) (v318 z)
    (drv4_3 z hz) (drv30_3 z hz)

theorem drv85_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v85 (Function.update z (4 : Fin 8) t)) (v497 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v4 v30 (v10 z) (v318 z)
    (drv4_4 z hz) (drv30_4 z hz)

theorem drv86_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v86 (Function.update z (0 : Fin 8) t)) (v499 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v4 v36 (v133 z) (v407 z)
    (drv4_0 z hz) (drv36_0 z hz)

theorem drv86_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v86 (Function.update z (1 : Fin 8) t)) (v501 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v4 v36 (v133 z) (v420 z)
    (drv4_1 z hz) (drv36_1 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v10 v12 v133 v21 v213 v255 v275 v311 v317 v337 v358 v36 v362 v383 v386 v393 v4 v412 v425 v430 v435 v442 v446 v453 v456 v503 v505 v508 v510 v512 v572 v575 v578 v579 v601 v603 v605 v627 v629 v631 v654 v656 v659 v683 v685 v688 v71 v77 v78 v82 v86 v87 v88 v89 v90 v91)

theorem drv86_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v86 (Function.update z (2 : Fin 8) t)) (v503 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v4 v36 (v133 z) (v430 z)
    (drv4_2 z hz) (drv36_2 z hz)

theorem drv86_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v86 (Function.update z (3 : Fin 8) t)) (v503 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v4 v36 (v133 z) (v430 z)
    (drv4_3 z hz) (drv36_3 z hz)

theorem drv86_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v86 (Function.update z (4 : Fin 8) t)) (v505 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v4 v36 (v10 z) (v430 z)
    (drv4_4 z hz) (drv36_4 z hz)

theorem drv87_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v87 (Function.update z (0 : Fin 8) t)) (v508 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v4 v21 (v133 z) (v255 z)
    (drv4_0 z hz) (drv21_0 z hz)

theorem drv87_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v87 (Function.update z (1 : Fin 8) t)) (v510 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v4 v21 (v133 z) (v311 z)
    (drv4_1 z hz) (drv21_1 z hz)

theorem drv87_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v87 (Function.update z (2 : Fin 8) t)) (v510 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v4 v21 (v133 z) (v311 z)
    (drv4_2 z hz) (drv21_2 z hz)

theorem drv87_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v87 (Function.update z (3 : Fin 8) t)) (v510 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v4 v21 (v133 z) (v311 z)
    (drv4_3 z hz) (drv21_3 z hz)

theorem drv87_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v87 (Function.update z (4 : Fin 8) t)) (v512 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v4 v21 (v10 z) (v311 z)
    (drv4_4 z hz) (drv21_4 z hz)

theorem drv88_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v88 (Function.update z (0 : Fin 8) t)) (v572 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v77 v71 (v275 z) (v213 z)
    (drv77_0 z hz) (drv71_0 z hz)

theorem drv88_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v88 (Function.update z (1 : Fin 8) t)) (v601 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v77 v71 (v317 z) (v213 z)
    (drv77_1 z hz) (drv71_1 z hz)

theorem drv88_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v88 (Function.update z (2 : Fin 8) t)) (v627 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v77 v71 (v337 z) (v213 z)
    (drv77_2 z hz) (drv71_2 z hz)

theorem drv88_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v88 (Function.update z (3 : Fin 8) t)) (v654 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v77 v71 (v362 z) (v358 z)
    (drv77_3 z hz) (drv71_3 z hz)

theorem drv88_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v88 (Function.update z (4 : Fin 8) t)) (v683 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v77 v71 (v386 z) (v383 z)
    (drv77_4 z hz) (drv71_4 z hz)

theorem drv89_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v89 (Function.update z (0 : Fin 8) t)) (v575 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v12 v82 (v133 z) (v412 z)
    (drv12_0 z hz) (drv82_0 z hz)

theorem drv89_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v89 (Function.update z (1 : Fin 8) t)) (v603 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v12 v82 (v133 z) (v425 z)
    (drv12_1 z hz) (drv82_1 z hz)

theorem drv89_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v89 (Function.update z (2 : Fin 8) t)) (v629 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v12 v82 (v133 z) (v435 z)
    (drv12_2 z hz) (drv82_2 z hz)

theorem drv89_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v89 (Function.update z (3 : Fin 8) t)) (v656 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v12 v82 (v133 z) (v446 z)
    (drv12_3 z hz) (drv82_3 z hz)

theorem drv89_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v89 (Function.update z (4 : Fin 8) t)) (v685 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v12 v82 (v133 z) (v456 z)
    (drv12_4 z hz) (drv82_4 z hz)

theorem drv90_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v90 (Function.update z (0 : Fin 8) t)) (v578 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v89 v78 (v575 z) (v393 z)
    (drv89_0 z hz) (drv78_0 z hz)

theorem drv90_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v90 (Function.update z (1 : Fin 8) t)) (v605 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v89 v78 (v603 z) (v393 z)
    (drv89_1 z hz) (drv78_1 z hz)

theorem drv90_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v90 (Function.update z (2 : Fin 8) t)) (v631 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v89 v78 (v629 z) (v393 z)
    (drv89_2 z hz) (drv78_2 z hz)

theorem drv90_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v90 (Function.update z (3 : Fin 8) t)) (v659 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v89 v78 (v656 z) (v442 z)
    (drv89_3 z hz) (drv78_3 z hz)

theorem drv90_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v90 (Function.update z (4 : Fin 8) t)) (v688 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v89 v78 (v685 z) (v453 z)
    (drv89_4 z hz) (drv78_4 z hz)

theorem drv91_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v91 (Function.update z (0 : Fin 8) t)) (v579 z) (z 0) :=
  (drv88_0 z hz).add (drv90_0 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v133 v16 v275 v317 v337 v362 v386 v412 v425 v435 v446 v456 v575 v579 v581 v585 v588 v589 v603 v606 v608 v612 v615 v616 v629 v632 v634 v638 v641 v642 v656 v660 v662 v666 v669 v670 v685 v689 v691 v695 v698 v77 v82 v89 v91 v92 v93 v94 v95)

theorem drv91_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v91 (Function.update z (1 : Fin 8) t)) (v606 z) (z 1) :=
  (drv88_1 z hz).add (drv90_1 z hz)

theorem drv91_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v91 (Function.update z (2 : Fin 8) t)) (v632 z) (z 2) :=
  (drv88_2 z hz).add (drv90_2 z hz)

theorem drv91_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v91 (Function.update z (3 : Fin 8) t)) (v660 z) (z 3) :=
  (drv88_3 z hz).add (drv90_3 z hz)

theorem drv91_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v91 (Function.update z (4 : Fin 8) t)) (v689 z) (z 4) :=
  (drv88_4 z hz).add (drv90_4 z hz)

theorem drv92_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v92 (Function.update z (0 : Fin 8) t)) (v581 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v16 v91 (v133 z) (v579 z)
    (drv16_0 z hz) (drv91_0 z hz)

theorem drv92_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v92 (Function.update z (1 : Fin 8) t)) (v608 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v16 v91 (v133 z) (v606 z)
    (drv16_1 z hz) (drv91_1 z hz)

theorem drv92_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v92 (Function.update z (2 : Fin 8) t)) (v634 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v16 v91 (v133 z) (v632 z)
    (drv16_2 z hz) (drv91_2 z hz)

theorem drv92_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v92 (Function.update z (3 : Fin 8) t)) (v662 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v16 v91 (v133 z) (v660 z)
    (drv16_3 z hz) (drv91_3 z hz)

theorem drv92_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v92 (Function.update z (4 : Fin 8) t)) (v691 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v16 v91 (v133 z) (v689 z)
    (drv16_4 z hz) (drv91_4 z hz)

theorem drv93_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v93 (Function.update z (0 : Fin 8) t)) (v585 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v77 v77 (v275 z) (v275 z)
    (drv77_0 z hz) (drv77_0 z hz)

theorem drv93_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v93 (Function.update z (1 : Fin 8) t)) (v612 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v77 v77 (v317 z) (v317 z)
    (drv77_1 z hz) (drv77_1 z hz)

theorem drv93_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v93 (Function.update z (2 : Fin 8) t)) (v638 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v77 v77 (v337 z) (v337 z)
    (drv77_2 z hz) (drv77_2 z hz)

theorem drv93_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v93 (Function.update z (3 : Fin 8) t)) (v666 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v77 v77 (v362 z) (v362 z)
    (drv77_3 z hz) (drv77_3 z hz)

theorem drv93_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v93 (Function.update z (4 : Fin 8) t)) (v695 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v77 v77 (v386 z) (v386 z)
    (drv77_4 z hz) (drv77_4 z hz)

theorem drv94_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v94 (Function.update z (0 : Fin 8) t)) (v588 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v89 v82 (v575 z) (v412 z)
    (drv89_0 z hz) (drv82_0 z hz)

theorem drv94_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v94 (Function.update z (1 : Fin 8) t)) (v615 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v89 v82 (v603 z) (v425 z)
    (drv89_1 z hz) (drv82_1 z hz)

theorem drv94_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v94 (Function.update z (2 : Fin 8) t)) (v641 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v89 v82 (v629 z) (v435 z)
    (drv89_2 z hz) (drv82_2 z hz)

theorem drv94_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v94 (Function.update z (3 : Fin 8) t)) (v669 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v89 v82 (v656 z) (v446 z)
    (drv89_3 z hz) (drv82_3 z hz)

theorem drv94_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v94 (Function.update z (4 : Fin 8) t)) (v698 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v89 v82 (v685 z) (v456 z)
    (drv89_4 z hz) (drv82_4 z hz)

theorem drv95_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v95 (Function.update z (0 : Fin 8) t)) (v589 z) (z 0) :=
  (drv93_0 z hz).add (drv94_0 z hz)

theorem drv95_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v95 (Function.update z (1 : Fin 8) t)) (v616 z) (z 1) :=
  (drv93_1 z hz).add (drv94_1 z hz)

theorem drv95_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v95 (Function.update z (2 : Fin 8) t)) (v642 z) (z 2) :=
  (drv93_2 z hz).add (drv94_2 z hz)

theorem drv95_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v95 (Function.update z (3 : Fin 8) t)) (v670 z) (z 3) :=
  (drv93_3 z hz).add (drv94_3 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open Links.Upper.StressChart.Circuit (b95 range95)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v100 v275 v317 v337 v362 v386 v581 v592 v594 v597 v598 v599 v608 v619 v621 v624 v625 v634 v645 v647 v650 v662 v673 v675 v678 v679 v691 v699 v702 v704 v707 v708 v77 v92 v95 v96 v97 v98 v99)
open Exact.Interval (deriv_inv_form)

theorem drv95_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v95 (Function.update z (4 : Fin 8) t)) (v699 z) (z 4) :=
  (drv93_4 z hz).add (drv94_4 z hz)

theorem drv96_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v96 (Function.update z (0 : Fin 8) t)) (v592 z) (z 0) :=
  by
    have hn : v95 (Function.update z (0 : Fin 8) (z 0)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b95).lo ∨ (b95).hi < 0) (range95 z hz)
    have h := deriv_inv_form (drv95_0 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv96_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v96 (Function.update z (1 : Fin 8) t)) (v619 z) (z 1) :=
  by
    have hn : v95 (Function.update z (1 : Fin 8) (z 1)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b95).lo ∨ (b95).hi < 0) (range95 z hz)
    have h := deriv_inv_form (drv95_1 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv96_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v96 (Function.update z (2 : Fin 8) t)) (v645 z) (z 2) :=
  by
    have hn : v95 (Function.update z (2 : Fin 8) (z 2)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b95).lo ∨ (b95).hi < 0) (range95 z hz)
    have h := deriv_inv_form (drv95_2 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv96_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v96 (Function.update z (3 : Fin 8) t)) (v673 z) (z 3) :=
  by
    have hn : v95 (Function.update z (3 : Fin 8) (z 3)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b95).lo ∨ (b95).hi < 0) (range95 z hz)
    have h := deriv_inv_form (drv95_3 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv96_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v96 (Function.update z (4 : Fin 8) t)) (v702 z) (z 4) :=
  by
    have hn : v95 (Function.update z (4 : Fin 8) (z 4)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Exact.Interval.ne_zero (by decide +kernel : 0 < (b95).lo ∨ (b95).hi < 0) (range95 z hz)
    have h := deriv_inv_form (drv95_4 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv97_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v97 (Function.update z (0 : Fin 8) t)) (v594 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v92 v96 (v581 z) (v592 z)
    (drv92_0 z hz) (drv96_0 z hz)

theorem drv97_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v97 (Function.update z (1 : Fin 8) t)) (v621 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v92 v96 (v608 z) (v619 z)
    (drv92_1 z hz) (drv96_1 z hz)

theorem drv97_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v97 (Function.update z (2 : Fin 8) t)) (v647 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v92 v96 (v634 z) (v645 z)
    (drv92_2 z hz) (drv96_2 z hz)

theorem drv97_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v97 (Function.update z (3 : Fin 8) t)) (v675 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v92 v96 (v662 z) (v673 z)
    (drv92_3 z hz) (drv96_3 z hz)

theorem drv97_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v97 (Function.update z (4 : Fin 8) t)) (v704 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v92 v96 (v691 z) (v702 z)
    (drv92_4 z hz) (drv96_4 z hz)

theorem drv98_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v98 (Function.update z (0 : Fin 8) t)) (v597 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v97 v77 (v594 z) (v275 z)
    (drv97_0 z hz) (drv77_0 z hz)

theorem drv98_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v98 (Function.update z (1 : Fin 8) t)) (v624 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v97 v77 (v621 z) (v317 z)
    (drv97_1 z hz) (drv77_1 z hz)

theorem drv98_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v98 (Function.update z (2 : Fin 8) t)) (v650 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v97 v77 (v647 z) (v337 z)
    (drv97_2 z hz) (drv77_2 z hz)

theorem drv98_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v98 (Function.update z (3 : Fin 8) t)) (v678 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v97 v77 (v675 z) (v362 z)
    (drv97_3 z hz) (drv77_3 z hz)

theorem drv98_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v98 (Function.update z (4 : Fin 8) t)) (v707 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v97 v77 (v704 z) (v386 z)
    (drv97_4 z hz) (drv77_4 z hz)

theorem drv99_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v99 (Function.update z (0 : Fin 8) t)) (v598 z) (z 0) :=
  (drv71_0 z hz).neg

theorem drv99_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v99 (Function.update z (1 : Fin 8) t)) (v598 z) (z 1) :=
  (drv71_1 z hz).neg

theorem drv99_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v99 (Function.update z (2 : Fin 8) t)) (v598 z) (z 2) :=
  (drv71_2 z hz).neg

theorem drv99_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v99 (Function.update z (3 : Fin 8) t)) (v679 z) (z 3) :=
  (drv71_3 z hz).neg

theorem drv99_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v99 (Function.update z (4 : Fin 8) t)) (v708 z) (z 4) :=
  (drv71_4 z hz).neg

theorem drv100_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v100 (Function.update z (0 : Fin 8) t)) (v599 z) (z 0) :=
  (drv98_0 z hz).add (drv99_0 z hz)

theorem drv100_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v100 (Function.update z (1 : Fin 8) t)) (v625 z) (z 1) :=
  (drv98_1 z hz).add (drv99_1 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v100 v101 v102 v103 v104 v18995 v18997 v18999 v19002 v19005 v206 v352 v377 v412 v425 v435 v446 v456 v589 v594 v616 v621 v642 v647 v651 v66 v670 v675 v680 v699 v704 v709 v712 v713 v714 v717 v718 v721 v722 v725 v726 v727 v730 v731 v732 v82 v95 v97)

theorem drv100_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v100 (Function.update z (2 : Fin 8) t)) (v651 z) (z 2) :=
  (drv98_2 z hz).add (drv99_2 z hz)

theorem drv100_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v100 (Function.update z (3 : Fin 8) t)) (v680 z) (z 3) :=
  (drv98_3 z hz).add (drv99_3 z hz)

theorem drv100_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v100 (Function.update z (4 : Fin 8) t)) (v709 z) (z 4) :=
  (drv98_4 z hz).add (drv99_4 z hz)

theorem drv101_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v101 (Function.update z (0 : Fin 8) t)) (v712 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v97 v82 (v594 z) (v412 z)
    (drv97_0 z hz) (drv82_0 z hz)

theorem drv101_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v101 (Function.update z (1 : Fin 8) t)) (v717 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v97 v82 (v621 z) (v425 z)
    (drv97_1 z hz) (drv82_1 z hz)

theorem drv101_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v101 (Function.update z (2 : Fin 8) t)) (v721 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v97 v82 (v647 z) (v435 z)
    (drv97_2 z hz) (drv82_2 z hz)

theorem drv101_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v101 (Function.update z (3 : Fin 8) t)) (v725 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v97 v82 (v675 z) (v446 z)
    (drv97_3 z hz) (drv82_3 z hz)

theorem drv101_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v101 (Function.update z (4 : Fin 8) t)) (v730 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v97 v82 (v704 z) (v456 z)
    (drv97_4 z hz) (drv82_4 z hz)

theorem drv102_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v102 (Function.update z (0 : Fin 8) t)) (v713 z) (z 0) :=
  (drv78_0 z hz).neg

theorem drv102_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v102 (Function.update z (1 : Fin 8) t)) (v713 z) (z 1) :=
  (drv78_1 z hz).neg

theorem drv102_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v102 (Function.update z (2 : Fin 8) t)) (v713 z) (z 2) :=
  (drv78_2 z hz).neg

theorem drv102_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v102 (Function.update z (3 : Fin 8) t)) (v726 z) (z 3) :=
  (drv78_3 z hz).neg

theorem drv102_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v102 (Function.update z (4 : Fin 8) t)) (v731 z) (z 4) :=
  (drv78_4 z hz).neg

theorem drv103_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v103 (Function.update z (0 : Fin 8) t)) (v714 z) (z 0) :=
  (drv101_0 z hz).add (drv102_0 z hz)

theorem drv103_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v103 (Function.update z (1 : Fin 8) t)) (v718 z) (z 1) :=
  (drv101_1 z hz).add (drv102_1 z hz)

theorem drv103_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v103 (Function.update z (2 : Fin 8) t)) (v722 z) (z 2) :=
  (drv101_2 z hz).add (drv102_2 z hz)

theorem drv103_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v103 (Function.update z (3 : Fin 8) t)) (v727 z) (z 3) :=
  (drv101_3 z hz).add (drv102_3 z hz)

theorem drv103_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v103 (Function.update z (4 : Fin 8) t)) (v732 z) (z 4) :=
  (drv101_4 z hz).add (drv102_4 z hz)

theorem drv104_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v104 (Function.update z (0 : Fin 8) t)) (v18995 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v66 v95 (v206 z) (v589 z)
    (drv66_0 z hz) (drv95_0 z hz)

theorem drv104_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v104 (Function.update z (1 : Fin 8) t)) (v18997 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v66 v95 (v206 z) (v616 z)
    (drv66_1 z hz) (drv95_1 z hz)

theorem drv104_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v104 (Function.update z (2 : Fin 8) t)) (v18999 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v66 v95 (v206 z) (v642 z)
    (drv66_2 z hz) (drv95_2 z hz)

theorem drv104_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v104 (Function.update z (3 : Fin 8) t)) (v19002 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v66 v95 (v352 z) (v670 z)
    (drv66_3 z hz) (drv95_3 z hz)

theorem drv104_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v104 (Function.update z (4 : Fin 8) t)) (v19005 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v66 v95 (v377 z) (v699 z)
    (drv66_4 z hz) (drv95_4 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v10 v105 v106 v107 v108 v109 v133 v19006 v19007 v19008 v19011 v19013 v19015 v19018 v19021 v19024 v19027 v19030 v19031 v19032 v19033 v235 v24 v4 v40 v463 v470 v477)

theorem drv105_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v105 (Function.update z (0 : Fin 8) t)) (v19006 z) (z 0) :=
  (drv40_0 z hz).neg

theorem drv105_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v105 (Function.update z (1 : Fin 8) t)) (v19007 z) (z 1) :=
  (drv40_1 z hz).neg

theorem drv105_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v105 (Function.update z (2 : Fin 8) t)) (v19008 z) (z 2) :=
  (drv40_2 z hz).neg

theorem drv105_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v105 (Function.update z (3 : Fin 8) t)) (v19008 z) (z 3) :=
  (drv40_3 z hz).neg

theorem drv105_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v105 (Function.update z (4 : Fin 8) t)) (v19008 z) (z 4) :=
  (drv40_4 z hz).neg

theorem drv106_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v106 (Function.update z (0 : Fin 8) t)) (v19011 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v105 v24 (v19006 z) (v235 z)
    (drv105_0 z hz) (drv24_0 z hz)

theorem drv106_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v106 (Function.update z (1 : Fin 8) t)) (v19013 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v105 v24 (v19007 z) (v235 z)
    (drv105_1 z hz) (drv24_1 z hz)

theorem drv106_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v106 (Function.update z (2 : Fin 8) t)) (v19015 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v105 v24 (v19008 z) (v235 z)
    (drv105_2 z hz) (drv24_2 z hz)

theorem drv106_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v106 (Function.update z (3 : Fin 8) t)) (v19015 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v105 v24 (v19008 z) (v235 z)
    (drv105_3 z hz) (drv24_3 z hz)

theorem drv106_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v106 (Function.update z (4 : Fin 8) t)) (v19015 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v105 v24 (v19008 z) (v235 z)
    (drv105_4 z hz) (drv24_4 z hz)

theorem drv107_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v107 (Function.update z (0 : Fin 8) t)) (v19018 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v4 v4 (v133 z) (v133 z)
    (drv4_0 z hz) (drv4_0 z hz)

theorem drv107_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v107 (Function.update z (1 : Fin 8) t)) (v19018 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v4 v4 (v133 z) (v133 z)
    (drv4_1 z hz) (drv4_1 z hz)

theorem drv107_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v107 (Function.update z (2 : Fin 8) t)) (v19018 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v4 v4 (v133 z) (v133 z)
    (drv4_2 z hz) (drv4_2 z hz)

theorem drv107_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v107 (Function.update z (3 : Fin 8) t)) (v19018 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v4 v4 (v133 z) (v133 z)
    (drv4_3 z hz) (drv4_3 z hz)

theorem drv107_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v107 (Function.update z (4 : Fin 8) t)) (v19021 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v4 v4 (v10 z) (v10 z)
    (drv4_4 z hz) (drv4_4 z hz)

theorem drv108_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v108 (Function.update z (0 : Fin 8) t)) (v19024 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v40 v40 (v463 z) (v463 z)
    (drv40_0 z hz) (drv40_0 z hz)

theorem drv108_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v108 (Function.update z (1 : Fin 8) t)) (v19027 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v40 v40 (v470 z) (v470 z)
    (drv40_1 z hz) (drv40_1 z hz)

theorem drv108_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v108 (Function.update z (2 : Fin 8) t)) (v19030 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v40 v40 (v477 z) (v477 z)
    (drv40_2 z hz) (drv40_2 z hz)

theorem drv108_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v108 (Function.update z (3 : Fin 8) t)) (v19030 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v40 v40 (v477 z) (v477 z)
    (drv40_3 z hz) (drv40_3 z hz)

theorem drv108_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v108 (Function.update z (4 : Fin 8) t)) (v19030 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v40 v40 (v477 z) (v477 z)
    (drv40_4 z hz) (drv40_4 z hz)

theorem drv109_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v109 (Function.update z (0 : Fin 8) t)) (v19031 z) (z 0) :=
  (drv108_0 z hz).add (drv31_0 z hz)

theorem drv109_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v109 (Function.update z (1 : Fin 8) t)) (v19032 z) (z 1) :=
  (drv108_1 z hz).add (drv31_1 z hz)

theorem drv109_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v109 (Function.update z (2 : Fin 8) t)) (v19033 z) (z 2) :=
  (drv108_2 z hz).add (drv31_2 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v10 v106 v107 v109 v110 v111 v112 v113 v114 v12 v133 v16 v19011 v19013 v19015 v19018 v19021 v19031 v19032 v19033 v19036 v19038 v19040 v19042 v19043 v19044 v19045 v19046 v19047 v19048 v19051 v19053 v19055 v19057 v19059 v19062 v19064 v213 v358 v383 v4 v71)

theorem drv109_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v109 (Function.update z (3 : Fin 8) t)) (v19033 z) (z 3) :=
  (drv108_3 z hz).add (drv31_3 z hz)

theorem drv109_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v109 (Function.update z (4 : Fin 8) t)) (v19033 z) (z 4) :=
  (drv108_4 z hz).add (drv31_4 z hz)

theorem drv110_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v110 (Function.update z (0 : Fin 8) t)) (v19036 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v107 v109 (v19018 z) (v19031 z)
    (drv107_0 z hz) (drv109_0 z hz)

theorem drv110_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v110 (Function.update z (1 : Fin 8) t)) (v19038 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v107 v109 (v19018 z) (v19032 z)
    (drv107_1 z hz) (drv109_1 z hz)

theorem drv110_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v110 (Function.update z (2 : Fin 8) t)) (v19040 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v107 v109 (v19018 z) (v19033 z)
    (drv107_2 z hz) (drv109_2 z hz)

theorem drv110_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v110 (Function.update z (3 : Fin 8) t)) (v19040 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v107 v109 (v19018 z) (v19033 z)
    (drv107_3 z hz) (drv109_3 z hz)

theorem drv110_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v110 (Function.update z (4 : Fin 8) t)) (v19042 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v107 v109 (v19021 z) (v19033 z)
    (drv107_4 z hz) (drv109_4 z hz)

theorem drv111_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v111 (Function.update z (0 : Fin 8) t)) (v19043 z) (z 0) :=
  (drv10_0 z hz).add (drv110_0 z hz)

theorem drv111_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v111 (Function.update z (1 : Fin 8) t)) (v19044 z) (z 1) :=
  (drv10_1 z hz).add (drv110_1 z hz)

theorem drv111_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v111 (Function.update z (2 : Fin 8) t)) (v19045 z) (z 2) :=
  (drv10_2 z hz).add (drv110_2 z hz)

theorem drv111_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v111 (Function.update z (3 : Fin 8) t)) (v19045 z) (z 3) :=
  (drv10_3 z hz).add (drv110_3 z hz)

theorem drv111_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v111 (Function.update z (4 : Fin 8) t)) (v19046 z) (z 4) :=
  (drv10_4 z hz).add (drv110_4 z hz)

theorem drv112_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v112 (Function.update z (0 : Fin 8) t)) (v19047 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v16 v4 (v133 z) (v133 z)
    (drv16_0 z hz) (drv4_0 z hz)

theorem drv112_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v112 (Function.update z (1 : Fin 8) t)) (v19047 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v16 v4 (v133 z) (v133 z)
    (drv16_1 z hz) (drv4_1 z hz)

theorem drv112_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v112 (Function.update z (2 : Fin 8) t)) (v19047 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v16 v4 (v133 z) (v133 z)
    (drv16_2 z hz) (drv4_2 z hz)

theorem drv112_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v112 (Function.update z (3 : Fin 8) t)) (v19047 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v16 v4 (v133 z) (v133 z)
    (drv16_3 z hz) (drv4_3 z hz)

theorem drv112_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v112 (Function.update z (4 : Fin 8) t)) (v19048 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v16 v4 (v133 z) (v10 z)
    (drv16_4 z hz) (drv4_4 z hz)

theorem drv113_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v113 (Function.update z (0 : Fin 8) t)) (v19051 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v106 v71 (v19011 z) (v213 z)
    (drv106_0 z hz) (drv71_0 z hz)

theorem drv113_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v113 (Function.update z (1 : Fin 8) t)) (v19053 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v106 v71 (v19013 z) (v213 z)
    (drv106_1 z hz) (drv71_1 z hz)

theorem drv113_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v113 (Function.update z (2 : Fin 8) t)) (v19055 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v106 v71 (v19015 z) (v213 z)
    (drv106_2 z hz) (drv71_2 z hz)

theorem drv113_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v113 (Function.update z (3 : Fin 8) t)) (v19057 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v106 v71 (v19015 z) (v358 z)
    (drv106_3 z hz) (drv71_3 z hz)

theorem drv113_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v113 (Function.update z (4 : Fin 8) t)) (v19059 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v106 v71 (v19015 z) (v383 z)
    (drv106_4 z hz) (drv71_4 z hz)

theorem drv114_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v114 (Function.update z (0 : Fin 8) t)) (v19062 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v12 v106 (v133 z) (v19011 z)
    (drv12_0 z hz) (drv106_0 z hz)

theorem drv114_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v114 (Function.update z (1 : Fin 8) t)) (v19064 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v12 v106 (v133 z) (v19013 z)
    (drv12_1 z hz) (drv106_1 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v106 v112 v114 v115 v116 v117 v118 v12 v133 v19015 v19047 v19048 v19062 v19064 v19066 v19069 v19071 v19073 v19075 v19077 v19078 v19079 v19080 v19081 v19082 v19085 v19087 v19089 v19091 v19094 v19095 v19096 v19097 v19098 v19099 v393 v442 v453 v78)

theorem drv114_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v114 (Function.update z (2 : Fin 8) t)) (v19066 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v12 v106 (v133 z) (v19015 z)
    (drv12_2 z hz) (drv106_2 z hz)

theorem drv114_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v114 (Function.update z (3 : Fin 8) t)) (v19066 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v12 v106 (v133 z) (v19015 z)
    (drv12_3 z hz) (drv106_3 z hz)

theorem drv114_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v114 (Function.update z (4 : Fin 8) t)) (v19066 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v12 v106 (v133 z) (v19015 z)
    (drv12_4 z hz) (drv106_4 z hz)

theorem drv115_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v115 (Function.update z (0 : Fin 8) t)) (v19069 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v114 v78 (v19062 z) (v393 z)
    (drv114_0 z hz) (drv78_0 z hz)

theorem drv115_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v115 (Function.update z (1 : Fin 8) t)) (v19071 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v114 v78 (v19064 z) (v393 z)
    (drv114_1 z hz) (drv78_1 z hz)

theorem drv115_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v115 (Function.update z (2 : Fin 8) t)) (v19073 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v114 v78 (v19066 z) (v393 z)
    (drv114_2 z hz) (drv78_2 z hz)

theorem drv115_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v115 (Function.update z (3 : Fin 8) t)) (v19075 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v114 v78 (v19066 z) (v442 z)
    (drv114_3 z hz) (drv78_3 z hz)

theorem drv115_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v115 (Function.update z (4 : Fin 8) t)) (v19077 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v114 v78 (v19066 z) (v453 z)
    (drv114_4 z hz) (drv78_4 z hz)

theorem drv116_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v116 (Function.update z (0 : Fin 8) t)) (v19078 z) (z 0) :=
  (drv113_0 z hz).add (drv115_0 z hz)

theorem drv116_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v116 (Function.update z (1 : Fin 8) t)) (v19079 z) (z 1) :=
  (drv113_1 z hz).add (drv115_1 z hz)

theorem drv116_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v116 (Function.update z (2 : Fin 8) t)) (v19080 z) (z 2) :=
  (drv113_2 z hz).add (drv115_2 z hz)

theorem drv116_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v116 (Function.update z (3 : Fin 8) t)) (v19081 z) (z 3) :=
  (drv113_3 z hz).add (drv115_3 z hz)

theorem drv116_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v116 (Function.update z (4 : Fin 8) t)) (v19082 z) (z 4) :=
  (drv113_4 z hz).add (drv115_4 z hz)

theorem drv117_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v117 (Function.update z (0 : Fin 8) t)) (v19085 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v112 v116 (v19047 z) (v19078 z)
    (drv112_0 z hz) (drv116_0 z hz)

theorem drv117_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v117 (Function.update z (1 : Fin 8) t)) (v19087 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v112 v116 (v19047 z) (v19079 z)
    (drv112_1 z hz) (drv116_1 z hz)

theorem drv117_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v117 (Function.update z (2 : Fin 8) t)) (v19089 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v112 v116 (v19047 z) (v19080 z)
    (drv112_2 z hz) (drv116_2 z hz)

theorem drv117_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v117 (Function.update z (3 : Fin 8) t)) (v19091 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v112 v116 (v19047 z) (v19081 z)
    (drv112_3 z hz) (drv116_3 z hz)

theorem drv117_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v117 (Function.update z (4 : Fin 8) t)) (v19094 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v112 v116 (v19048 z) (v19082 z)
    (drv112_4 z hz) (drv116_4 z hz)

theorem drv118_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v118 (Function.update z (0 : Fin 8) t)) (v19095 z) (z 0) :=
  (drv111_0 z hz).add (drv117_0 z hz)

theorem drv118_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v118 (Function.update z (1 : Fin 8) t)) (v19096 z) (z 1) :=
  (drv111_1 z hz).add (drv117_1 z hz)

theorem drv118_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v118 (Function.update z (2 : Fin 8) t)) (v19097 z) (z 2) :=
  (drv111_2 z hz).add (drv117_2 z hz)

theorem drv118_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v118 (Function.update z (3 : Fin 8) t)) (v19098 z) (z 3) :=
  (drv111_3 z hz).add (drv117_3 z hz)

theorem drv118_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v118 (Function.update z (4 : Fin 8) t)) (v19099 z) (z 4) :=
  (drv111_4 z hz).add (drv117_4 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v10 v118 v119 v120 v121 v122 v123 v133 v19095 v19096 v19097 v19098 v19099 v19102 v19104 v19106 v19109 v19112 v206 v270 v312 v332 v352 v377 v4 v513 v516 v517 v518 v519 v521 v522 v523 v524 v526 v527 v528 v529 v531 v533 v534 v59 v66)

theorem drv119_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v119 (Function.update z (0 : Fin 8) t)) (v19102 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v66 v118 (v206 z) (v19095 z)
    (drv66_0 z hz) (drv118_0 z hz)

theorem drv119_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v119 (Function.update z (1 : Fin 8) t)) (v19104 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v66 v118 (v206 z) (v19096 z)
    (drv66_1 z hz) (drv118_1 z hz)

theorem drv119_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v119 (Function.update z (2 : Fin 8) t)) (v19106 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v66 v118 (v206 z) (v19097 z)
    (drv66_2 z hz) (drv118_2 z hz)

theorem drv119_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v119 (Function.update z (3 : Fin 8) t)) (v19109 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v66 v118 (v352 z) (v19098 z)
    (drv66_3 z hz) (drv118_3 z hz)

theorem drv119_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v119 (Function.update z (4 : Fin 8) t)) (v19112 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v66 v118 (v377 z) (v19099 z)
    (drv66_4 z hz) (drv118_4 z hz)

theorem drv120_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v120 (Function.update z (0 : Fin 8) t)) (v513 z) (z 0) :=
  (drv61_0 z hz).add (drv85_0 z hz)

theorem drv120_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v120 (Function.update z (1 : Fin 8) t)) (v519 z) (z 1) :=
  (drv61_1 z hz).add (drv85_1 z hz)

theorem drv120_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v120 (Function.update z (2 : Fin 8) t)) (v524 z) (z 2) :=
  (drv61_2 z hz).add (drv85_2 z hz)

theorem drv120_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v120 (Function.update z (3 : Fin 8) t)) (v529 z) (z 3) :=
  (drv61_3 z hz).add (drv85_3 z hz)

theorem drv120_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v120 (Function.update z (4 : Fin 8) t)) (v531 z) (z 4) :=
  (drv61_4 z hz).add (drv85_4 z hz)

theorem drv121_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v121 (Function.update z (0 : Fin 8) t)) (v516 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v4 v59 (v133 z) (v270 z)
    (drv4_0 z hz) (drv59_0 z hz)

theorem drv121_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v121 (Function.update z (1 : Fin 8) t)) (v521 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v4 v59 (v133 z) (v312 z)
    (drv4_1 z hz) (drv59_1 z hz)

theorem drv121_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v121 (Function.update z (2 : Fin 8) t)) (v526 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v4 v59 (v133 z) (v332 z)
    (drv4_2 z hz) (drv59_2 z hz)

theorem drv121_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v121 (Function.update z (3 : Fin 8) t)) (v521 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v4 v59 (v133 z) (v312 z)
    (drv4_3 z hz) (drv59_3 z hz)

theorem drv121_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v121 (Function.update z (4 : Fin 8) t)) (v533 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v4 v59 (v10 z) (v312 z)
    (drv4_4 z hz) (drv59_4 z hz)

theorem drv122_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v122 (Function.update z (0 : Fin 8) t)) (v517 z) (z 0) :=
  (drv121_0 z hz).neg

theorem drv122_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v122 (Function.update z (1 : Fin 8) t)) (v522 z) (z 1) :=
  (drv121_1 z hz).neg

theorem drv122_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v122 (Function.update z (2 : Fin 8) t)) (v527 z) (z 2) :=
  (drv121_2 z hz).neg

theorem drv122_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v122 (Function.update z (3 : Fin 8) t)) (v522 z) (z 3) :=
  (drv121_3 z hz).neg

theorem drv122_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v122 (Function.update z (4 : Fin 8) t)) (v534 z) (z 4) :=
  (drv121_4 z hz).neg

theorem drv123_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v123 (Function.update z (0 : Fin 8) t)) (v518 z) (z 0) :=
  (drv120_0 z hz).add (drv122_0 z hz)

theorem drv123_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v123 (Function.update z (1 : Fin 8) t)) (v523 z) (z 1) :=
  (drv120_1 z hz).add (drv122_1 z hz)

theorem drv123_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v123 (Function.update z (2 : Fin 8) t)) (v528 z) (z 2) :=
  (drv120_2 z hz).add (drv122_2 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v10 v123 v124 v125 v126 v127 v128 v133 v398 v4 v429 v530 v535 v536 v539 v540 v541 v542 v543 v544 v546 v547 v548 v549 v550 v551 v553 v554 v555 v556 v58)

theorem drv123_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v123 (Function.update z (3 : Fin 8) t)) (v530 z) (z 3) :=
  (drv120_3 z hz).add (drv122_3 z hz)

theorem drv123_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v123 (Function.update z (4 : Fin 8) t)) (v535 z) (z 4) :=
  (drv120_4 z hz).add (drv122_4 z hz)

theorem drv124_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v124 (Function.update z (0 : Fin 8) t)) (v536 z) (z 0) :=
  (drv62_0 z hz).add (drv86_0 z hz)

theorem drv124_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v124 (Function.update z (1 : Fin 8) t)) (v542 z) (z 1) :=
  (drv62_1 z hz).add (drv86_1 z hz)

theorem drv124_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v124 (Function.update z (2 : Fin 8) t)) (v544 z) (z 2) :=
  (drv62_2 z hz).add (drv86_2 z hz)

theorem drv124_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v124 (Function.update z (3 : Fin 8) t)) (v549 z) (z 3) :=
  (drv62_3 z hz).add (drv86_3 z hz)

theorem drv124_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v124 (Function.update z (4 : Fin 8) t)) (v551 z) (z 4) :=
  (drv62_4 z hz).add (drv86_4 z hz)

theorem drv125_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v125 (Function.update z (0 : Fin 8) t)) (v539 z) (z 0) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 0 v4 v58 (v133 z) (v398 z)
    (drv4_0 z hz) (drv58_0 z hz)

theorem drv125_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v125 (Function.update z (1 : Fin 8) t)) (v539 z) (z 1) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 1 v4 v58 (v133 z) (v398 z)
    (drv4_1 z hz) (drv58_1 z hz)

theorem drv125_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v125 (Function.update z (2 : Fin 8) t)) (v546 z) (z 2) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 2 v4 v58 (v133 z) (v429 z)
    (drv4_2 z hz) (drv58_2 z hz)

theorem drv125_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v125 (Function.update z (3 : Fin 8) t)) (v539 z) (z 3) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 3 v4 v58 (v133 z) (v398 z)
    (drv4_3 z hz) (drv58_3 z hz)

theorem drv125_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v125 (Function.update z (4 : Fin 8) t)) (v553 z) (z 4) :=
  Root.CircuitDerivatives.Circuit.update_mul_at z 4 v4 v58 (v10 z) (v398 z)
    (drv4_4 z hz) (drv58_4 z hz)

theorem drv126_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v126 (Function.update z (0 : Fin 8) t)) (v540 z) (z 0) :=
  (drv125_0 z hz).neg

theorem drv126_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v126 (Function.update z (1 : Fin 8) t)) (v540 z) (z 1) :=
  (drv125_1 z hz).neg

theorem drv126_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v126 (Function.update z (2 : Fin 8) t)) (v547 z) (z 2) :=
  (drv125_2 z hz).neg

theorem drv126_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v126 (Function.update z (3 : Fin 8) t)) (v540 z) (z 3) :=
  (drv125_3 z hz).neg

theorem drv126_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v126 (Function.update z (4 : Fin 8) t)) (v554 z) (z 4) :=
  (drv125_4 z hz).neg

theorem drv127_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v127 (Function.update z (0 : Fin 8) t)) (v541 z) (z 0) :=
  (drv124_0 z hz).add (drv126_0 z hz)

theorem drv127_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v127 (Function.update z (1 : Fin 8) t)) (v543 z) (z 1) :=
  (drv124_1 z hz).add (drv126_1 z hz)

theorem drv127_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v127 (Function.update z (2 : Fin 8) t)) (v548 z) (z 2) :=
  (drv124_2 z hz).add (drv126_2 z hz)

theorem drv127_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v127 (Function.update z (3 : Fin 8) t)) (v550 z) (z 3) :=
  (drv124_3 z hz).add (drv126_3 z hz)

theorem drv127_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v127 (Function.update z (4 : Fin 8) t)) (v555 z) (z 4) :=
  (drv124_4 z hz).add (drv126_4 z hz)

theorem drv128_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v128 (Function.update z (0 : Fin 8) t)) (v556 z) (z 0) :=
  (drv83_0 z hz).add (drv4_0 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end
