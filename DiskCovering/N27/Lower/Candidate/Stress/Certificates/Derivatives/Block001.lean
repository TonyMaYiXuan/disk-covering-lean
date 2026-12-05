module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block000

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv4_3 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v4 (Function.update z (3 : Fin 8) t)) (v133 z) (z 3) :=
  by simpa only [v4, v133, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_other z 3 4 (by decide)

theorem drv4_4 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v4 (Function.update z (4 : Fin 8) t)) (v10 z) (z 4) :=
  by simpa only [v4, v10, Rat.cast_one, Rat.cast_zero] using Root.Circuit.update_input_self z 4

theorem drv8_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v8 (Function.update z (0 : Fin 8) t)) (v222 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v0 v0 (v10 z) (v10 z)
    (drv0_0 z hz) (drv0_0 z hz)

theorem drv8_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v8 (Function.update z (1 : Fin 8) t)) (v283 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v0 v0 (v133 z) (v133 z)
    (drv0_1 z hz) (drv0_1 z hz)

theorem drv8_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v8 (Function.update z (2 : Fin 8) t)) (v283 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v0 v0 (v133 z) (v133 z)
    (drv0_2 z hz) (drv0_2 z hz)

theorem drv8_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v8 (Function.update z (3 : Fin 8) t)) (v283 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v0 v0 (v133 z) (v133 z)
    (drv0_3 z hz) (drv0_3 z hz)

theorem drv8_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v8 (Function.update z (4 : Fin 8) t)) (v283 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v0 v0 (v133 z) (v133 z)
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

end DiskCovering.N27.Upper.StressChart.Circuit
