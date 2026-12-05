module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block001

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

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
  Root.Circuit.update_mul_at z 0 v12 v1 (v133 z) (v133 z)
    (drv12_0 z hz) (drv1_0 z hz)

theorem drv13_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v13 (Function.update z (1 : Fin 8) t)) (v295 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v12 v1 (v133 z) (v10 z)
    (drv12_1 z hz) (drv1_1 z hz)

theorem drv13_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v13 (Function.update z (2 : Fin 8) t)) (v239 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v12 v1 (v133 z) (v133 z)
    (drv12_2 z hz) (drv1_2 z hz)

theorem drv13_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v13 (Function.update z (3 : Fin 8) t)) (v239 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v12 v1 (v133 z) (v133 z)
    (drv12_3 z hz) (drv1_3 z hz)

theorem drv13_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v13 (Function.update z (4 : Fin 8) t)) (v239 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v12 v1 (v133 z) (v133 z)
    (drv12_4 z hz) (drv1_4 z hz)

theorem drv14_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v14 (Function.update z (0 : Fin 8) t)) (v242 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v13 v1 (v239 z) (v133 z)
    (drv13_0 z hz) (drv1_0 z hz)

theorem drv14_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v14 (Function.update z (1 : Fin 8) t)) (v298 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v13 v1 (v295 z) (v10 z)
    (drv13_1 z hz) (drv1_1 z hz)

theorem drv14_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v14 (Function.update z (2 : Fin 8) t)) (v242 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v13 v1 (v239 z) (v133 z)
    (drv13_2 z hz) (drv1_2 z hz)

theorem drv14_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v14 (Function.update z (3 : Fin 8) t)) (v242 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v13 v1 (v239 z) (v133 z)
    (drv13_3 z hz) (drv1_3 z hz)

theorem drv14_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v14 (Function.update z (4 : Fin 8) t)) (v242 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v13 v1 (v239 z) (v133 z)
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

end DiskCovering.N27.Upper.StressChart.Circuit
