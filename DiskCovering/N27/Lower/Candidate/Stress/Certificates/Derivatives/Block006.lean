module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block005

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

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
  Root.Circuit.update_mul_at z 0 v32 v24 (v399 z) (v235 z)
    (drv32_0 z hz) (drv24_0 z hz)

theorem drv33_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v33 (Function.update z (1 : Fin 8) t)) (v415 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v32 v24 (v413 z) (v235 z)
    (drv32_1 z hz) (drv24_1 z hz)

theorem drv33_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v33 (Function.update z (2 : Fin 8) t)) (v415 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v32 v24 (v413 z) (v235 z)
    (drv32_2 z hz) (drv24_2 z hz)

theorem drv33_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v33 (Function.update z (3 : Fin 8) t)) (v415 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v32 v24 (v413 z) (v235 z)
    (drv32_3 z hz) (drv24_3 z hz)

theorem drv33_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v33 (Function.update z (4 : Fin 8) t)) (v415 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v32 v24 (v413 z) (v235 z)
    (drv32_4 z hz) (drv24_4 z hz)

theorem drv34_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v34 (Function.update z (0 : Fin 8) t)) (v403 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v16 v1 (v133 z) (v133 z)
    (drv16_0 z hz) (drv1_0 z hz)

theorem drv34_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v34 (Function.update z (1 : Fin 8) t)) (v416 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v16 v1 (v133 z) (v10 z)
    (drv16_1 z hz) (drv1_1 z hz)

theorem drv34_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v34 (Function.update z (2 : Fin 8) t)) (v403 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v16 v1 (v133 z) (v133 z)
    (drv16_2 z hz) (drv1_2 z hz)

theorem drv34_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v34 (Function.update z (3 : Fin 8) t)) (v403 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v16 v1 (v133 z) (v133 z)
    (drv16_3 z hz) (drv1_3 z hz)

theorem drv34_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v34 (Function.update z (4 : Fin 8) t)) (v403 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v16 v1 (v133 z) (v133 z)
    (drv16_4 z hz) (drv1_4 z hz)

theorem drv35_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v35 (Function.update z (0 : Fin 8) t)) (v406 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v34 v28 (v403 z) (v249 z)
    (drv34_0 z hz) (drv28_0 z hz)

theorem drv35_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v35 (Function.update z (1 : Fin 8) t)) (v419 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v34 v28 (v416 z) (v305 z)
    (drv34_1 z hz) (drv28_1 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
