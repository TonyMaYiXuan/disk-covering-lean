module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block007

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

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
  Root.Circuit.update_mul_at z 0 v12 v3 (v133 z) (v133 z)
    (drv12_0 z hz) (drv3_0 z hz)

theorem drv41_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v41 (Function.update z (1 : Fin 8) t)) (v137 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v12 v3 (v133 z) (v133 z)
    (drv12_1 z hz) (drv3_1 z hz)

theorem drv41_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v41 (Function.update z (2 : Fin 8) t)) (v137 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v12 v3 (v133 z) (v133 z)
    (drv12_2 z hz) (drv3_2 z hz)

theorem drv41_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v41 (Function.update z (3 : Fin 8) t)) (v154 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v12 v3 (v133 z) (v10 z)
    (drv12_3 z hz) (drv3_3 z hz)

theorem drv41_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v41 (Function.update z (4 : Fin 8) t)) (v137 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v12 v3 (v133 z) (v133 z)
    (drv12_4 z hz) (drv3_4 z hz)

theorem drv42_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v42 (Function.update z (0 : Fin 8) t)) (v140 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v41 v3 (v137 z) (v133 z)
    (drv41_0 z hz) (drv3_0 z hz)

theorem drv42_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v42 (Function.update z (1 : Fin 8) t)) (v140 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v41 v3 (v137 z) (v133 z)
    (drv41_1 z hz) (drv3_1 z hz)

theorem drv42_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v42 (Function.update z (2 : Fin 8) t)) (v140 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v41 v3 (v137 z) (v133 z)
    (drv41_2 z hz) (drv3_2 z hz)

theorem drv42_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v42 (Function.update z (3 : Fin 8) t)) (v157 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v41 v3 (v154 z) (v10 z)
    (drv41_3 z hz) (drv3_3 z hz)

theorem drv42_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v42 (Function.update z (4 : Fin 8) t)) (v140 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v41 v3 (v137 z) (v133 z)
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

end DiskCovering.N27.Upper.StressChart.Circuit
