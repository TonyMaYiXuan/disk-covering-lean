module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block016

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv81_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v81 (Function.update z (4 : Fin 8) t)) (v455 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v4 v80 (v10 z) (v443 z)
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
  Root.Circuit.update_mul_at z 0 v4 v40 (v133 z) (v463 z)
    (drv4_0 z hz) (drv40_0 z hz)

theorem drv83_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v83 (Function.update z (1 : Fin 8) t)) (v472 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v4 v40 (v133 z) (v470 z)
    (drv4_1 z hz) (drv40_1 z hz)

theorem drv83_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v83 (Function.update z (2 : Fin 8) t)) (v479 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v4 v40 (v133 z) (v477 z)
    (drv4_2 z hz) (drv40_2 z hz)

theorem drv83_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v83 (Function.update z (3 : Fin 8) t)) (v479 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v4 v40 (v133 z) (v477 z)
    (drv4_3 z hz) (drv40_3 z hz)

theorem drv83_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v83 (Function.update z (4 : Fin 8) t)) (v481 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v4 v40 (v10 z) (v477 z)
    (drv4_4 z hz) (drv40_4 z hz)

theorem drv84_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v84 (Function.update z (0 : Fin 8) t)) (v484 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v4 v20 (v133 z) (v229 z)
    (drv4_0 z hz) (drv20_0 z hz)

theorem drv84_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v84 (Function.update z (1 : Fin 8) t)) (v486 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v4 v20 (v133 z) (v290 z)
    (drv4_1 z hz) (drv20_1 z hz)

theorem drv84_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v84 (Function.update z (2 : Fin 8) t)) (v486 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v4 v20 (v133 z) (v290 z)
    (drv4_2 z hz) (drv20_2 z hz)

theorem drv84_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v84 (Function.update z (3 : Fin 8) t)) (v486 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v4 v20 (v133 z) (v290 z)
    (drv4_3 z hz) (drv20_3 z hz)

theorem drv84_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v84 (Function.update z (4 : Fin 8) t)) (v488 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v4 v20 (v10 z) (v290 z)
    (drv4_4 z hz) (drv20_4 z hz)

theorem drv85_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v85 (Function.update z (0 : Fin 8) t)) (v491 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v4 v30 (v133 z) (v252 z)
    (drv4_0 z hz) (drv30_0 z hz)

theorem drv85_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v85 (Function.update z (1 : Fin 8) t)) (v493 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v4 v30 (v133 z) (v308 z)
    (drv4_1 z hz) (drv30_1 z hz)

theorem drv85_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v85 (Function.update z (2 : Fin 8) t)) (v495 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v4 v30 (v133 z) (v318 z)
    (drv4_2 z hz) (drv30_2 z hz)

theorem drv85_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v85 (Function.update z (3 : Fin 8) t)) (v495 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v4 v30 (v133 z) (v318 z)
    (drv4_3 z hz) (drv30_3 z hz)

theorem drv85_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v85 (Function.update z (4 : Fin 8) t)) (v497 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v4 v30 (v10 z) (v318 z)
    (drv4_4 z hz) (drv30_4 z hz)

theorem drv86_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v86 (Function.update z (0 : Fin 8) t)) (v499 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v4 v36 (v133 z) (v407 z)
    (drv4_0 z hz) (drv36_0 z hz)

theorem drv86_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v86 (Function.update z (1 : Fin 8) t)) (v501 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v4 v36 (v133 z) (v420 z)
    (drv4_1 z hz) (drv36_1 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
