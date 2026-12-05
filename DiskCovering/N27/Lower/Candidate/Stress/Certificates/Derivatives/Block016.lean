module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block015

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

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
  Root.Circuit.update_mul_at z 0 v4 v80 (v133 z) (v409 z)
    (drv4_0 z hz) (drv80_0 z hz)

theorem drv81_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v81 (Function.update z (1 : Fin 8) t)) (v424 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v4 v80 (v133 z) (v422 z)
    (drv4_1 z hz) (drv80_1 z hz)

theorem drv81_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v81 (Function.update z (2 : Fin 8) t)) (v434 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v4 v80 (v133 z) (v432 z)
    (drv4_2 z hz) (drv80_2 z hz)

theorem drv81_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v81 (Function.update z (3 : Fin 8) t)) (v445 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v4 v80 (v133 z) (v443 z)
    (drv4_3 z hz) (drv80_3 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
