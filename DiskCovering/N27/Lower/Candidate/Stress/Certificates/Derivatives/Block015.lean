module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block014

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv72_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v72 (Function.update z (3 : Fin 8) t)) (v438 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v67 v62 (v339 z) (v187 z)
    (drv67_3 z hz) (drv62_3 z hz)

theorem drv72_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v72 (Function.update z (4 : Fin 8) t)) (v449 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v67 v62 (v364 z) (v189 z)
    (drv67_4 z hz) (drv62_4 z hz)

theorem drv73_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v73 (Function.update z (0 : Fin 8) t)) (v392 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v72 v69 (v389 z) (v209 z)
    (drv72_0 z hz) (drv69_0 z hz)

theorem drv73_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v73 (Function.update z (1 : Fin 8) t)) (v392 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v72 v69 (v389 z) (v209 z)
    (drv72_1 z hz) (drv69_1 z hz)

theorem drv73_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v73 (Function.update z (2 : Fin 8) t)) (v392 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v72 v69 (v389 z) (v209 z)
    (drv72_2 z hz) (drv69_2 z hz)

theorem drv73_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v73 (Function.update z (3 : Fin 8) t)) (v441 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v72 v69 (v438 z) (v355 z)
    (drv72_3 z hz) (drv69_3 z hz)

theorem drv73_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v73 (Function.update z (4 : Fin 8) t)) (v452 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v72 v69 (v449 z) (v380 z)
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
  Root.Circuit.update_mul_at z 0 v4 v75 (v133 z) (v272 z)
    (drv4_0 z hz) (drv75_0 z hz)

theorem drv76_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v76 (Function.update z (1 : Fin 8) t)) (v316 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v4 v75 (v133 z) (v314 z)
    (drv4_1 z hz) (drv75_1 z hz)

theorem drv76_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v76 (Function.update z (2 : Fin 8) t)) (v336 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v4 v75 (v133 z) (v334 z)
    (drv4_2 z hz) (drv75_2 z hz)

theorem drv76_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v76 (Function.update z (3 : Fin 8) t)) (v361 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v4 v75 (v133 z) (v359 z)
    (drv4_3 z hz) (drv75_3 z hz)

theorem drv76_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v76 (Function.update z (4 : Fin 8) t)) (v385 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v4 v75 (v10 z) (v359 z)
    (drv4_4 z hz) (drv75_4 z hz)

theorem drv77_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v77 (Function.update z (0 : Fin 8) t)) (v275 z) (z 0) :=
  (drv71_0 z hz).add (drv76_0 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
