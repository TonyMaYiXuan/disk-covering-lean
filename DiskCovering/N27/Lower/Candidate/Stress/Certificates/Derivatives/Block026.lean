module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block025

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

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
  Root.Circuit.update_mul_at z 0 v4 v58 (v133 z) (v398 z)
    (drv4_0 z hz) (drv58_0 z hz)

theorem drv125_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v125 (Function.update z (1 : Fin 8) t)) (v539 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v4 v58 (v133 z) (v398 z)
    (drv4_1 z hz) (drv58_1 z hz)

theorem drv125_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v125 (Function.update z (2 : Fin 8) t)) (v546 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v4 v58 (v133 z) (v429 z)
    (drv4_2 z hz) (drv58_2 z hz)

theorem drv125_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v125 (Function.update z (3 : Fin 8) t)) (v539 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v4 v58 (v133 z) (v398 z)
    (drv4_3 z hz) (drv58_3 z hz)

theorem drv125_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v125 (Function.update z (4 : Fin 8) t)) (v553 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v4 v58 (v10 z) (v398 z)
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

end DiskCovering.N27.Upper.StressChart.Circuit
