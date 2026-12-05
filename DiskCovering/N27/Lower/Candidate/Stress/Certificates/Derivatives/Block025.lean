module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block024

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv119_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v119 (Function.update z (0 : Fin 8) t)) (v19102 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v66 v118 (v206 z) (v19095 z)
    (drv66_0 z hz) (drv118_0 z hz)

theorem drv119_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v119 (Function.update z (1 : Fin 8) t)) (v19104 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v66 v118 (v206 z) (v19096 z)
    (drv66_1 z hz) (drv118_1 z hz)

theorem drv119_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v119 (Function.update z (2 : Fin 8) t)) (v19106 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v66 v118 (v206 z) (v19097 z)
    (drv66_2 z hz) (drv118_2 z hz)

theorem drv119_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v119 (Function.update z (3 : Fin 8) t)) (v19109 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v66 v118 (v352 z) (v19098 z)
    (drv66_3 z hz) (drv118_3 z hz)

theorem drv119_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v119 (Function.update z (4 : Fin 8) t)) (v19112 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v66 v118 (v377 z) (v19099 z)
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
  Root.Circuit.update_mul_at z 0 v4 v59 (v133 z) (v270 z)
    (drv4_0 z hz) (drv59_0 z hz)

theorem drv121_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v121 (Function.update z (1 : Fin 8) t)) (v521 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v4 v59 (v133 z) (v312 z)
    (drv4_1 z hz) (drv59_1 z hz)

theorem drv121_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v121 (Function.update z (2 : Fin 8) t)) (v526 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v4 v59 (v133 z) (v332 z)
    (drv4_2 z hz) (drv59_2 z hz)

theorem drv121_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v121 (Function.update z (3 : Fin 8) t)) (v521 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v4 v59 (v133 z) (v312 z)
    (drv4_3 z hz) (drv59_3 z hz)

theorem drv121_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v121 (Function.update z (4 : Fin 8) t)) (v533 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v4 v59 (v10 z) (v312 z)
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

end DiskCovering.N27.Upper.StressChart.Circuit
