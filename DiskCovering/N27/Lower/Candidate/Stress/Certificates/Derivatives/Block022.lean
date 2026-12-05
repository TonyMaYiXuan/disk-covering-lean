module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block021

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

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
  Root.Circuit.update_mul_at z 0 v105 v24 (v19006 z) (v235 z)
    (drv105_0 z hz) (drv24_0 z hz)

theorem drv106_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v106 (Function.update z (1 : Fin 8) t)) (v19013 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v105 v24 (v19007 z) (v235 z)
    (drv105_1 z hz) (drv24_1 z hz)

theorem drv106_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v106 (Function.update z (2 : Fin 8) t)) (v19015 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v105 v24 (v19008 z) (v235 z)
    (drv105_2 z hz) (drv24_2 z hz)

theorem drv106_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v106 (Function.update z (3 : Fin 8) t)) (v19015 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v105 v24 (v19008 z) (v235 z)
    (drv105_3 z hz) (drv24_3 z hz)

theorem drv106_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v106 (Function.update z (4 : Fin 8) t)) (v19015 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v105 v24 (v19008 z) (v235 z)
    (drv105_4 z hz) (drv24_4 z hz)

theorem drv107_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v107 (Function.update z (0 : Fin 8) t)) (v19018 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v4 v4 (v133 z) (v133 z)
    (drv4_0 z hz) (drv4_0 z hz)

theorem drv107_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v107 (Function.update z (1 : Fin 8) t)) (v19018 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v4 v4 (v133 z) (v133 z)
    (drv4_1 z hz) (drv4_1 z hz)

theorem drv107_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v107 (Function.update z (2 : Fin 8) t)) (v19018 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v4 v4 (v133 z) (v133 z)
    (drv4_2 z hz) (drv4_2 z hz)

theorem drv107_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v107 (Function.update z (3 : Fin 8) t)) (v19018 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v4 v4 (v133 z) (v133 z)
    (drv4_3 z hz) (drv4_3 z hz)

theorem drv107_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v107 (Function.update z (4 : Fin 8) t)) (v19021 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v4 v4 (v10 z) (v10 z)
    (drv4_4 z hz) (drv4_4 z hz)

theorem drv108_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v108 (Function.update z (0 : Fin 8) t)) (v19024 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v40 v40 (v463 z) (v463 z)
    (drv40_0 z hz) (drv40_0 z hz)

theorem drv108_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v108 (Function.update z (1 : Fin 8) t)) (v19027 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v40 v40 (v470 z) (v470 z)
    (drv40_1 z hz) (drv40_1 z hz)

theorem drv108_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v108 (Function.update z (2 : Fin 8) t)) (v19030 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v40 v40 (v477 z) (v477 z)
    (drv40_2 z hz) (drv40_2 z hz)

theorem drv108_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v108 (Function.update z (3 : Fin 8) t)) (v19030 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v40 v40 (v477 z) (v477 z)
    (drv40_3 z hz) (drv40_3 z hz)

theorem drv108_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v108 (Function.update z (4 : Fin 8) t)) (v19030 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v40 v40 (v477 z) (v477 z)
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

end DiskCovering.N27.Upper.StressChart.Circuit
