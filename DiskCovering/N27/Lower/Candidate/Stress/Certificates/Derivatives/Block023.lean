module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block022

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv109_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v109 (Function.update z (3 : Fin 8) t)) (v19033 z) (z 3) :=
  (drv108_3 z hz).add (drv31_3 z hz)

theorem drv109_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v109 (Function.update z (4 : Fin 8) t)) (v19033 z) (z 4) :=
  (drv108_4 z hz).add (drv31_4 z hz)

theorem drv110_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v110 (Function.update z (0 : Fin 8) t)) (v19036 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v107 v109 (v19018 z) (v19031 z)
    (drv107_0 z hz) (drv109_0 z hz)

theorem drv110_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v110 (Function.update z (1 : Fin 8) t)) (v19038 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v107 v109 (v19018 z) (v19032 z)
    (drv107_1 z hz) (drv109_1 z hz)

theorem drv110_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v110 (Function.update z (2 : Fin 8) t)) (v19040 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v107 v109 (v19018 z) (v19033 z)
    (drv107_2 z hz) (drv109_2 z hz)

theorem drv110_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v110 (Function.update z (3 : Fin 8) t)) (v19040 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v107 v109 (v19018 z) (v19033 z)
    (drv107_3 z hz) (drv109_3 z hz)

theorem drv110_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v110 (Function.update z (4 : Fin 8) t)) (v19042 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v107 v109 (v19021 z) (v19033 z)
    (drv107_4 z hz) (drv109_4 z hz)

theorem drv111_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v111 (Function.update z (0 : Fin 8) t)) (v19043 z) (z 0) :=
  (drv10_0 z hz).add (drv110_0 z hz)

theorem drv111_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v111 (Function.update z (1 : Fin 8) t)) (v19044 z) (z 1) :=
  (drv10_1 z hz).add (drv110_1 z hz)

theorem drv111_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v111 (Function.update z (2 : Fin 8) t)) (v19045 z) (z 2) :=
  (drv10_2 z hz).add (drv110_2 z hz)

theorem drv111_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v111 (Function.update z (3 : Fin 8) t)) (v19045 z) (z 3) :=
  (drv10_3 z hz).add (drv110_3 z hz)

theorem drv111_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v111 (Function.update z (4 : Fin 8) t)) (v19046 z) (z 4) :=
  (drv10_4 z hz).add (drv110_4 z hz)

theorem drv112_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v112 (Function.update z (0 : Fin 8) t)) (v19047 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v16 v4 (v133 z) (v133 z)
    (drv16_0 z hz) (drv4_0 z hz)

theorem drv112_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v112 (Function.update z (1 : Fin 8) t)) (v19047 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v16 v4 (v133 z) (v133 z)
    (drv16_1 z hz) (drv4_1 z hz)

theorem drv112_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v112 (Function.update z (2 : Fin 8) t)) (v19047 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v16 v4 (v133 z) (v133 z)
    (drv16_2 z hz) (drv4_2 z hz)

theorem drv112_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v112 (Function.update z (3 : Fin 8) t)) (v19047 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v16 v4 (v133 z) (v133 z)
    (drv16_3 z hz) (drv4_3 z hz)

theorem drv112_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v112 (Function.update z (4 : Fin 8) t)) (v19048 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v16 v4 (v133 z) (v10 z)
    (drv16_4 z hz) (drv4_4 z hz)

theorem drv113_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v113 (Function.update z (0 : Fin 8) t)) (v19051 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v106 v71 (v19011 z) (v213 z)
    (drv106_0 z hz) (drv71_0 z hz)

theorem drv113_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v113 (Function.update z (1 : Fin 8) t)) (v19053 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v106 v71 (v19013 z) (v213 z)
    (drv106_1 z hz) (drv71_1 z hz)

theorem drv113_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v113 (Function.update z (2 : Fin 8) t)) (v19055 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v106 v71 (v19015 z) (v213 z)
    (drv106_2 z hz) (drv71_2 z hz)

theorem drv113_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v113 (Function.update z (3 : Fin 8) t)) (v19057 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v106 v71 (v19015 z) (v358 z)
    (drv106_3 z hz) (drv71_3 z hz)

theorem drv113_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v113 (Function.update z (4 : Fin 8) t)) (v19059 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v106 v71 (v19015 z) (v383 z)
    (drv106_4 z hz) (drv71_4 z hz)

theorem drv114_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v114 (Function.update z (0 : Fin 8) t)) (v19062 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v12 v106 (v133 z) (v19011 z)
    (drv12_0 z hz) (drv106_0 z hz)

theorem drv114_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v114 (Function.update z (1 : Fin 8) t)) (v19064 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v12 v106 (v133 z) (v19013 z)
    (drv12_1 z hz) (drv106_1 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
