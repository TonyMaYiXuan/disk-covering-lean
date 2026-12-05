module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block009

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv49_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v49 (Function.update z (2 : Fin 8) t)) (v178 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v48 v46 (v175 z) (v147 z)
    (drv48_2 z hz) (drv46_2 z hz)

theorem drv49_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v49 (Function.update z (3 : Fin 8) t)) (v185 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v48 v46 (v182 z) (v164 z)
    (drv48_3 z hz) (drv46_3 z hz)

theorem drv49_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v49 (Function.update z (4 : Fin 8) t)) (v178 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v48 v46 (v175 z) (v147 z)
    (drv48_4 z hz) (drv46_4 z hz)

theorem drv50_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v50 (Function.update z (0 : Fin 8) t)) (v257 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v12 v2 (v133 z) (v133 z)
    (drv12_0 z hz) (drv2_0 z hz)

theorem drv50_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v50 (Function.update z (1 : Fin 8) t)) (v257 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v12 v2 (v133 z) (v133 z)
    (drv12_1 z hz) (drv2_1 z hz)

theorem drv50_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v50 (Function.update z (2 : Fin 8) t)) (v319 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v12 v2 (v133 z) (v10 z)
    (drv12_2 z hz) (drv2_2 z hz)

theorem drv50_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v50 (Function.update z (3 : Fin 8) t)) (v257 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v12 v2 (v133 z) (v133 z)
    (drv12_3 z hz) (drv2_3 z hz)

theorem drv50_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v50 (Function.update z (4 : Fin 8) t)) (v257 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v12 v2 (v133 z) (v133 z)
    (drv12_4 z hz) (drv2_4 z hz)

theorem drv51_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v51 (Function.update z (0 : Fin 8) t)) (v260 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v50 v2 (v257 z) (v133 z)
    (drv50_0 z hz) (drv2_0 z hz)

theorem drv51_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v51 (Function.update z (1 : Fin 8) t)) (v260 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v50 v2 (v257 z) (v133 z)
    (drv50_1 z hz) (drv2_1 z hz)

theorem drv51_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v51 (Function.update z (2 : Fin 8) t)) (v322 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v50 v2 (v319 z) (v10 z)
    (drv50_2 z hz) (drv2_2 z hz)

theorem drv51_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v51 (Function.update z (3 : Fin 8) t)) (v260 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v50 v2 (v257 z) (v133 z)
    (drv50_3 z hz) (drv2_3 z hz)

theorem drv51_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v51 (Function.update z (4 : Fin 8) t)) (v260 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v50 v2 (v257 z) (v133 z)
    (drv50_4 z hz) (drv2_4 z hz)

theorem drv52_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v52 (Function.update z (0 : Fin 8) t)) (v261 z) (z 0) :=
  (drv51_0 z hz).neg

theorem drv52_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v52 (Function.update z (1 : Fin 8) t)) (v261 z) (z 1) :=
  (drv51_1 z hz).neg

theorem drv52_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v52 (Function.update z (2 : Fin 8) t)) (v323 z) (z 2) :=
  (drv51_2 z hz).neg

theorem drv52_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v52 (Function.update z (3 : Fin 8) t)) (v261 z) (z 3) :=
  (drv51_3 z hz).neg

theorem drv52_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v52 (Function.update z (4 : Fin 8) t)) (v261 z) (z 4) :=
  (drv51_4 z hz).neg

theorem drv53_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v53 (Function.update z (0 : Fin 8) t)) (v262 z) (z 0) :=
  (drv10_0 z hz).add (drv52_0 z hz)

theorem drv53_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v53 (Function.update z (1 : Fin 8) t)) (v262 z) (z 1) :=
  (drv10_1 z hz).add (drv52_1 z hz)

theorem drv53_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v53 (Function.update z (2 : Fin 8) t)) (v324 z) (z 2) :=
  (drv10_2 z hz).add (drv52_2 z hz)

theorem drv53_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v53 (Function.update z (3 : Fin 8) t)) (v262 z) (z 3) :=
  (drv10_3 z hz).add (drv52_3 z hz)

theorem drv53_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v53 (Function.update z (4 : Fin 8) t)) (v262 z) (z 4) :=
  (drv10_4 z hz).add (drv52_4 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
