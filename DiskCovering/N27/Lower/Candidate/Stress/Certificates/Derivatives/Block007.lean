module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block006

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv35_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v35 (Function.update z (2 : Fin 8) t)) (v406 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v34 v28 (v403 z) (v249 z)
    (drv34_2 z hz) (drv28_2 z hz)

theorem drv35_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v35 (Function.update z (3 : Fin 8) t)) (v406 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v34 v28 (v403 z) (v249 z)
    (drv34_3 z hz) (drv28_3 z hz)

theorem drv35_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v35 (Function.update z (4 : Fin 8) t)) (v406 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v34 v28 (v403 z) (v249 z)
    (drv34_4 z hz) (drv28_4 z hz)

theorem drv36_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v36 (Function.update z (0 : Fin 8) t)) (v407 z) (z 0) :=
  (drv33_0 z hz).add (drv35_0 z hz)

theorem drv36_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v36 (Function.update z (1 : Fin 8) t)) (v420 z) (z 1) :=
  (drv33_1 z hz).add (drv35_1 z hz)

theorem drv36_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v36 (Function.update z (2 : Fin 8) t)) (v430 z) (z 2) :=
  (drv33_2 z hz).add (drv35_2 z hz)

theorem drv36_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v36 (Function.update z (3 : Fin 8) t)) (v430 z) (z 3) :=
  (drv33_3 z hz).add (drv35_3 z hz)

theorem drv36_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v36 (Function.update z (4 : Fin 8) t)) (v430 z) (z 4) :=
  (drv33_4 z hz).add (drv35_4 z hz)

theorem drv37_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v37 (Function.update z (0 : Fin 8) t)) (v458 z) (z 0) :=
  (drv30_0 z hz).neg

theorem drv37_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v37 (Function.update z (1 : Fin 8) t)) (v466 z) (z 1) :=
  (drv30_1 z hz).neg

theorem drv37_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v37 (Function.update z (2 : Fin 8) t)) (v473 z) (z 2) :=
  (drv30_2 z hz).neg

theorem drv37_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v37 (Function.update z (3 : Fin 8) t)) (v473 z) (z 3) :=
  (drv30_3 z hz).neg

theorem drv37_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v37 (Function.update z (4 : Fin 8) t)) (v473 z) (z 4) :=
  (drv30_4 z hz).neg

theorem drv38_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v38 (Function.update z (0 : Fin 8) t)) (v459 z) (z 0) :=
  (drv22_0 z hz).add (drv37_0 z hz)

theorem drv38_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v38 (Function.update z (1 : Fin 8) t)) (v467 z) (z 1) :=
  (drv22_1 z hz).add (drv37_1 z hz)

theorem drv38_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v38 (Function.update z (2 : Fin 8) t)) (v474 z) (z 2) :=
  (drv22_2 z hz).add (drv37_2 z hz)

theorem drv38_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v38 (Function.update z (3 : Fin 8) t)) (v474 z) (z 3) :=
  (drv22_3 z hz).add (drv37_3 z hz)

theorem drv38_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v38 (Function.update z (4 : Fin 8) t)) (v474 z) (z 4) :=
  (drv22_4 z hz).add (drv37_4 z hz)

theorem drv39_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v39 (Function.update z (0 : Fin 8) t)) (v462 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v12 v36 (v133 z) (v407 z)
    (drv12_0 z hz) (drv36_0 z hz)

theorem drv39_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v39 (Function.update z (1 : Fin 8) t)) (v469 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v12 v36 (v133 z) (v420 z)
    (drv12_1 z hz) (drv36_1 z hz)

theorem drv39_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v39 (Function.update z (2 : Fin 8) t)) (v476 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v12 v36 (v133 z) (v430 z)
    (drv12_2 z hz) (drv36_2 z hz)

theorem drv39_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v39 (Function.update z (3 : Fin 8) t)) (v476 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v12 v36 (v133 z) (v430 z)
    (drv12_3 z hz) (drv36_3 z hz)

theorem drv39_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v39 (Function.update z (4 : Fin 8) t)) (v476 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v12 v36 (v133 z) (v430 z)
    (drv12_4 z hz) (drv36_4 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
