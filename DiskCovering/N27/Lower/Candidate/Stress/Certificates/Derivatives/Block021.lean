module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block020

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv100_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v100 (Function.update z (2 : Fin 8) t)) (v651 z) (z 2) :=
  (drv98_2 z hz).add (drv99_2 z hz)

theorem drv100_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v100 (Function.update z (3 : Fin 8) t)) (v680 z) (z 3) :=
  (drv98_3 z hz).add (drv99_3 z hz)

theorem drv100_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v100 (Function.update z (4 : Fin 8) t)) (v709 z) (z 4) :=
  (drv98_4 z hz).add (drv99_4 z hz)

theorem drv101_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v101 (Function.update z (0 : Fin 8) t)) (v712 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v97 v82 (v594 z) (v412 z)
    (drv97_0 z hz) (drv82_0 z hz)

theorem drv101_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v101 (Function.update z (1 : Fin 8) t)) (v717 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v97 v82 (v621 z) (v425 z)
    (drv97_1 z hz) (drv82_1 z hz)

theorem drv101_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v101 (Function.update z (2 : Fin 8) t)) (v721 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v97 v82 (v647 z) (v435 z)
    (drv97_2 z hz) (drv82_2 z hz)

theorem drv101_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v101 (Function.update z (3 : Fin 8) t)) (v725 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v97 v82 (v675 z) (v446 z)
    (drv97_3 z hz) (drv82_3 z hz)

theorem drv101_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v101 (Function.update z (4 : Fin 8) t)) (v730 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v97 v82 (v704 z) (v456 z)
    (drv97_4 z hz) (drv82_4 z hz)

theorem drv102_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v102 (Function.update z (0 : Fin 8) t)) (v713 z) (z 0) :=
  (drv78_0 z hz).neg

theorem drv102_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v102 (Function.update z (1 : Fin 8) t)) (v713 z) (z 1) :=
  (drv78_1 z hz).neg

theorem drv102_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v102 (Function.update z (2 : Fin 8) t)) (v713 z) (z 2) :=
  (drv78_2 z hz).neg

theorem drv102_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v102 (Function.update z (3 : Fin 8) t)) (v726 z) (z 3) :=
  (drv78_3 z hz).neg

theorem drv102_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v102 (Function.update z (4 : Fin 8) t)) (v731 z) (z 4) :=
  (drv78_4 z hz).neg

theorem drv103_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v103 (Function.update z (0 : Fin 8) t)) (v714 z) (z 0) :=
  (drv101_0 z hz).add (drv102_0 z hz)

theorem drv103_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v103 (Function.update z (1 : Fin 8) t)) (v718 z) (z 1) :=
  (drv101_1 z hz).add (drv102_1 z hz)

theorem drv103_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v103 (Function.update z (2 : Fin 8) t)) (v722 z) (z 2) :=
  (drv101_2 z hz).add (drv102_2 z hz)

theorem drv103_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v103 (Function.update z (3 : Fin 8) t)) (v727 z) (z 3) :=
  (drv101_3 z hz).add (drv102_3 z hz)

theorem drv103_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v103 (Function.update z (4 : Fin 8) t)) (v732 z) (z 4) :=
  (drv101_4 z hz).add (drv102_4 z hz)

theorem drv104_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v104 (Function.update z (0 : Fin 8) t)) (v18995 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v66 v95 (v206 z) (v589 z)
    (drv66_0 z hz) (drv95_0 z hz)

theorem drv104_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v104 (Function.update z (1 : Fin 8) t)) (v18997 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v66 v95 (v206 z) (v616 z)
    (drv66_1 z hz) (drv95_1 z hz)

theorem drv104_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v104 (Function.update z (2 : Fin 8) t)) (v18999 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v66 v95 (v206 z) (v642 z)
    (drv66_2 z hz) (drv95_2 z hz)

theorem drv104_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v104 (Function.update z (3 : Fin 8) t)) (v19002 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v66 v95 (v352 z) (v670 z)
    (drv66_3 z hz) (drv95_3 z hz)

theorem drv104_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v104 (Function.update z (4 : Fin 8) t)) (v19005 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v66 v95 (v377 z) (v699 z)
    (drv66_4 z hz) (drv95_4 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
