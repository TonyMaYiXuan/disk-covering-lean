module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block018

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv91_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v91 (Function.update z (1 : Fin 8) t)) (v606 z) (z 1) :=
  (drv88_1 z hz).add (drv90_1 z hz)

theorem drv91_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v91 (Function.update z (2 : Fin 8) t)) (v632 z) (z 2) :=
  (drv88_2 z hz).add (drv90_2 z hz)

theorem drv91_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v91 (Function.update z (3 : Fin 8) t)) (v660 z) (z 3) :=
  (drv88_3 z hz).add (drv90_3 z hz)

theorem drv91_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v91 (Function.update z (4 : Fin 8) t)) (v689 z) (z 4) :=
  (drv88_4 z hz).add (drv90_4 z hz)

theorem drv92_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v92 (Function.update z (0 : Fin 8) t)) (v581 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v16 v91 (v133 z) (v579 z)
    (drv16_0 z hz) (drv91_0 z hz)

theorem drv92_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v92 (Function.update z (1 : Fin 8) t)) (v608 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v16 v91 (v133 z) (v606 z)
    (drv16_1 z hz) (drv91_1 z hz)

theorem drv92_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v92 (Function.update z (2 : Fin 8) t)) (v634 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v16 v91 (v133 z) (v632 z)
    (drv16_2 z hz) (drv91_2 z hz)

theorem drv92_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v92 (Function.update z (3 : Fin 8) t)) (v662 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v16 v91 (v133 z) (v660 z)
    (drv16_3 z hz) (drv91_3 z hz)

theorem drv92_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v92 (Function.update z (4 : Fin 8) t)) (v691 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v16 v91 (v133 z) (v689 z)
    (drv16_4 z hz) (drv91_4 z hz)

theorem drv93_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v93 (Function.update z (0 : Fin 8) t)) (v585 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v77 v77 (v275 z) (v275 z)
    (drv77_0 z hz) (drv77_0 z hz)

theorem drv93_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v93 (Function.update z (1 : Fin 8) t)) (v612 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v77 v77 (v317 z) (v317 z)
    (drv77_1 z hz) (drv77_1 z hz)

theorem drv93_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v93 (Function.update z (2 : Fin 8) t)) (v638 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v77 v77 (v337 z) (v337 z)
    (drv77_2 z hz) (drv77_2 z hz)

theorem drv93_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v93 (Function.update z (3 : Fin 8) t)) (v666 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v77 v77 (v362 z) (v362 z)
    (drv77_3 z hz) (drv77_3 z hz)

theorem drv93_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v93 (Function.update z (4 : Fin 8) t)) (v695 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v77 v77 (v386 z) (v386 z)
    (drv77_4 z hz) (drv77_4 z hz)

theorem drv94_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v94 (Function.update z (0 : Fin 8) t)) (v588 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v89 v82 (v575 z) (v412 z)
    (drv89_0 z hz) (drv82_0 z hz)

theorem drv94_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v94 (Function.update z (1 : Fin 8) t)) (v615 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v89 v82 (v603 z) (v425 z)
    (drv89_1 z hz) (drv82_1 z hz)

theorem drv94_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v94 (Function.update z (2 : Fin 8) t)) (v641 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v89 v82 (v629 z) (v435 z)
    (drv89_2 z hz) (drv82_2 z hz)

theorem drv94_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v94 (Function.update z (3 : Fin 8) t)) (v669 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v89 v82 (v656 z) (v446 z)
    (drv89_3 z hz) (drv82_3 z hz)

theorem drv94_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v94 (Function.update z (4 : Fin 8) t)) (v698 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v89 v82 (v685 z) (v456 z)
    (drv89_4 z hz) (drv82_4 z hz)

theorem drv95_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v95 (Function.update z (0 : Fin 8) t)) (v589 z) (z 0) :=
  (drv93_0 z hz).add (drv94_0 z hz)

theorem drv95_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v95 (Function.update z (1 : Fin 8) t)) (v616 z) (z 1) :=
  (drv93_1 z hz).add (drv94_1 z hz)

theorem drv95_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v95 (Function.update z (2 : Fin 8) t)) (v642 z) (z 2) :=
  (drv93_2 z hz).add (drv94_2 z hz)

theorem drv95_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v95 (Function.update z (3 : Fin 8) t)) (v670 z) (z 3) :=
  (drv93_3 z hz).add (drv94_3 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
