module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Part00

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v128 v129 v130 v131 v132 v212 v31 v557 v558 v559 v560 v561 v562 v563 v564 v565 v566 v567 v568)

theorem drv128_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v128 (Function.update z (1 : Fin 8) t)) (v557 z) (z 1) :=
  (drv83_1 z hz).add (drv4_1 z hz)

theorem drv128_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v128 (Function.update z (2 : Fin 8) t)) (v558 z) (z 2) :=
  (drv83_2 z hz).add (drv4_2 z hz)

theorem drv128_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v128 (Function.update z (3 : Fin 8) t)) (v558 z) (z 3) :=
  (drv83_3 z hz).add (drv4_3 z hz)

theorem drv128_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v128 (Function.update z (4 : Fin 8) t)) (v559 z) (z 4) :=
  (drv83_4 z hz).add (drv4_4 z hz)

theorem drv129_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v129 (Function.update z (0 : Fin 8) t)) (v212 z) (z 0) :=
  (drv4_0 z hz).neg

theorem drv129_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v129 (Function.update z (1 : Fin 8) t)) (v212 z) (z 1) :=
  (drv4_1 z hz).neg

theorem drv129_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v129 (Function.update z (2 : Fin 8) t)) (v212 z) (z 2) :=
  (drv4_2 z hz).neg

theorem drv129_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v129 (Function.update z (3 : Fin 8) t)) (v212 z) (z 3) :=
  (drv4_3 z hz).neg

theorem drv129_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v129 (Function.update z (4 : Fin 8) t)) (v31 z) (z 4) :=
  (drv4_4 z hz).neg

theorem drv130_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v130 (Function.update z (0 : Fin 8) t)) (v560 z) (z 0) :=
  (drv87_0 z hz).add (drv129_0 z hz)

theorem drv130_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v130 (Function.update z (1 : Fin 8) t)) (v561 z) (z 1) :=
  (drv87_1 z hz).add (drv129_1 z hz)

theorem drv130_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v130 (Function.update z (2 : Fin 8) t)) (v561 z) (z 2) :=
  (drv87_2 z hz).add (drv129_2 z hz)

theorem drv130_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v130 (Function.update z (3 : Fin 8) t)) (v561 z) (z 3) :=
  (drv87_3 z hz).add (drv129_3 z hz)

theorem drv130_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v130 (Function.update z (4 : Fin 8) t)) (v562 z) (z 4) :=
  (drv87_4 z hz).add (drv129_4 z hz)

theorem drv131_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v131 (Function.update z (0 : Fin 8) t)) (v563 z) (z 0) :=
  (drv84_0 z hz).neg

theorem drv131_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v131 (Function.update z (1 : Fin 8) t)) (v565 z) (z 1) :=
  (drv84_1 z hz).neg

theorem drv131_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v131 (Function.update z (2 : Fin 8) t)) (v565 z) (z 2) :=
  (drv84_2 z hz).neg

theorem drv131_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v131 (Function.update z (3 : Fin 8) t)) (v565 z) (z 3) :=
  (drv84_3 z hz).neg

theorem drv131_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v131 (Function.update z (4 : Fin 8) t)) (v567 z) (z 4) :=
  (drv84_4 z hz).neg

theorem drv132_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v132 (Function.update z (0 : Fin 8) t)) (v564 z) (z 0) :=
  (drv4_0 z hz).add (drv131_0 z hz)

theorem drv132_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v132 (Function.update z (1 : Fin 8) t)) (v566 z) (z 1) :=
  (drv4_1 z hz).add (drv131_1 z hz)

theorem drv132_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v132 (Function.update z (2 : Fin 8) t)) (v566 z) (z 2) :=
  (drv4_2 z hz).add (drv131_2 z hz)

theorem drv132_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v132 (Function.update z (3 : Fin 8) t)) (v566 z) (z 3) :=
  (drv4_3 z hz).add (drv131_3 z hz)

theorem drv132_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v132 (Function.update z (4 : Fin 8) t)) (v568 z) (z 4) :=
  (drv4_4 z hz).add (drv131_4 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Upper.StressChart.Circuit
end
