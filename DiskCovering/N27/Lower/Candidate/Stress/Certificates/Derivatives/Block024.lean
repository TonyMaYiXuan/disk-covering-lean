module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block023

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv114_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v114 (Function.update z (2 : Fin 8) t)) (v19066 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v12 v106 (v133 z) (v19015 z)
    (drv12_2 z hz) (drv106_2 z hz)

theorem drv114_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v114 (Function.update z (3 : Fin 8) t)) (v19066 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v12 v106 (v133 z) (v19015 z)
    (drv12_3 z hz) (drv106_3 z hz)

theorem drv114_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v114 (Function.update z (4 : Fin 8) t)) (v19066 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v12 v106 (v133 z) (v19015 z)
    (drv12_4 z hz) (drv106_4 z hz)

theorem drv115_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v115 (Function.update z (0 : Fin 8) t)) (v19069 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v114 v78 (v19062 z) (v393 z)
    (drv114_0 z hz) (drv78_0 z hz)

theorem drv115_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v115 (Function.update z (1 : Fin 8) t)) (v19071 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v114 v78 (v19064 z) (v393 z)
    (drv114_1 z hz) (drv78_1 z hz)

theorem drv115_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v115 (Function.update z (2 : Fin 8) t)) (v19073 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v114 v78 (v19066 z) (v393 z)
    (drv114_2 z hz) (drv78_2 z hz)

theorem drv115_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v115 (Function.update z (3 : Fin 8) t)) (v19075 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v114 v78 (v19066 z) (v442 z)
    (drv114_3 z hz) (drv78_3 z hz)

theorem drv115_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v115 (Function.update z (4 : Fin 8) t)) (v19077 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v114 v78 (v19066 z) (v453 z)
    (drv114_4 z hz) (drv78_4 z hz)

theorem drv116_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v116 (Function.update z (0 : Fin 8) t)) (v19078 z) (z 0) :=
  (drv113_0 z hz).add (drv115_0 z hz)

theorem drv116_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v116 (Function.update z (1 : Fin 8) t)) (v19079 z) (z 1) :=
  (drv113_1 z hz).add (drv115_1 z hz)

theorem drv116_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v116 (Function.update z (2 : Fin 8) t)) (v19080 z) (z 2) :=
  (drv113_2 z hz).add (drv115_2 z hz)

theorem drv116_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v116 (Function.update z (3 : Fin 8) t)) (v19081 z) (z 3) :=
  (drv113_3 z hz).add (drv115_3 z hz)

theorem drv116_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v116 (Function.update z (4 : Fin 8) t)) (v19082 z) (z 4) :=
  (drv113_4 z hz).add (drv115_4 z hz)

theorem drv117_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v117 (Function.update z (0 : Fin 8) t)) (v19085 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v112 v116 (v19047 z) (v19078 z)
    (drv112_0 z hz) (drv116_0 z hz)

theorem drv117_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v117 (Function.update z (1 : Fin 8) t)) (v19087 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v112 v116 (v19047 z) (v19079 z)
    (drv112_1 z hz) (drv116_1 z hz)

theorem drv117_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v117 (Function.update z (2 : Fin 8) t)) (v19089 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v112 v116 (v19047 z) (v19080 z)
    (drv112_2 z hz) (drv116_2 z hz)

theorem drv117_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v117 (Function.update z (3 : Fin 8) t)) (v19091 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v112 v116 (v19047 z) (v19081 z)
    (drv112_3 z hz) (drv116_3 z hz)

theorem drv117_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v117 (Function.update z (4 : Fin 8) t)) (v19094 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v112 v116 (v19048 z) (v19082 z)
    (drv112_4 z hz) (drv116_4 z hz)

theorem drv118_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v118 (Function.update z (0 : Fin 8) t)) (v19095 z) (z 0) :=
  (drv111_0 z hz).add (drv117_0 z hz)

theorem drv118_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v118 (Function.update z (1 : Fin 8) t)) (v19096 z) (z 1) :=
  (drv111_1 z hz).add (drv117_1 z hz)

theorem drv118_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v118 (Function.update z (2 : Fin 8) t)) (v19097 z) (z 2) :=
  (drv111_2 z hz).add (drv117_2 z hz)

theorem drv118_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v118 (Function.update z (3 : Fin 8) t)) (v19098 z) (z 3) :=
  (drv111_3 z hz).add (drv117_3 z hz)

theorem drv118_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v118 (Function.update z (4 : Fin 8) t)) (v19099 z) (z 4) :=
  (drv111_4 z hz).add (drv117_4 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
