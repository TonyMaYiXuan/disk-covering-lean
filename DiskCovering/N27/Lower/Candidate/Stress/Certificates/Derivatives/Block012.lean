module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block011

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv58_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v58 (Function.update z (3 : Fin 8) t)) (v398 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v57 v55 (v395 z) (v267 z)
    (drv57_3 z hz) (drv55_3 z hz)

theorem drv58_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v58 (Function.update z (4 : Fin 8) t)) (v398 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v57 v55 (v395 z) (v267 z)
    (drv57_4 z hz) (drv55_4 z hz)

theorem drv59_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v59 (Function.update z (0 : Fin 8) t)) (v270 z) (z 0) :=
  (drv21_0 z hz).add (drv56_0 z hz)

theorem drv59_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v59 (Function.update z (1 : Fin 8) t)) (v312 z) (z 1) :=
  (drv21_1 z hz).add (drv56_1 z hz)

theorem drv59_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v59 (Function.update z (2 : Fin 8) t)) (v332 z) (z 2) :=
  (drv21_2 z hz).add (drv56_2 z hz)

theorem drv59_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v59 (Function.update z (3 : Fin 8) t)) (v312 z) (z 3) :=
  (drv21_3 z hz).add (drv56_3 z hz)

theorem drv59_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v59 (Function.update z (4 : Fin 8) t)) (v312 z) (z 4) :=
  (drv21_4 z hz).add (drv56_4 z hz)

theorem drv60_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v60 (Function.update z (0 : Fin 8) t)) (v151 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v4 v47 (v133 z) (v149 z)
    (drv4_0 z hz) (drv47_0 z hz)

theorem drv60_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v60 (Function.update z (1 : Fin 8) t)) (v151 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v4 v47 (v133 z) (v149 z)
    (drv4_1 z hz) (drv47_1 z hz)

theorem drv60_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v60 (Function.update z (2 : Fin 8) t)) (v151 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v4 v47 (v133 z) (v149 z)
    (drv4_2 z hz) (drv47_2 z hz)

theorem drv60_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v60 (Function.update z (3 : Fin 8) t)) (v168 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v4 v47 (v133 z) (v166 z)
    (drv4_3 z hz) (drv47_3 z hz)

theorem drv60_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v60 (Function.update z (4 : Fin 8) t)) (v171 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v4 v47 (v10 z) (v149 z)
    (drv4_4 z hz) (drv47_4 z hz)

theorem drv61_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v61 (Function.update z (0 : Fin 8) t)) (v152 z) (z 0) :=
  (drv10_0 z hz).add (drv60_0 z hz)

theorem drv61_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v61 (Function.update z (1 : Fin 8) t)) (v152 z) (z 1) :=
  (drv10_1 z hz).add (drv60_1 z hz)

theorem drv61_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v61 (Function.update z (2 : Fin 8) t)) (v152 z) (z 2) :=
  (drv10_2 z hz).add (drv60_2 z hz)

theorem drv61_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v61 (Function.update z (3 : Fin 8) t)) (v169 z) (z 3) :=
  (drv10_3 z hz).add (drv60_3 z hz)

theorem drv61_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v61 (Function.update z (4 : Fin 8) t)) (v172 z) (z 4) :=
  (drv10_4 z hz).add (drv60_4 z hz)

theorem drv62_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v62 (Function.update z (0 : Fin 8) t)) (v180 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v4 v49 (v133 z) (v178 z)
    (drv4_0 z hz) (drv49_0 z hz)

theorem drv62_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v62 (Function.update z (1 : Fin 8) t)) (v180 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v4 v49 (v133 z) (v178 z)
    (drv4_1 z hz) (drv49_1 z hz)

theorem drv62_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v62 (Function.update z (2 : Fin 8) t)) (v180 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v4 v49 (v133 z) (v178 z)
    (drv4_2 z hz) (drv49_2 z hz)

theorem drv62_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v62 (Function.update z (3 : Fin 8) t)) (v187 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v4 v49 (v133 z) (v185 z)
    (drv4_3 z hz) (drv49_3 z hz)

theorem drv62_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v62 (Function.update z (4 : Fin 8) t)) (v189 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v4 v49 (v10 z) (v178 z)
    (drv4_4 z hz) (drv49_4 z hz)

theorem drv63_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v63 (Function.update z (0 : Fin 8) t)) (v199 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v61 v61 (v152 z) (v152 z)
    (drv61_0 z hz) (drv61_0 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
