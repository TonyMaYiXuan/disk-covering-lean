module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block012

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv63_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v63 (Function.update z (1 : Fin 8) t)) (v199 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v61 v61 (v152 z) (v152 z)
    (drv61_1 z hz) (drv61_1 z hz)

theorem drv63_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v63 (Function.update z (2 : Fin 8) t)) (v199 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v61 v61 (v152 z) (v152 z)
    (drv61_2 z hz) (drv61_2 z hz)

theorem drv63_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v63 (Function.update z (3 : Fin 8) t)) (v346 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v61 v61 (v169 z) (v169 z)
    (drv61_3 z hz) (drv61_3 z hz)

theorem drv63_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v63 (Function.update z (4 : Fin 8) t)) (v371 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v61 v61 (v172 z) (v172 z)
    (drv61_4 z hz) (drv61_4 z hz)

theorem drv64_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v64 (Function.update z (0 : Fin 8) t)) (v202 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v12 v62 (v133 z) (v180 z)
    (drv12_0 z hz) (drv62_0 z hz)

theorem drv64_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v64 (Function.update z (1 : Fin 8) t)) (v202 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v12 v62 (v133 z) (v180 z)
    (drv12_1 z hz) (drv62_1 z hz)

theorem drv64_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v64 (Function.update z (2 : Fin 8) t)) (v202 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v12 v62 (v133 z) (v180 z)
    (drv12_2 z hz) (drv62_2 z hz)

theorem drv64_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v64 (Function.update z (3 : Fin 8) t)) (v348 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v12 v62 (v133 z) (v187 z)
    (drv12_3 z hz) (drv62_3 z hz)

theorem drv64_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v64 (Function.update z (4 : Fin 8) t)) (v373 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v12 v62 (v133 z) (v189 z)
    (drv12_4 z hz) (drv62_4 z hz)

theorem drv65_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v65 (Function.update z (0 : Fin 8) t)) (v205 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v64 v62 (v202 z) (v180 z)
    (drv64_0 z hz) (drv62_0 z hz)

theorem drv65_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v65 (Function.update z (1 : Fin 8) t)) (v205 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v64 v62 (v202 z) (v180 z)
    (drv64_1 z hz) (drv62_1 z hz)

theorem drv65_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v65 (Function.update z (2 : Fin 8) t)) (v205 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v64 v62 (v202 z) (v180 z)
    (drv64_2 z hz) (drv62_2 z hz)

theorem drv65_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v65 (Function.update z (3 : Fin 8) t)) (v351 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v64 v62 (v348 z) (v187 z)
    (drv64_3 z hz) (drv62_3 z hz)

theorem drv65_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v65 (Function.update z (4 : Fin 8) t)) (v376 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v64 v62 (v373 z) (v189 z)
    (drv64_4 z hz) (drv62_4 z hz)

theorem drv66_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v66 (Function.update z (0 : Fin 8) t)) (v206 z) (z 0) :=
  (drv63_0 z hz).add (drv65_0 z hz)

theorem drv66_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v66 (Function.update z (1 : Fin 8) t)) (v206 z) (z 1) :=
  (drv63_1 z hz).add (drv65_1 z hz)

theorem drv66_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v66 (Function.update z (2 : Fin 8) t)) (v206 z) (z 2) :=
  (drv63_2 z hz).add (drv65_2 z hz)

theorem drv66_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v66 (Function.update z (3 : Fin 8) t)) (v352 z) (z 3) :=
  (drv63_3 z hz).add (drv65_3 z hz)

theorem drv66_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v66 (Function.update z (4 : Fin 8) t)) (v377 z) (z 4) :=
  (drv63_4 z hz).add (drv65_4 z hz)

theorem drv67_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v67 (Function.update z (0 : Fin 8) t)) (v192 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v16 v61 (v133 z) (v152 z)
    (drv16_0 z hz) (drv61_0 z hz)

theorem drv67_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v67 (Function.update z (1 : Fin 8) t)) (v192 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v16 v61 (v133 z) (v152 z)
    (drv16_1 z hz) (drv61_1 z hz)

theorem drv67_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v67 (Function.update z (2 : Fin 8) t)) (v192 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v16 v61 (v133 z) (v152 z)
    (drv16_2 z hz) (drv61_2 z hz)

theorem drv67_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v67 (Function.update z (3 : Fin 8) t)) (v339 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v16 v61 (v133 z) (v169 z)
    (drv16_3 z hz) (drv61_3 z hz)

theorem drv67_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v67 (Function.update z (4 : Fin 8) t)) (v364 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v16 v61 (v133 z) (v172 z)
    (drv16_4 z hz) (drv61_4 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
