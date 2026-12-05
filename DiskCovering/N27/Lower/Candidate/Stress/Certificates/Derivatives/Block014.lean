module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block013

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv68_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v68 (Function.update z (0 : Fin 8) t)) (v195 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v67 v61 (v192 z) (v152 z)
    (drv67_0 z hz) (drv61_0 z hz)

theorem drv68_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v68 (Function.update z (1 : Fin 8) t)) (v195 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v67 v61 (v192 z) (v152 z)
    (drv67_1 z hz) (drv61_1 z hz)

theorem drv68_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v68 (Function.update z (2 : Fin 8) t)) (v195 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v67 v61 (v192 z) (v152 z)
    (drv67_2 z hz) (drv61_2 z hz)

theorem drv68_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v68 (Function.update z (3 : Fin 8) t)) (v342 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v67 v61 (v339 z) (v169 z)
    (drv67_3 z hz) (drv61_3 z hz)

theorem drv68_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v68 (Function.update z (4 : Fin 8) t)) (v367 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v67 v61 (v364 z) (v172 z)
    (drv67_4 z hz) (drv61_4 z hz)

theorem drv69_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v69 (Function.update z (0 : Fin 8) t)) (v209 z) (z 0) :=
  by
    have hn : v66 (Function.update z (0 : Fin 8) (z 0)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b66).lo ∨ (b66).hi < 0) (range66 z hz)
    have h := deriv_inv_form (drv66_0 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv69_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v69 (Function.update z (1 : Fin 8) t)) (v209 z) (z 1) :=
  by
    have hn : v66 (Function.update z (1 : Fin 8) (z 1)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b66).lo ∨ (b66).hi < 0) (range66 z hz)
    have h := deriv_inv_form (drv66_1 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv69_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v69 (Function.update z (2 : Fin 8) t)) (v209 z) (z 2) :=
  by
    have hn : v66 (Function.update z (2 : Fin 8) (z 2)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b66).lo ∨ (b66).hi < 0) (range66 z hz)
    have h := deriv_inv_form (drv66_2 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv69_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v69 (Function.update z (3 : Fin 8) t)) (v355 z) (z 3) :=
  by
    have hn : v66 (Function.update z (3 : Fin 8) (z 3)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b66).lo ∨ (b66).hi < 0) (range66 z hz)
    have h := deriv_inv_form (drv66_3 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv69_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v69 (Function.update z (4 : Fin 8) t)) (v380 z) (z 4) :=
  by
    have hn : v66 (Function.update z (4 : Fin 8) (z 4)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b66).lo ∨ (b66).hi < 0) (range66 z hz)
    have h := deriv_inv_form (drv66_4 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv70_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v70 (Function.update z (0 : Fin 8) t)) (v211 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v68 v69 (v195 z) (v209 z)
    (drv68_0 z hz) (drv69_0 z hz)

theorem drv70_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v70 (Function.update z (1 : Fin 8) t)) (v211 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v68 v69 (v195 z) (v209 z)
    (drv68_1 z hz) (drv69_1 z hz)

theorem drv70_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v70 (Function.update z (2 : Fin 8) t)) (v211 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v68 v69 (v195 z) (v209 z)
    (drv68_2 z hz) (drv69_2 z hz)

theorem drv70_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v70 (Function.update z (3 : Fin 8) t)) (v357 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v68 v69 (v342 z) (v355 z)
    (drv68_3 z hz) (drv69_3 z hz)

theorem drv70_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v70 (Function.update z (4 : Fin 8) t)) (v382 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v68 v69 (v367 z) (v380 z)
    (drv68_4 z hz) (drv69_4 z hz)

theorem drv71_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v71 (Function.update z (0 : Fin 8) t)) (v213 z) (z 0) :=
  (drv70_0 z hz).add (drv31_0 z hz)

theorem drv71_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v71 (Function.update z (1 : Fin 8) t)) (v213 z) (z 1) :=
  (drv70_1 z hz).add (drv31_1 z hz)

theorem drv71_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v71 (Function.update z (2 : Fin 8) t)) (v213 z) (z 2) :=
  (drv70_2 z hz).add (drv31_2 z hz)

theorem drv71_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v71 (Function.update z (3 : Fin 8) t)) (v358 z) (z 3) :=
  (drv70_3 z hz).add (drv31_3 z hz)

theorem drv71_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v71 (Function.update z (4 : Fin 8) t)) (v383 z) (z 4) :=
  (drv70_4 z hz).add (drv31_4 z hz)

theorem drv72_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v72 (Function.update z (0 : Fin 8) t)) (v389 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v67 v62 (v192 z) (v180 z)
    (drv67_0 z hz) (drv62_0 z hz)

theorem drv72_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v72 (Function.update z (1 : Fin 8) t)) (v389 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v67 v62 (v192 z) (v180 z)
    (drv67_1 z hz) (drv62_1 z hz)

theorem drv72_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v72 (Function.update z (2 : Fin 8) t)) (v389 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v67 v62 (v192 z) (v180 z)
    (drv67_2 z hz) (drv62_2 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
