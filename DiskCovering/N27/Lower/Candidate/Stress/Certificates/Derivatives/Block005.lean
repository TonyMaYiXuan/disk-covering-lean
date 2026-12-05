module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block004

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv26_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v26 (Function.update z (1 : Fin 8) t)) (v299 z) (z 1) :=
  (drv14_1 z hz).neg

theorem drv26_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v26 (Function.update z (2 : Fin 8) t)) (v243 z) (z 2) :=
  (drv14_2 z hz).neg

theorem drv26_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v26 (Function.update z (3 : Fin 8) t)) (v243 z) (z 3) :=
  (drv14_3 z hz).neg

theorem drv26_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v26 (Function.update z (4 : Fin 8) t)) (v243 z) (z 4) :=
  (drv14_4 z hz).neg

theorem drv27_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v27 (Function.update z (0 : Fin 8) t)) (v244 z) (z 0) :=
  (drv10_0 z hz).add (drv26_0 z hz)

theorem drv27_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v27 (Function.update z (1 : Fin 8) t)) (v300 z) (z 1) :=
  (drv10_1 z hz).add (drv26_1 z hz)

theorem drv27_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v27 (Function.update z (2 : Fin 8) t)) (v244 z) (z 2) :=
  (drv10_2 z hz).add (drv26_2 z hz)

theorem drv27_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v27 (Function.update z (3 : Fin 8) t)) (v244 z) (z 3) :=
  (drv10_3 z hz).add (drv26_3 z hz)

theorem drv27_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v27 (Function.update z (4 : Fin 8) t)) (v244 z) (z 4) :=
  (drv10_4 z hz).add (drv26_4 z hz)

theorem drv28_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v28 (Function.update z (0 : Fin 8) t)) (v249 z) (z 0) :=
  by
    have hn : v15 (Function.update z (0 : Fin 8) (z 0)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b15).lo ∨ (b15).hi < 0) (range15 z hz)
    have h := deriv_inv_form (drv15_0 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv28_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v28 (Function.update z (1 : Fin 8) t)) (v305 z) (z 1) :=
  by
    have hn : v15 (Function.update z (1 : Fin 8) (z 1)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b15).lo ∨ (b15).hi < 0) (range15 z hz)
    have h := deriv_inv_form (drv15_1 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv28_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v28 (Function.update z (2 : Fin 8) t)) (v249 z) (z 2) :=
  by
    have hn : v15 (Function.update z (2 : Fin 8) (z 2)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b15).lo ∨ (b15).hi < 0) (range15 z hz)
    have h := deriv_inv_form (drv15_2 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv28_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v28 (Function.update z (3 : Fin 8) t)) (v249 z) (z 3) :=
  by
    have hn : v15 (Function.update z (3 : Fin 8) (z 3)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b15).lo ∨ (b15).hi < 0) (range15 z hz)
    have h := deriv_inv_form (drv15_3 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv28_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v28 (Function.update z (4 : Fin 8) t)) (v249 z) (z 4) :=
  by
    have hn : v15 (Function.update z (4 : Fin 8) (z 4)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b15).lo ∨ (b15).hi < 0) (range15 z hz)
    have h := deriv_inv_form (drv15_4 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv29_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v29 (Function.update z (0 : Fin 8) t)) (v251 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v27 v28 (v244 z) (v249 z)
    (drv27_0 z hz) (drv28_0 z hz)

theorem drv29_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v29 (Function.update z (1 : Fin 8) t)) (v307 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v27 v28 (v300 z) (v305 z)
    (drv27_1 z hz) (drv28_1 z hz)

theorem drv29_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v29 (Function.update z (2 : Fin 8) t)) (v251 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v27 v28 (v244 z) (v249 z)
    (drv27_2 z hz) (drv28_2 z hz)

theorem drv29_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v29 (Function.update z (3 : Fin 8) t)) (v251 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v27 v28 (v244 z) (v249 z)
    (drv27_3 z hz) (drv28_3 z hz)

theorem drv29_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v29 (Function.update z (4 : Fin 8) t)) (v251 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v27 v28 (v244 z) (v249 z)
    (drv27_4 z hz) (drv28_4 z hz)

theorem drv30_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v30 (Function.update z (0 : Fin 8) t)) (v252 z) (z 0) :=
  (drv25_0 z hz).add (drv29_0 z hz)

theorem drv30_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v30 (Function.update z (1 : Fin 8) t)) (v308 z) (z 1) :=
  (drv25_1 z hz).add (drv29_1 z hz)

theorem drv30_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v30 (Function.update z (2 : Fin 8) t)) (v318 z) (z 2) :=
  (drv25_2 z hz).add (drv29_2 z hz)

theorem drv30_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v30 (Function.update z (3 : Fin 8) t)) (v318 z) (z 3) :=
  (drv25_3 z hz).add (drv29_3 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
