module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block003

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv21_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v21 (Function.update z (2 : Fin 8) t)) (v311 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v17 v19 (v277 z) (v288 z)
    (drv17_2 z hz) (drv19_2 z hz)

theorem drv21_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v21 (Function.update z (3 : Fin 8) t)) (v311 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v17 v19 (v277 z) (v288 z)
    (drv17_3 z hz) (drv19_3 z hz)

theorem drv21_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v21 (Function.update z (4 : Fin 8) t)) (v311 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v17 v19 (v277 z) (v288 z)
    (drv17_4 z hz) (drv19_4 z hz)

theorem drv22_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v22 (Function.update z (0 : Fin 8) t)) (v230 z) (z 0) :=
  (drv20_0 z hz).neg

theorem drv22_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v22 (Function.update z (1 : Fin 8) t)) (v291 z) (z 1) :=
  (drv20_1 z hz).neg

theorem drv22_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v22 (Function.update z (2 : Fin 8) t)) (v291 z) (z 2) :=
  (drv20_2 z hz).neg

theorem drv22_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v22 (Function.update z (3 : Fin 8) t)) (v291 z) (z 3) :=
  (drv20_3 z hz).neg

theorem drv22_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v22 (Function.update z (4 : Fin 8) t)) (v291 z) (z 4) :=
  (drv20_4 z hz).neg

theorem drv23_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v23 (Function.update z (0 : Fin 8) t)) (v231 z) (z 0) :=
  (drv10_0 z hz).add (drv22_0 z hz)

theorem drv23_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v23 (Function.update z (1 : Fin 8) t)) (v292 z) (z 1) :=
  (drv10_1 z hz).add (drv22_1 z hz)

theorem drv23_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v23 (Function.update z (2 : Fin 8) t)) (v292 z) (z 2) :=
  (drv10_2 z hz).add (drv22_2 z hz)

theorem drv23_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v23 (Function.update z (3 : Fin 8) t)) (v292 z) (z 3) :=
  (drv10_3 z hz).add (drv22_3 z hz)

theorem drv23_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v23 (Function.update z (4 : Fin 8) t)) (v292 z) (z 4) :=
  (drv10_4 z hz).add (drv22_4 z hz)

theorem drv24_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v24 (Function.update z (0 : Fin 8) t)) (v235 z) (z 0) :=
  by
    have hn : v16 (Function.update z (0 : Fin 8) (z 0)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b16).lo ∨ (b16).hi < 0) (range16 z hz)
    have h := deriv_inv_form (drv16_0 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv24_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v24 (Function.update z (1 : Fin 8) t)) (v235 z) (z 1) :=
  by
    have hn : v16 (Function.update z (1 : Fin 8) (z 1)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b16).lo ∨ (b16).hi < 0) (range16 z hz)
    have h := deriv_inv_form (drv16_1 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv24_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v24 (Function.update z (2 : Fin 8) t)) (v235 z) (z 2) :=
  by
    have hn : v16 (Function.update z (2 : Fin 8) (z 2)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b16).lo ∨ (b16).hi < 0) (range16 z hz)
    have h := deriv_inv_form (drv16_2 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv24_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v24 (Function.update z (3 : Fin 8) t)) (v235 z) (z 3) :=
  by
    have hn : v16 (Function.update z (3 : Fin 8) (z 3)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b16).lo ∨ (b16).hi < 0) (range16 z hz)
    have h := deriv_inv_form (drv16_3 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv24_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v24 (Function.update z (4 : Fin 8) t)) (v235 z) (z 4) :=
  by
    have hn : v16 (Function.update z (4 : Fin 8) (z 4)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b16).lo ∨ (b16).hi < 0) (range16 z hz)
    have h := deriv_inv_form (drv16_4 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv25_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v25 (Function.update z (0 : Fin 8) t)) (v237 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v23 v24 (v231 z) (v235 z)
    (drv23_0 z hz) (drv24_0 z hz)

theorem drv25_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v25 (Function.update z (1 : Fin 8) t)) (v294 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v23 v24 (v292 z) (v235 z)
    (drv23_1 z hz) (drv24_1 z hz)

theorem drv25_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v25 (Function.update z (2 : Fin 8) t)) (v294 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v23 v24 (v292 z) (v235 z)
    (drv23_2 z hz) (drv24_2 z hz)

theorem drv25_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v25 (Function.update z (3 : Fin 8) t)) (v294 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v23 v24 (v292 z) (v235 z)
    (drv23_3 z hz) (drv24_3 z hz)

theorem drv25_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v25 (Function.update z (4 : Fin 8) t)) (v294 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v23 v24 (v292 z) (v235 z)
    (drv23_4 z hz) (drv24_4 z hz)

theorem drv26_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v26 (Function.update z (0 : Fin 8) t)) (v243 z) (z 0) :=
  (drv14_0 z hz).neg

end DiskCovering.N27.Upper.StressChart.Circuit
