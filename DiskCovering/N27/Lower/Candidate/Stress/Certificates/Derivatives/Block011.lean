module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block010

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv54_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v54 (Function.update z (0 : Fin 8) t)) (v264 z) (z 0) :=
  (drv10_0 z hz).add (drv51_0 z hz)

theorem drv54_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v54 (Function.update z (1 : Fin 8) t)) (v264 z) (z 1) :=
  (drv10_1 z hz).add (drv51_1 z hz)

theorem drv54_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v54 (Function.update z (2 : Fin 8) t)) (v326 z) (z 2) :=
  (drv10_2 z hz).add (drv51_2 z hz)

theorem drv54_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v54 (Function.update z (3 : Fin 8) t)) (v264 z) (z 3) :=
  (drv10_3 z hz).add (drv51_3 z hz)

theorem drv54_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v54 (Function.update z (4 : Fin 8) t)) (v264 z) (z 4) :=
  (drv10_4 z hz).add (drv51_4 z hz)

theorem drv55_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v55 (Function.update z (0 : Fin 8) t)) (v267 z) (z 0) :=
  by
    have hn : v54 (Function.update z (0 : Fin 8) (z 0)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b54).lo ∨ (b54).hi < 0) (range54 z hz)
    have h := deriv_inv_form (drv54_0 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv55_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v55 (Function.update z (1 : Fin 8) t)) (v267 z) (z 1) :=
  by
    have hn : v54 (Function.update z (1 : Fin 8) (z 1)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b54).lo ∨ (b54).hi < 0) (range54 z hz)
    have h := deriv_inv_form (drv54_1 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv55_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v55 (Function.update z (2 : Fin 8) t)) (v329 z) (z 2) :=
  by
    have hn : v54 (Function.update z (2 : Fin 8) (z 2)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b54).lo ∨ (b54).hi < 0) (range54 z hz)
    have h := deriv_inv_form (drv54_2 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv55_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v55 (Function.update z (3 : Fin 8) t)) (v267 z) (z 3) :=
  by
    have hn : v54 (Function.update z (3 : Fin 8) (z 3)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b54).lo ∨ (b54).hi < 0) (range54 z hz)
    have h := deriv_inv_form (drv54_3 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv55_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v55 (Function.update z (4 : Fin 8) t)) (v267 z) (z 4) :=
  by
    have hn : v54 (Function.update z (4 : Fin 8) (z 4)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b54).lo ∨ (b54).hi < 0) (range54 z hz)
    have h := deriv_inv_form (drv54_4 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv56_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v56 (Function.update z (0 : Fin 8) t)) (v269 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v53 v55 (v262 z) (v267 z)
    (drv53_0 z hz) (drv55_0 z hz)

theorem drv56_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v56 (Function.update z (1 : Fin 8) t)) (v269 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v53 v55 (v262 z) (v267 z)
    (drv53_1 z hz) (drv55_1 z hz)

theorem drv56_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v56 (Function.update z (2 : Fin 8) t)) (v331 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v53 v55 (v324 z) (v329 z)
    (drv53_2 z hz) (drv55_2 z hz)

theorem drv56_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v56 (Function.update z (3 : Fin 8) t)) (v269 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v53 v55 (v262 z) (v267 z)
    (drv53_3 z hz) (drv55_3 z hz)

theorem drv56_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v56 (Function.update z (4 : Fin 8) t)) (v269 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v53 v55 (v262 z) (v267 z)
    (drv53_4 z hz) (drv55_4 z hz)

theorem drv57_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v57 (Function.update z (0 : Fin 8) t)) (v395 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v16 v2 (v133 z) (v133 z)
    (drv16_0 z hz) (drv2_0 z hz)

theorem drv57_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v57 (Function.update z (1 : Fin 8) t)) (v395 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v16 v2 (v133 z) (v133 z)
    (drv16_1 z hz) (drv2_1 z hz)

theorem drv57_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v57 (Function.update z (2 : Fin 8) t)) (v426 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v16 v2 (v133 z) (v10 z)
    (drv16_2 z hz) (drv2_2 z hz)

theorem drv57_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v57 (Function.update z (3 : Fin 8) t)) (v395 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v16 v2 (v133 z) (v133 z)
    (drv16_3 z hz) (drv2_3 z hz)

theorem drv57_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v57 (Function.update z (4 : Fin 8) t)) (v395 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v16 v2 (v133 z) (v133 z)
    (drv16_4 z hz) (drv2_4 z hz)

theorem drv58_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v58 (Function.update z (0 : Fin 8) t)) (v398 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v57 v55 (v395 z) (v267 z)
    (drv57_0 z hz) (drv55_0 z hz)

theorem drv58_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v58 (Function.update z (1 : Fin 8) t)) (v398 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v57 v55 (v395 z) (v267 z)
    (drv57_1 z hz) (drv55_1 z hz)

theorem drv58_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v58 (Function.update z (2 : Fin 8) t)) (v429 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v57 v55 (v426 z) (v329 z)
    (drv57_2 z hz) (drv55_2 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
