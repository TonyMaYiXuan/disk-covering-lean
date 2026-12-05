module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block002

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv16_4 (z : Root.Vector) (_hz : Root.InBox z) :
    HasDerivAt (fun t => v16 (Function.update z (4 : Fin 8) t)) (v133 z) (z 4) :=
  by simpa only [v16, v133, Rat.cast_zero] using hasDerivAt_const (z 4) ((2 : ℚ) : ℝ)

theorem drv17_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v17 (Function.update z (0 : Fin 8) t)) (v216 z) (z 0) :=
  (drv0_0 z hz).add (drv16_0 z hz)

theorem drv17_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v17 (Function.update z (1 : Fin 8) t)) (v277 z) (z 1) :=
  (drv0_1 z hz).add (drv16_1 z hz)

theorem drv17_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v17 (Function.update z (2 : Fin 8) t)) (v277 z) (z 2) :=
  (drv0_2 z hz).add (drv16_2 z hz)

theorem drv17_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v17 (Function.update z (3 : Fin 8) t)) (v277 z) (z 3) :=
  (drv0_3 z hz).add (drv16_3 z hz)

theorem drv17_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v17 (Function.update z (4 : Fin 8) t)) (v277 z) (z 4) :=
  (drv0_4 z hz).add (drv16_4 z hz)

theorem drv18_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v18 (Function.update z (0 : Fin 8) t)) (v218 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v0 v17 (v10 z) (v216 z)
    (drv0_0 z hz) (drv17_0 z hz)

theorem drv18_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v18 (Function.update z (1 : Fin 8) t)) (v279 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v0 v17 (v133 z) (v277 z)
    (drv0_1 z hz) (drv17_1 z hz)

theorem drv18_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v18 (Function.update z (2 : Fin 8) t)) (v279 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v0 v17 (v133 z) (v277 z)
    (drv0_2 z hz) (drv17_2 z hz)

theorem drv18_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v18 (Function.update z (3 : Fin 8) t)) (v279 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v0 v17 (v133 z) (v277 z)
    (drv0_3 z hz) (drv17_3 z hz)

theorem drv18_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v18 (Function.update z (4 : Fin 8) t)) (v279 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v0 v17 (v133 z) (v277 z)
    (drv0_4 z hz) (drv17_4 z hz)

theorem drv19_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v19 (Function.update z (0 : Fin 8) t)) (v227 z) (z 0) :=
  by
    have hn : v11 (Function.update z (0 : Fin 8) (z 0)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b11).lo ∨ (b11).hi < 0) (range11 z hz)
    have h := deriv_inv_form (drv11_0 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv19_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v19 (Function.update z (1 : Fin 8) t)) (v288 z) (z 1) :=
  by
    have hn : v11 (Function.update z (1 : Fin 8) (z 1)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b11).lo ∨ (b11).hi < 0) (range11 z hz)
    have h := deriv_inv_form (drv11_1 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv19_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v19 (Function.update z (2 : Fin 8) t)) (v288 z) (z 2) :=
  by
    have hn : v11 (Function.update z (2 : Fin 8) (z 2)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b11).lo ∨ (b11).hi < 0) (range11 z hz)
    have h := deriv_inv_form (drv11_2 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv19_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v19 (Function.update z (3 : Fin 8) t)) (v288 z) (z 3) :=
  by
    have hn : v11 (Function.update z (3 : Fin 8) (z 3)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b11).lo ∨ (b11).hi < 0) (range11 z hz)
    have h := deriv_inv_form (drv11_3 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv19_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v19 (Function.update z (4 : Fin 8) t)) (v288 z) (z 4) :=
  by
    have hn : v11 (Function.update z (4 : Fin 8) (z 4)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b11).lo ∨ (b11).hi < 0) (range11 z hz)
    have h := deriv_inv_form (drv11_4 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv20_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v20 (Function.update z (0 : Fin 8) t)) (v229 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v18 v19 (v218 z) (v227 z)
    (drv18_0 z hz) (drv19_0 z hz)

theorem drv20_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v20 (Function.update z (1 : Fin 8) t)) (v290 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v18 v19 (v279 z) (v288 z)
    (drv18_1 z hz) (drv19_1 z hz)

theorem drv20_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v20 (Function.update z (2 : Fin 8) t)) (v290 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v18 v19 (v279 z) (v288 z)
    (drv18_2 z hz) (drv19_2 z hz)

theorem drv20_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v20 (Function.update z (3 : Fin 8) t)) (v290 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v18 v19 (v279 z) (v288 z)
    (drv18_3 z hz) (drv19_3 z hz)

theorem drv20_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v20 (Function.update z (4 : Fin 8) t)) (v290 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v18 v19 (v279 z) (v288 z)
    (drv18_4 z hz) (drv19_4 z hz)

theorem drv21_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v21 (Function.update z (0 : Fin 8) t)) (v255 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v17 v19 (v216 z) (v227 z)
    (drv17_0 z hz) (drv19_0 z hz)

theorem drv21_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v21 (Function.update z (1 : Fin 8) t)) (v311 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v17 v19 (v277 z) (v288 z)
    (drv17_1 z hz) (drv19_1 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
