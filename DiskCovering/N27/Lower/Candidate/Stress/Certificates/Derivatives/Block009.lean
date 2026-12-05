module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block008

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv44_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v44 (Function.update z (3 : Fin 8) t)) (v159 z) (z 3) :=
  (drv10_3 z hz).add (drv43_3 z hz)

theorem drv44_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v44 (Function.update z (4 : Fin 8) t)) (v142 z) (z 4) :=
  (drv10_4 z hz).add (drv43_4 z hz)

theorem drv45_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v45 (Function.update z (0 : Fin 8) t)) (v144 z) (z 0) :=
  (drv10_0 z hz).add (drv42_0 z hz)

theorem drv45_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v45 (Function.update z (1 : Fin 8) t)) (v144 z) (z 1) :=
  (drv10_1 z hz).add (drv42_1 z hz)

theorem drv45_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v45 (Function.update z (2 : Fin 8) t)) (v144 z) (z 2) :=
  (drv10_2 z hz).add (drv42_2 z hz)

theorem drv45_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v45 (Function.update z (3 : Fin 8) t)) (v161 z) (z 3) :=
  (drv10_3 z hz).add (drv42_3 z hz)

theorem drv45_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v45 (Function.update z (4 : Fin 8) t)) (v144 z) (z 4) :=
  (drv10_4 z hz).add (drv42_4 z hz)

theorem drv46_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v46 (Function.update z (0 : Fin 8) t)) (v147 z) (z 0) :=
  by
    have hn : v45 (Function.update z (0 : Fin 8) (z 0)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b45).lo ∨ (b45).hi < 0) (range45 z hz)
    have h := deriv_inv_form (drv45_0 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv46_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v46 (Function.update z (1 : Fin 8) t)) (v147 z) (z 1) :=
  by
    have hn : v45 (Function.update z (1 : Fin 8) (z 1)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b45).lo ∨ (b45).hi < 0) (range45 z hz)
    have h := deriv_inv_form (drv45_1 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv46_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v46 (Function.update z (2 : Fin 8) t)) (v147 z) (z 2) :=
  by
    have hn : v45 (Function.update z (2 : Fin 8) (z 2)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b45).lo ∨ (b45).hi < 0) (range45 z hz)
    have h := deriv_inv_form (drv45_2 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv46_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v46 (Function.update z (3 : Fin 8) t)) (v164 z) (z 3) :=
  by
    have hn : v45 (Function.update z (3 : Fin 8) (z 3)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b45).lo ∨ (b45).hi < 0) (range45 z hz)
    have h := deriv_inv_form (drv45_3 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv46_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v46 (Function.update z (4 : Fin 8) t)) (v147 z) (z 4) :=
  by
    have hn : v45 (Function.update z (4 : Fin 8) (z 4)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b45).lo ∨ (b45).hi < 0) (range45 z hz)
    have h := deriv_inv_form (drv45_4 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv47_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v47 (Function.update z (0 : Fin 8) t)) (v149 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v44 v46 (v142 z) (v147 z)
    (drv44_0 z hz) (drv46_0 z hz)

theorem drv47_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v47 (Function.update z (1 : Fin 8) t)) (v149 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v44 v46 (v142 z) (v147 z)
    (drv44_1 z hz) (drv46_1 z hz)

theorem drv47_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v47 (Function.update z (2 : Fin 8) t)) (v149 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v44 v46 (v142 z) (v147 z)
    (drv44_2 z hz) (drv46_2 z hz)

theorem drv47_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v47 (Function.update z (3 : Fin 8) t)) (v166 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v44 v46 (v159 z) (v164 z)
    (drv44_3 z hz) (drv46_3 z hz)

theorem drv47_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v47 (Function.update z (4 : Fin 8) t)) (v149 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v44 v46 (v142 z) (v147 z)
    (drv44_4 z hz) (drv46_4 z hz)

theorem drv48_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v48 (Function.update z (0 : Fin 8) t)) (v175 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v16 v3 (v133 z) (v133 z)
    (drv16_0 z hz) (drv3_0 z hz)

theorem drv48_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v48 (Function.update z (1 : Fin 8) t)) (v175 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v16 v3 (v133 z) (v133 z)
    (drv16_1 z hz) (drv3_1 z hz)

theorem drv48_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v48 (Function.update z (2 : Fin 8) t)) (v175 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v16 v3 (v133 z) (v133 z)
    (drv16_2 z hz) (drv3_2 z hz)

theorem drv48_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v48 (Function.update z (3 : Fin 8) t)) (v182 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v16 v3 (v133 z) (v10 z)
    (drv16_3 z hz) (drv3_3 z hz)

theorem drv48_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v48 (Function.update z (4 : Fin 8) t)) (v175 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v16 v3 (v133 z) (v133 z)
    (drv16_4 z hz) (drv3_4 z hz)

theorem drv49_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v49 (Function.update z (0 : Fin 8) t)) (v178 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v48 v46 (v175 z) (v147 z)
    (drv48_0 z hz) (drv46_0 z hz)

theorem drv49_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v49 (Function.update z (1 : Fin 8) t)) (v178 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v48 v46 (v175 z) (v147 z)
    (drv48_1 z hz) (drv46_1 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
