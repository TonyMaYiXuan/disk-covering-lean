module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Derivatives.Block019

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

theorem drv95_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v95 (Function.update z (4 : Fin 8) t)) (v699 z) (z 4) :=
  (drv93_4 z hz).add (drv94_4 z hz)

theorem drv96_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v96 (Function.update z (0 : Fin 8) t)) (v592 z) (z 0) :=
  by
    have hn : v95 (Function.update z (0 : Fin 8) (z 0)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b95).lo ∨ (b95).hi < 0) (range95 z hz)
    have h := deriv_inv_form (drv95_0 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv96_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v96 (Function.update z (1 : Fin 8) t)) (v619 z) (z 1) :=
  by
    have hn : v95 (Function.update z (1 : Fin 8) (z 1)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b95).lo ∨ (b95).hi < 0) (range95 z hz)
    have h := deriv_inv_form (drv95_1 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv96_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v96 (Function.update z (2 : Fin 8) t)) (v645 z) (z 2) :=
  by
    have hn : v95 (Function.update z (2 : Fin 8) (z 2)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b95).lo ∨ (b95).hi < 0) (range95 z hz)
    have h := deriv_inv_form (drv95_2 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv96_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v96 (Function.update z (3 : Fin 8) t)) (v673 z) (z 3) :=
  by
    have hn : v95 (Function.update z (3 : Fin 8) (z 3)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b95).lo ∨ (b95).hi < 0) (range95 z hz)
    have h := deriv_inv_form (drv95_3 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv96_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v96 (Function.update z (4 : Fin 8) t)) (v702 z) (z 4) :=
  by
    have hn : v95 (Function.update z (4 : Fin 8) (z 4)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact Interval.ne_zero (by decide +kernel : 0 < (b95).lo ∨ (b95).hi < 0) (range95 z hz)
    have h := deriv_inv_form (drv95_4 z hz) hn
    rw [Function.update_eq_self] at h
    exact h

theorem drv97_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v97 (Function.update z (0 : Fin 8) t)) (v594 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v92 v96 (v581 z) (v592 z)
    (drv92_0 z hz) (drv96_0 z hz)

theorem drv97_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v97 (Function.update z (1 : Fin 8) t)) (v621 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v92 v96 (v608 z) (v619 z)
    (drv92_1 z hz) (drv96_1 z hz)

theorem drv97_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v97 (Function.update z (2 : Fin 8) t)) (v647 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v92 v96 (v634 z) (v645 z)
    (drv92_2 z hz) (drv96_2 z hz)

theorem drv97_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v97 (Function.update z (3 : Fin 8) t)) (v675 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v92 v96 (v662 z) (v673 z)
    (drv92_3 z hz) (drv96_3 z hz)

theorem drv97_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v97 (Function.update z (4 : Fin 8) t)) (v704 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v92 v96 (v691 z) (v702 z)
    (drv92_4 z hz) (drv96_4 z hz)

theorem drv98_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v98 (Function.update z (0 : Fin 8) t)) (v597 z) (z 0) :=
  Root.Circuit.update_mul_at z 0 v97 v77 (v594 z) (v275 z)
    (drv97_0 z hz) (drv77_0 z hz)

theorem drv98_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v98 (Function.update z (1 : Fin 8) t)) (v624 z) (z 1) :=
  Root.Circuit.update_mul_at z 1 v97 v77 (v621 z) (v317 z)
    (drv97_1 z hz) (drv77_1 z hz)

theorem drv98_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v98 (Function.update z (2 : Fin 8) t)) (v650 z) (z 2) :=
  Root.Circuit.update_mul_at z 2 v97 v77 (v647 z) (v337 z)
    (drv97_2 z hz) (drv77_2 z hz)

theorem drv98_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v98 (Function.update z (3 : Fin 8) t)) (v678 z) (z 3) :=
  Root.Circuit.update_mul_at z 3 v97 v77 (v675 z) (v362 z)
    (drv97_3 z hz) (drv77_3 z hz)

theorem drv98_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v98 (Function.update z (4 : Fin 8) t)) (v707 z) (z 4) :=
  Root.Circuit.update_mul_at z 4 v97 v77 (v704 z) (v386 z)
    (drv97_4 z hz) (drv77_4 z hz)

theorem drv99_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v99 (Function.update z (0 : Fin 8) t)) (v598 z) (z 0) :=
  (drv71_0 z hz).neg

theorem drv99_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v99 (Function.update z (1 : Fin 8) t)) (v598 z) (z 1) :=
  (drv71_1 z hz).neg

theorem drv99_2 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v99 (Function.update z (2 : Fin 8) t)) (v598 z) (z 2) :=
  (drv71_2 z hz).neg

theorem drv99_3 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v99 (Function.update z (3 : Fin 8) t)) (v679 z) (z 3) :=
  (drv71_3 z hz).neg

theorem drv99_4 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v99 (Function.update z (4 : Fin 8) t)) (v708 z) (z 4) :=
  (drv71_4 z hz).neg

theorem drv100_0 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v100 (Function.update z (0 : Fin 8) t)) (v599 z) (z 0) :=
  (drv98_0 z hz).add (drv99_0 z hz)

theorem drv100_1 (z : Root.Vector) (hz : Root.InBox z) :
    HasDerivAt (fun t => v100 (Function.update z (1 : Fin 8) t)) (v625 z) (z 1) :=
  (drv98_1 z hz).add (drv99_1 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
