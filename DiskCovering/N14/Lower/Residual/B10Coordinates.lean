module

public import DiskCovering.N14.Lower.Residual.AffineTaylorCertificate
public import DiskCovering.N14.Lower.Candidate.AngleSimplex

@[expose] public section

namespace DiskCovering.N14.Lower.Residual.B10Coordinates
open scoped BigOperators


theorem affine_angle {m s : ℕ} (c : DiskCovering.N14.Lower.Residual.AffineTaylor.Certificate 10 9 m s)
    (hcoeff : ∀ (i : Fin 10) (j : Fin 9),
      c.base j+c.direction i j =
      ((j.val+1 : ℕ) : ℚ)*Candidate.AngleSimplex.cap-
        if i.val < j.val+1 then Candidate.AngleSimplex.slack else 0)
    (x : Fin 10 → ℝ) (hsum : ∑ i, x i=1) (j : Fin 9) :
    DiskCovering.N14.Lower.Residual.AffineTaylor.angle c x j=Candidate.AngleSimplex.angle x j.succ := by
  have hcoeffR (i : Fin 10) : (c.base j : ℝ)+(c.direction i j : ℝ) =
      ((j.val+1 : ℕ) : ℝ)*(Candidate.AngleSimplex.cap : ℝ)-
        if i.val < j.val+1 then (Candidate.AngleSimplex.slack : ℝ) else 0 := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hcoeff i j)
    simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,
      apply_ite (fun q : ℚ => (q : ℝ)),Rat.cast_zero] using h
  have hsumR : (c.base j : ℝ)+∑ i, (c.direction i j : ℝ)*x i =
      ∑ i, ((c.base j : ℝ)+(c.direction i j : ℝ))*x i := by
    simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,hsum,mul_one]
  have he : (∑ i : Fin 10,
      (((j.val+1 : ℕ) : ℝ)*(Candidate.AngleSimplex.cap : ℝ)-
        if i.val < j.val+1 then (Candidate.AngleSimplex.slack : ℝ) else 0)*x i) =
      ((j.val+1 : ℕ) : ℝ)*(Candidate.AngleSimplex.cap : ℝ)-
        (Candidate.AngleSimplex.slack : ℝ)*(∑ i : Fin 10, if i<j.succ then x i else 0) := by
    calc
      _ = (((j.val+1 : ℕ) : ℝ)*(Candidate.AngleSimplex.cap : ℝ))*(∑ i, x i)-
          (Candidate.AngleSimplex.slack : ℝ)*(∑ i : Fin 10, if i<j.succ then x i else 0) := by
        simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Fin.lt_def,Fin.val_succ]
        split_ifs <;> ring
      _ = _ := by rw [hsum,mul_one]
  simp only [DiskCovering.N14.Lower.Residual.AffineTaylor.angle,Candidate.AngleSimplex.angle,Fin.val_succ]
  rw [hsumR]
  simp_rw [hcoeffR]
  rw [he]

end DiskCovering.N14.Lower.Residual.B10Coordinates
