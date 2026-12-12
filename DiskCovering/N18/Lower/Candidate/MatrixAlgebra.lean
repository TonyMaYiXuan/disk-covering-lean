module

public import DiskCovering.N18.Lower.Candidate.MatrixCertificate

@[expose] public section

namespace DiskCovering.N18.Lower.Candidate.IsolationMatrix
open scoped BigOperators Matrix
open DiskCovering.N18.Lower.Candidate.DiagonalPositive

private theorem qform_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) :
    qform (fun i j => M i j+N i j) d = qform M d+qform N d := by
  simp only [qform,mul_add,add_mul,Finset.sum_add_distrib]

private theorem qform_sub {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) :
    qform (fun i j => M i j-N i j) d = qform M d-qform N d := by
  simp only [qform,mul_sub,sub_mul,Finset.sum_sub_distrib]

private theorem qform_scale {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) :
    qform (fun i j => c*M i j) d = c*qform M d := by
  simp only [qform,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem qform_sum {n m : ℕ} (family : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) :
    qform (fun i j => ∑ k, family k i j) d = ∑ k, qform (family k) d := by
  simp only [qform,Finset.mul_sum,Finset.sum_mul]
  calc
    (∑ i, ∑ j, ∑ k, d i*family k i j*d j) =
        ∑ i, ∑ k, ∑ j, d i*family k i j*d j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ j, d i*family k i j*d j := Finset.sum_comm

private theorem qform_rank_one {n : ℕ} (c : ℝ) (v d : Fin n → ℝ) :
    qform (fun i j => c*v i*v j) d = c*(∑ i, v i*d i)^2 := by
  simp only [qform,pow_two,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem qform_M (d : Coordinate → ℝ) :
    qform M d = ∑ k : Constraint,
      weight k*qform (fun i j => (quadraticCoefficient k i j : ℝ)) d := by
  calc
    qform M d = ∑ k : Constraint,
        qform (fun i j => weight k * (quadraticCoefficient k i j : ℝ)) d :=
      qform_sum (n := 90) (m := 83)
        (fun k i j => weight k * (quadraticCoefficient k i j : ℝ)) d
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      exact qform_scale _ _ _

theorem qform_gram (d : Coordinate → ℝ) :
    qform (fun i j => ∑ k : Constraint, gramWeight k*A k i*A k j) d =
      ∑ k : Constraint, gramWeight k*(∑ i, A k i*d i)^2 := by
  calc
    _ = ∑ k : Constraint, qform (fun i j => gramWeight k * A k i * A k j) d :=
      qform_sum (n := 90) (m := 83) (fun k i j => gramWeight k * A k i * A k j) d
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      exact qform_rank_one _ _ _

theorem sum_first_22 (f : Coordinate → ℝ) :
    (∑ i : Coordinate, if i.val<22 then f i else 0) =
      ∑ i : Fin 22, f ⟨i.val,by omega⟩ := by
  rw [Fin.sum_univ_add (a := 22) (b := 68)]
  change ((∑ i : Fin 22, if i.val<22 then f ⟨i.val,by omega⟩ else 0) +
    ∑ i : Fin 68, if 22+i.val<22 then f ⟨22+i.val,by omega⟩ else 0) = _
  have hlo : ∀ i : Fin 22, i.val<22 := fun i => i.isLt
  have hhi : ∀ i : Fin 68, ¬22+i.val<22 := by intro i; omega
  simp only [hlo,hhi,ite_true,ite_false,Finset.sum_const_zero,add_zero]

theorem qform_penalty (d : Coordinate → ℝ) :
    qform (fun i j => (anchorPenalty i j : ℝ)) d =
      (69/50000 : ℝ)*(∑ i : Fin 22, (d ⟨i.val,by omega⟩)^2) := by
  have hrow (i : Coordinate) :
      (∑ j : Coordinate, d i*(anchorPenalty i j : ℝ)*d j) =
        if i.val<22 then (69/50000 : ℝ)*(d i)^2 else 0 := by
    by_cases hi : i.val<22
    · simp [anchorPenalty,hi,apply_ite,ite_mul]
      ring
    · simp [anchorPenalty,hi]
  unfold qform
  simp_rw [hrow]
  rw [sum_first_22,Finset.mul_sum]

/-- The exact coercive form split into physical constraint Hessians, the
weighted first derivatives and the eleven anchor displacement squares. -/
theorem qform_H (d : Coordinate → ℝ) :
    qform H d =
      (∑ k : Constraint,
        weight k*qform (fun i j => (quadraticCoefficient k i j : ℝ)) d) +
      400*(∑ k : Constraint, gramWeight k*(∑ i, A k i*d i)^2) -
      (69/50000 : ℝ)*(∑ i : Fin 22, (d ⟨i.val,by omega⟩)^2) := by
  let G : Matrix Coordinate Coordinate ℝ := fun i j =>
    ∑ k : Constraint, gramWeight k * A k i * A k j
  let P : Matrix Coordinate Coordinate ℝ := fun i j => (anchorPenalty i j : ℝ)
  calc
    qform H d = qform (fun i j => M i j + 400 * G i j) d - qform P d :=
      qform_sub (fun i j => M i j + 400 * G i j) P d
    _ = (qform M d + qform (fun i j => 400 * G i j) d) - qform P d := by
      rw [qform_add M (fun i j => 400 * G i j) d]
    _ = _ := by
      rw [qform_scale 400 G d, qform_M]
      dsimp only [G, P]
      rw [qform_gram, qform_penalty]

end DiskCovering.N18.Lower.Candidate.IsolationMatrix
