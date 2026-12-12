module

public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Exact.Certificate.CompactData
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-!
Parallel blocks share a single shell coordinate vector. The checked
restriction is the congruence of their sum along the supplied trial columns.
A positive rationally scaled integer diagonal margin is certified by the
same Schur kernel as the full-shell fallback.
-/
namespace DiskCovering.Energy.Schur.TwoCurrentParallelKernel

open scoped Matrix BigOperators
open Matrix

def decodeMatrix (r c : ℕ) (p : DiskCovering.Exact.Certificate.CompactData.Payload) :
    Option (Matrix (Fin r) (Fin c) ℤ) := do
  let values ← DiskCovering.Exact.Certificate.CompactData.parse p (DiskCovering.Exact.Certificate.CompactData.readMany DiskCovering.Exact.Certificate.CompactData.readInt (r*c))
  let entries := values.toArray
  return fun i j => entries.getD (i.val*c+j.val) 0

def castMatrix {r c : ℕ} (a : Matrix (Fin r) (Fin c) ℤ) :
    Matrix (Fin r) (Fin c) ℝ := a.map (Int.castRingHom ℝ)

noncomputable def energy {n : ℕ} (a : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℝ) : ℝ :=
  v ⬝ᵥ (castMatrix a *ᵥ v)

noncomputable def normSquared {n : ℕ} (v : Fin n → ℝ) : ℝ := v ⬝ᵥ v

def positiveCheck {n : ℕ} (a : Matrix (Fin n) (Fin n) ℤ) (margin : ℤ) : Bool :=
  decide (0 < margin) && DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt
    (a - Matrix.diagonal fun _ => margin)

theorem positive_sound {n : ℕ} {a : Matrix (Fin n) (Fin n) ℤ} {margin : ℤ}
    (h : positiveCheck a margin = true) (v : Fin n → ℝ) :
    (margin : ℝ) * normSquared v ≤ energy a v := by
  have hraw := DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt_sound _
    (Bool.and_eq_true_iff.mp h).2 v
  have hform (m : Matrix (Fin n) (Fin n) ℤ) :
      energy m v = ∑ i, ∑ j, (m i j : ℝ) * v i * v j := by
    unfold energy castMatrix
    rw [dot_mulVec_eq_sum_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.map_apply, Int.coe_castRingHom]
    ring
  have hraw' : 0 ≤ energy (a - Matrix.diagonal fun _ => margin) v := by
    rw [hform]
    exact hraw
  have hm : castMatrix (a - Matrix.diagonal fun _ => margin) =
      castMatrix a - Matrix.diagonal (fun _ => (margin : ℝ)) := by
    ext i j
    by_cases hij : i = j <;> simp [castMatrix, hij]
  simp only [energy, hm, Matrix.sub_mulVec, dotProduct_sub] at hraw'
  have hd : (v ⬝ᵥ (Matrix.diagonal (fun _ : Fin n => (margin : ℝ)) *ᵥ v)) =
      (margin : ℝ) * normSquared v := by
    simp only [normSquared, dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hd] at hraw'
  exact sub_nonneg.mp hraw'

theorem positive_strict {n : ℕ} {a : Matrix (Fin n) (Fin n) ℤ} {margin : ℤ}
    (h : positiveCheck a margin = true) {v : Fin n → ℝ} (hne : ∃ i, v i ≠ 0) :
    0 < energy a v := by
  obtain ⟨i, hi⟩ := hne
  have hp : (0 : ℝ) < margin := by
    exact_mod_cast (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1 : (0 : ℤ) < margin)
  have hv : 0 < normSquared v := by
    unfold normSquared dotProduct
    calc
      0 < v i * v i := mul_self_pos.mpr hi
      _ ≤ ∑ j, v j * v j :=
        Finset.single_le_sum (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)
  exact (mul_pos hp hv).trans_le (positive_sound h v)

structure Certificate (n k : ℕ) where
  outer : Matrix (Fin n) (Fin n) ℤ
  inner : Matrix (Fin n) (Fin n) ℤ
  trials : Matrix (Fin n) (Fin k) ℤ
  margin : ℤ

def Certificate.restriction {n k : ℕ} (c : Certificate n k) :
    Matrix (Fin k) (Fin k) ℤ := c.trialsᵀ * (c.outer+c.inner) * c.trials

def check {n k : ℕ} (c : Certificate n k) : Bool :=
  decide (k = 2 ∨ k = 3) && positiveCheck c.restriction c.margin

noncomputable def Certificate.current {n k : ℕ} (c : Certificate n k)
    (v : Fin k → ℝ) : Fin n → ℝ := castMatrix c.trials *ᵥ v

theorem restriction_energy {n k : ℕ} (c : Certificate n k) (v : Fin k → ℝ) :
    energy c.restriction v =
      energy c.outer (c.current v) + energy c.inner (c.current v) := by
  have hr : castMatrix c.restriction =
      (castMatrix c.trials)ᵀ * (castMatrix c.outer+castMatrix c.inner) * castMatrix c.trials := by
    have hadd : castMatrix (c.outer+c.inner) = castMatrix c.outer+castMatrix c.inner := by
      ext i j
      simp [castMatrix]
    have htrans : castMatrix c.trialsᵀ = (castMatrix c.trials)ᵀ := rfl
    unfold Certificate.restriction
    change ((c.trialsᵀ * (c.outer+c.inner) * c.trials).map (Int.castRingHom ℝ)) = _
    rw [Matrix.map_mul (f := Int.castRingHom ℝ), Matrix.map_mul (f := Int.castRingHom ℝ)]
    change castMatrix c.trialsᵀ * castMatrix (c.outer+c.inner) * castMatrix c.trials = _
    rw [hadd, htrans]
  rw [energy, hr, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp only [Certificate.current, energy, Matrix.add_mulVec, dotProduct_add]

theorem sound {n k : ℕ} {c : Certificate n k} (h : check c = true) (v : Fin k → ℝ) :
    (c.margin : ℝ) * normSquared v ≤
      energy c.outer (c.current v) + energy c.inner (c.current v) := by
  rw [← restriction_energy]
  exact positive_sound (Bool.and_eq_true_iff.mp h).2 v

theorem strict {n k : ℕ} {c : Certificate n k} (h : check c = true)
    {v : Fin k → ℝ} (hne : ∃ i, v i ≠ 0) :
    0 < energy c.outer (c.current v) + energy c.inner (c.current v) := by
  rw [← restriction_energy]
  exact positive_strict (Bool.and_eq_true_iff.mp h).2 hne

/-- A normalized affine trial (for example, one constant and two current
coefficients) pays any strictly smaller scalar budget. -/
theorem affine_margin {n k : ℕ} {c : Certificate n k} (h : check c = true)
    (v : Fin k → ℝ) (a : Fin k) (ha : v a = 1) {budget : ℝ}
    (hb : budget < c.margin) :
    budget < energy c.outer (c.current v) + energy c.inner (c.current v) := by
  have hpos := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
  have hm : (0 : ℝ) ≤ c.margin := by
    exact_mod_cast (of_decide_eq_true hpos : (0 : ℤ) < c.margin).le
  have hnorm : 1 ≤ normSquared v := by
    unfold normSquared dotProduct
    have hs := Finset.single_le_sum (s := Finset.univ) (f := fun j => v j * v j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
    simpa [ha] using hs
  have hs := mul_le_mul_of_nonneg_left hnorm hm
  exact hb.trans_le ((by simpa using hs : (c.margin : ℝ) ≤ _).trans (sound h v))

/-- The fallback covers the entire shell and needs no trial coefficients. -/
theorem direct_shell {n : ℕ} {outer inner : Matrix (Fin n) (Fin n) ℤ} {margin : ℤ}
    (h : positiveCheck (outer+inner) margin = true)
    {v : Fin n → ℝ} (hne : ∃ i, v i ≠ 0) :
    0 < energy outer v + energy inner v := by
  have hp := positive_strict h hne
  simpa [energy, castMatrix, Matrix.map_add, Matrix.add_mulVec, dotProduct_add] using hp

private def trial : Certificate 3 2 :=
  ⟨!![3,-1,0; -1,3,0; 0,0,1], !![1,0,1; 0,1,0; 1,0,2],
    !![1,0; 0,1; 1,-1], 2⟩

example : check trial = true := by decide +kernel

example : positiveCheck (!![5,1;1,5] : Matrix (Fin 2) (Fin 2) ℤ) 1 = true := by
  decide +kernel

end DiskCovering.Energy.Schur.TwoCurrentParallelKernel
