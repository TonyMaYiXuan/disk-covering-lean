module

public import DiskCovering.Energy.Simplex.QuarticSimplex
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend
open Energy.Simplex.QuarticSimplex
open scoped BigOperators
noncomputable section

def delete (t : Fin 6→Fin 9) (h : Fin 6) : Fin 5→Fin 9 := fun k => t (h.succAbove k)

def elevate (F : Fin 9→(Fin 5→Fin 9)→ℝ) (t : Fin 6→Fin 9) : ℝ :=
  (∑ h,F (t h) (delete t h))/6

private theorem single_slot (x : Fin 9→ℝ) (F : Fin 9→(Fin 5→Fin 9)→ℝ) (h : Fin 6) :
    average x (fun t => F (t h) (delete t h))=∑ i,x i*average x (F i) := by
  let E := (Fin.insertNthEquiv (fun _ : Fin 6 => Fin 9) h).symm
  let f (u : Fin 9 × (Fin 5→Fin 9)) := x u.1*(weight x u.2*F u.1 u.2)
  have split (t : Fin 6→Fin 9) : weight x t*F (t h) (delete t h)=f (E t) := by
    change (∏ i,x (t i))*_ = x (t h)*((∏ k,x (t (h.succAbove k)))*_)
    rw [Fin.prod_univ_succAbove (fun i => x (t i)) h]
    change (x (t h) * ∏ k, x (t (h.succAbove k))) * F (t h) (delete t h) =
      x (t h) * ((∏ k, x (t (h.succAbove k))) * F (t h) (delete t h))
    exact mul_assoc _ _ _
  unfold average
  simp_rw [split]
  rw [Equiv.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [f]
  rw [Finset.mul_sum]

/-- Elevating the nine quintic rows uses each occurrence in a six-tuple,
including repeats; all rows are evaluated at one and the same real simplex point. -/
theorem elevation_identity (x : Fin 9→ℝ) (F : Fin 9→(Fin 5→Fin 9)→ℝ) :
    average x (elevate F)=∑ i,x i*average x (F i) := by
  have expand : elevate F=fun t => (1/6:ℝ)*(∑ h,F (t h) (delete t h)) := by funext t; unfold elevate; ring
  rw [expand,average_smul,average_sum]
  simp_rw [single_slot]
  simp [nsmul_eq_mul]

theorem impossible (x : Fin 9→ℝ) (pos : ∀ i,0≤x i) (sum : ∑ i,x i=1)
    (F : Fin 9→(Fin 5→Fin 9)→ℝ) (gap : ℝ) (strict : 0<gap)
    (coeff : ∀ t,gap≤elevate F t) (rows : ∀ i,average x (F i)≤0) : False := by
  have lo := average_mono x pos (fun _ : Fin 6→Fin 9 => gap) (elevate F) coeff
  rw [average_const x sum,elevation_identity] at lo
  have upper := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => mul_nonpos_of_nonneg_of_nonpos (pos i) (rows i))
  exact (not_lt_of_ge (lo.trans upper)) strict

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend
