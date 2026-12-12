module

public import DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows
public import DiskCovering.N19.Lower.Energy.Scalar.RadialResource

@[expose] public section

/-! The exact potentials used by both the checked original rows and the
actual concentric-circle cover.  The finite list/Fin bridges retain the
same radii, weights, and physical circle capacity. -/

namespace DiskCovering.N19.Lower.Energy.Scalar.StaircasePotentials

open Classification.Model DiskCovering.N19.Lower.Energy.Scalar.RadialResource
open scoped BigOperators
noncomputable section

def q7 : Fin 3 → ℝ := ![1 / 10, 1 / 3, 7 / 10]
def w7 : Fin 3 → ℝ := ![418 / 10000, 990 / 10000, 879 / 10000]
def q5 : Fin 1 → ℝ := fun _ => 3 / 10
def w5 : Fin 1 → ℝ := fun _ => 1 / 25
def q6 : Fin 3 → ℝ := ![1 / 4, 2 / 5, 13 / 20]
def w6 : Fin 3 → ℝ := ![24633 / 1000000, 46726 / 1000000, 51479 / 1000000]

def phi7 (d : ℝ) : ℝ := DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows.potential .b12k7 d
def phi5 (d : ℝ) : ℝ := DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows.potential .b13k5 d
def phi6 (d : ℝ) : ℝ := DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows.potential .b12k6 d

theorem phi7_eq (d : ℝ) : phi7 d = potential q7 w7 d := by
  norm_num [phi7, DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows.potential, DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows.potentialList,
    DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows.tests, potential, q7, w7, Fin.sum_univ_succ]

theorem phi5_eq (d : ℝ) : phi5 d = potential q5 w5 d := by
  norm_num [phi5, DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows.potential, DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows.potentialList,
    DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows.tests, potential, q5, w5, Fin.sum_univ_succ]

theorem phi6_eq (d : ℝ) : phi6 d = potential q6 w6 d := by
  norm_num [phi6, DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows.potential, DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows.potentialList,
    DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows.tests, potential, q6, w6, Fin.sum_univ_succ]

theorem cycle_sum {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw)
    (f : ℝ → ℝ) :
    (∑ j : Fin raw.k, f (cycleRadius raw j)) =
      ∑ i : Fin raw.I, f (innerRadius raw i) := by
  let e : Fin raw.k ≃ Fin raw.I := Equiv.ofBijective raw.cycleIndex
    ((Fintype.bijective_iff_injective_and_card raw.cycleIndex).mpr
      ⟨raw.cycle_injective, by simp only [Fintype.card_fin, filled.uses_all]⟩)
  exact Equiv.sum_comp e (fun i => f (innerRadius raw i))

theorem resource7 {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw) :
    (2287 / 10000 : ℝ) ≤ ∑ j : Fin raw.k, phi7 (cycleRadius raw j) := by
  rw [cycle_sum raw filled phi7]
  simp_rw [phi7_eq]
  have h := potential_resource raw q7 w7
    (by intro j; fin_cases j <;> norm_num [q7])
    (by intro j; fin_cases j <;> norm_num [q7])
    (by intro j; fin_cases j <;> norm_num [w7])
  norm_num [w7, Fin.sum_univ_succ] at h ⊢
  exact h

theorem resource5 {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw) :
    (1 / 25 : ℝ) ≤ ∑ j : Fin raw.k, phi5 (cycleRadius raw j) := by
  rw [cycle_sum raw filled phi5]
  simp_rw [phi5_eq]
  have h := potential_resource raw q5 w5
    (by intro j; norm_num [q5]) (by intro j; norm_num [q5]) (by intro j; norm_num [w5])
  norm_num [w5, Fin.sum_univ_succ] at h
  exact h

theorem resource6 {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw) :
    (122838 / 1000000 : ℝ) ≤ ∑ j : Fin raw.k, phi6 (cycleRadius raw j) := by
  rw [cycle_sum raw filled phi6]
  simp_rw [phi6_eq]
  have h := potential_resource raw q6 w6
    (by intro j; fin_cases j <;> norm_num [q6])
    (by intro j; fin_cases j <;> norm_num [q6])
    (by intro j; fin_cases j <;> norm_num [w6])
  norm_num [w6, Fin.sum_univ_succ] at h ⊢
  exact h

end
end DiskCovering.N19.Lower.Energy.Scalar.StaircasePotentials
