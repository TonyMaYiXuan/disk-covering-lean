module

public import DiskCovering.N29.Lower.Candidate.FlowRootColex

@[expose] public section

/-! A parameterized local obligation for a symmetric six-tuple. This file
performs no evaluation at any of the 74,606 complementary matrix arguments. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open DiskCovering.N29.Lower.Candidate.FlowVariance Energy.Simplex.SimplexBernstein
open scoped BigOperators Matrix

abbrev CoeffIndex := Sym Anchor 6
def tupleIndex (t : Fin 6 → Anchor) : CoeffIndex := Sym.ofVector ⟨List.ofFn t,by simp⟩
def symmetricAddress (m : Active) (s : CoeffIndex) := (s.val.map fun i => Polar.code (sign m i)).sum

/-- Integer summation is shared by both triangular halves. Perform the single
division only after all 9,452 signed rank-one contributions have been added. -/
def shiftedAt (s : CoeffIndex) : Matrix (Fin 16) (Fin 16) ℚ := fun i j =>
  ((∑ m : Active, (parts m).scalar (DiskCovering.N29.Lower.Candidate.FlowBlockData.polarWords.decode.getD #[]) (symmetricAddress m s)*
    cf m i*cf m j : Int):ℚ)/10^28 - (if i=j then 1/10000 else 0)

/-- Nonnegativity of the shifted coefficient in every physical direction. -/
def coefficientNonneg (s : CoeffIndex) : Prop :=
  ∀ v : Direction, 0 ≤ quadraticForm ((shiftedAt s).map ((↑) : ℚ → ℝ)) v

def RemainingChecks : Prop := ∀ s : CoeffIndex, s∉DiskCovering.N29.Lower.Candidate.FlowBlock.blockSet → coefficientNonneg s

set_option maxRecDepth 4096 in
theorem address_tuple (m : Active) (t : Fin 6 → Anchor) :
    symmetricAddress m (tupleIndex t)=Polar.address (shape m t) := by
  simp only [symmetricAddress, tupleIndex, Sym.ofVector, Multiset.map_coe, Multiset.sum_coe,
    List.map_ofFn, List.sum_ofFn, Polar.address, shape, Function.comp_apply]

private theorem outside (t : Fin 6 → Anchor) (hn : ¬ included t) : tupleIndex t∉DiskCovering.N29.Lower.Candidate.FlowBlock.blockSet := by
  intro h
  apply hn
  obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
  intro i
  have hp : t i∈(tupleIndex t).val := List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [← he] at hp
  change t i∈Multiset.replicate (6-k.val) 0+Multiset.replicate k.val 1 at hp
  rcases Multiset.mem_add.mp hp with h0|h1
  · exact Or.inl (Multiset.eq_of_mem_replicate h0)
  · exact Or.inr (Multiset.eq_of_mem_replicate h1)

noncomputable section
private theorem shifted_real (s : CoeffIndex) :
    (shiftedAt s).map ((↑) : ℚ → ℝ) =
      (∑ m : Active,(scalarQ m (symmetricAddress m s):ℝ) •
        Energy.Analytic.BernsteinCosine.rankOne (fun i => (projected m i:ℝ))) - (1/10000:ℝ) • 1 := by
  ext i j
  let a (m : Active) :=
    (parts m).scalar (DiskCovering.N29.Lower.Candidate.FlowBlockData.polarWords.decode.getD #[]) (symmetricAddress m s)
  have sums : (∑ m : Active, (a m:ℝ)*(cf m i:ℝ)*(cf m j:ℝ))/10^28 =
      ∑ m : Active, (scalarQ m (symmetricAddress m s):ℝ) *
        ((projected m i:ℝ)*(projected m j:ℝ)) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro m _
    simp only [scalarQ, a, projected_cache, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
      Rat.cast_ofNat]
    ring
  simp only [shiftedAt,Matrix.map_apply,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,
    Energy.Analytic.BernsteinCosine.rankOne,smul_eq_mul,Matrix.one_apply]
  push_cast
  rw [sums]
  by_cases eq : i=j <;> simp only [eq, ite_true, ite_false, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_zero, mul_one, mul_zero]

theorem remaining_covers (h : RemainingChecks) (t : Fin 6 → Anchor) (ht : ¬ included t) (v : Direction) :
    (1/10000:ℝ)*∑ i,v i^2 ≤ ∑ m,rawForm m t v := by
  have H := h (tupleIndex t) (outside t ht) v
  rw [shifted_real,quadraticForm_sub_smul_one,Energy.Analytic.BernsteinCosine.quadraticForm_sum_smul] at H
  simpa only [rawForm,projectedPhase,address_tuple] using sub_nonneg.mp H

theorem physical_lower_of_remaining (h : RemainingChecks) (base : ℝ) (g : V)
    (hs : ∑ i,g i=1) (hc : ∀ i,g i≤DiskCovering.N29.Lower.Candidate.FlowBlock.cap) (v : Direction) :
    (1/11000:ℝ)*∑ i,v i^2 ≤ deriv (deriv (fun u => potential mass
      (physicalHarmonic (Energy.Analytic.CosinePolynomial.line (lifted base g) (extend v) u)) radius)) 0 :=
  physical_colex_lower base g hs hc v (fun t ht => remaining_covers h t ht v)

end
end DiskCovering.N29.Lower.Candidate.FlowRoot
