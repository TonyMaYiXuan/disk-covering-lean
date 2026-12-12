module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Lower.Candidate.Stress
meta import DiskCovering.N30.Lower.Candidate.Stress

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Stress

open Upper
open scoped BigOperators

def interiorRod (p : Fin 24 × Fin 3) : Rod := Fin.castAdd 32 (finProdFinEquiv p)
def boundaryRod (p : Fin 16 × Fin 2) : Rod := Fin.natAdd 72 (finProdFinEquiv p)

theorem interior_address : ∀ (p : Fin 24 × Fin 3),
    contactIndex (interiorRod p) = Fin.castAdd 16 p.1 ∧ slot (interiorRod p) = p.2.val := by
  native_decide

theorem boundary_address : ∀ (p : Fin 16 × Fin 2),
    contactIndex (boundaryRod p) = Fin.natAdd 24 p.1 ∧ slot (boundaryRod p) = p.2.val := by
  native_decide

theorem interior_contact (p : Fin 24 × Fin 3) :
    contactIndex (interiorRod p) = Fin.castAdd 16 p.1 := (interior_address p).1
theorem interior_slot (p : Fin 24 × Fin 3) : slot (interiorRod p) = p.2.val := (interior_address p).2
theorem boundary_contact (p : Fin 16 × Fin 2) :
    contactIndex (boundaryRod p) = Fin.natAdd 24 p.1 := (boundary_address p).1
theorem boundary_slot (p : Fin 16 × Fin 2) : slot (boundaryRod p) = p.2.val := (boundary_address p).2

theorem regroup_rods (v : Rod → ℝ) :
    ∑ e, v e = (∑ i : Fin 24, ∑ j : Fin 3, v (interiorRod (i,j))) +
      ∑ i : Fin 16, ∑ j : Fin 2, v (boundaryRod (i,j)) := by
  have a := Equiv.sum_comp (finProdFinEquiv : Fin 24 × Fin 3 ≃ Fin 72)
    (fun e => v (Fin.castAdd 32 e))
  have b := Equiv.sum_comp (finProdFinEquiv : Fin 16 × Fin 2 ≃ Fin 32)
    (fun e => v (Fin.natAdd 72 e))
  rw [Fintype.sum_prod_type] at a b
  rw [Fin.sum_univ_add (a := 72) (b := 32)]
  exact congrArg₂ (· + ·) a.symm b.symm

theorem sum_raw (z : Root.VectorR) :
    (∑ e : Rod, (rawWeight e).val z) = ∑ f : Contact, (contactWeight f).val z := by
  rw [regroup_rods, Fin.sum_univ_add (a := 24) (b := 16) (fun f => (contactWeight f).val z)]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    simp only [rawWeight, interior_contact, interior_slot, Formula.val,
      ← Finset.mul_sum]
    rw [Fin.sum_univ_three]
    change (contactWeight (Fin.castAdd 16 i)).val z *
      ((fractions (Fin.castAdd 16 i)).1.val z + (fractions (Fin.castAdd 16 i)).2.1.val z +
      (fractions (Fin.castAdd 16 i)).2.2.val z) = (contactWeight (Fin.castAdd 16 i)).val z
    rw [fractions_sum,mul_one]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [rawWeight, boundary_contact, boundary_slot, Formula.val,
      ← Finset.mul_sum]
    rw [Fin.sum_univ_two]
    simp [selectedFraction, fractions, Formula.diff, Formula.val]

def orbitUnit (k : Fin 11) : ℚ := -(1/(multiplicity.getD k.val 0 : ℚ))

theorem orbit_counts : ∀ k : Fin 11, (∑ f : Contact,
    if orbit.getD f.val 0 = k then orbitUnit k else 0) = -1 := by native_decide

theorem regroup_orbits (v : Fin 11 → ℝ) :
    (∑ f : Contact, (orbitUnit (orbit.getD f.val 0) : ℝ) * v (orbit.getD f.val 0)) =
    -(∑ k, v k) := by
  have countR (k : Fin 11) : (∑ f : Contact,
      if orbit.getD f.val 0 = k then (orbitUnit k : ℝ) else 0) = -1 := by
    simpa only [Rat.cast_sum, apply_ite, Rat.cast_zero, Rat.cast_neg, Rat.cast_one] using
      (congrArg (fun q : ℚ => (q : ℝ)) (orbit_counts k))
  calc
    _ = ∑ f : Contact, ∑ k : Fin 11,
          (if orbit.getD f.val 0=k then (orbitUnit k : ℝ) else 0)*v k := by simp [ite_mul]
    _ = ∑ k : Fin 11, ∑ f : Contact,
          (if orbit.getD f.val 0=k then (orbitUnit k : ℝ) else 0)*v k := Finset.sum_comm
    _ = _ := by simp only [← Finset.sum_mul, countR, neg_one_mul, Finset.sum_neg_distrib]

theorem fold_value (z : Root.VectorR) (ks : List (Fin 11)) :
    (ks.foldr (fun k s => (weightedDerivative k).plus s) (.rat 1)).val z =
      (ks.map (fun k => (weightedDerivative k).val z)).sum + 1 := by
  induction ks with
  | nil => simp [Formula.val]
  | cons k ks ih => simp [Formula.val,ih,add_assoc]

theorem rootWeight_sum : ∑ e : Rod, rootWeight e = 1 := by
  rw [show (∑ e : Rod, rootWeight e) = ∑ f : Contact, (contactWeight f).val Root.exactRoot
    from sum_raw Root.exactRoot]
  change (∑ f : Contact, (orbitUnit (orbit.getD f.val 0) : ℝ) *
    (weightedDerivative (orbit.getD f.val 0)).val Root.exactRoot) = 1
  rw [regroup_orbits (fun k => (weightedDerivative k).val Root.exactRoot)]
  have h := rEquation_zero
  rw [rEquation, fold_value, ← Fin.sum_univ_def] at h
  linarith

end DiskCovering.N30.Lower.Candidate.Stress
