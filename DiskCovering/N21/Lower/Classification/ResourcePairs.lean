module

public import DiskCovering.N21.Lower.Classification.ActualCapacity
meta import DiskCovering.N21.Lower.Classification.ActualCapacity
public import DiskCovering.N21.Lower.Classification.SupportLines
meta import DiskCovering.N21.Lower.Classification.SupportLines

@[expose] public section

/-! Complete ordinary resource counts for the three boundary layers.
The finite gates are about exact rational numbers; the inputs to them are
proved counts and the continuous capacity inequality of the actual cover.
-/

namespace DiskCovering.N21.Lower.Classification.ResourcePairs

open DiskCovering.N21.Lower.Classification.Capacity

def rationalBudget (B k K : ℕ) (p f g : ℚ) : ℚ :=
  (K : ℚ)*f+((k-K : ℕ) : ℚ)*(g-f)-p*(1-((B-K : ℕ) : ℚ)*Capacity.ScalarPointCertificate.rationalCap)

theorem budget_cast (B k K : ℕ) (p f g : ℚ) :
    (rationalBudget B k K p f g : ℝ) =
      ordinaryBudget B k K (p : ℝ) (f : ℝ) (g : ℝ) := by
  norm_num [rationalBudget, ordinaryBudget, Capacity.ScalarPointCertificate.rationalCap, arcCap]

def Allowed12 (k K : ℕ) : Prop :=
  (k=8 ∧ K=8) ∨ (k=9 ∧ (K=7 ∨ K=8 ∨ K=9))
def Allowed13 (k K : ℕ) : Prop :=
  (k=7 ∧ (K=6 ∨ K=7)) ∨ (k=8 ∧ (K=6 ∨ K=7 ∨ K=8))
def Allowed14 (k K : ℕ) : Prop :=
  (k=6 ∧ K=6) ∨ (k=7 ∧ (K=6 ∨ K=7))

instance (k K : ℕ) : Decidable (Allowed12 k K) := by unfold Allowed12; infer_instance
instance (k K : ℕ) : Decidable (Allowed13 k K) := by unfold Allowed13; infer_instance
instance (k K : ℕ) : Decidable (Allowed14 k K) := by unfold Allowed14; infer_instance

theorem b12_finite_gate : ∀ k K : Fin 10, 3≤k.val → 1≤K.val → K.val≤k.val →
    Allowed12 k.val K.val ∨
      rationalBudget 12 k.val K.val (11/4) (360388279/1000000000) (16938519/40000000)<1 := by
  native_decide

theorem b13_finite_gate : ∀ k K : Fin 9, 3≤k.val → 1≤K.val → K.val≤k.val →
    Allowed13 k.val K.val ∨
      rationalBudget 13 k.val K.val 1 (223881/1000000) (289163/1000000)<1 := by
  native_decide

theorem b14_finite_gate : ∀ k K : Fin 8, 3≤k.val → 1≤K.val → K.val≤k.val →
    Allowed14 k.val K.val ∨
      rationalBudget 14 k.val K.val (63/100) (253183/1250000) (26831/100000)<1 := by
  native_decide

end DiskCovering.N21.Lower.Classification.ResourcePairs

namespace DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle
open Geometry.Basic (length)

open DiskCovering.N21.Lower.Classification.Capacity DiskCovering.N21.Lower.Classification.ResourcePairs
noncomputable section
variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)
    (hR : R ≤ (upperRadius : ℝ))

include hR in
theorem b12_resource_pairs (hB : D.B=12) : Allowed12 C.cycle.length C.K := by
  have hk : C.cycle.length≤9 := by
    have hlen := C.length_le_interior_sites
    have hcount := D.boundary_add_interior
    have hbudget := D.within_budget
    change C.cycle.length≤D.I at hlen
    omega
  let k : Fin 10 := ⟨C.cycle.length, by omega⟩
  let K : Fin 10 := ⟨C.K, by have := C.used_count_le_edges; omega⟩
  rcases b12_finite_gate k K C.three_le_length C.used_count_pos C.used_count_le_edges
    with hgood | hbad
  · exact hgood
  · have hactual := C.ordinary_budget hR (by norm_num : (0 : ℝ)≤11/4)
      (by norm_num : (360388279/1000000000 : ℝ)≤16938519/40000000)
      Capacity.SupportLines.b12F_line Capacity.SupportLines.b12G_line
    rw [hB] at hactual
    have hbadR : (rationalBudget 12 C.cycle.length C.K
        (11/4) (360388279/1000000000) (16938519/40000000) : ℝ)<1 := by
      exact_mod_cast hbad
    rw [budget_cast] at hbadR
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_one] at hbadR
    linarith

include hR in
theorem b12_resource_pair_of_eight (hB : D.B=12) (hk : C.cycle.length≤8) :
    C.cycle.length=8 ∧ C.K=8 := by
  have hh := C.b12_resource_pairs hR hB
  dsimp [Allowed12] at hh
  omega

include hR in
/-- All 3≤k≤I≤8 and 1≤K≤k cases have been checked. -/
theorem b13_resource_pairs (hB : D.B=13) : Allowed13 C.cycle.length C.K := by
  have hk : C.cycle.length≤8 := by
    have hlen := C.length_le_interior_sites
    have hcount := D.boundary_add_interior
    have hbudget := D.within_budget
    change C.cycle.length≤D.I at hlen
    omega
  let k : Fin 9 := ⟨C.cycle.length, by omega⟩
  let K : Fin 9 := ⟨C.K, by have := C.used_count_le_edges; omega⟩
  rcases b13_finite_gate k K C.three_le_length C.used_count_pos C.used_count_le_edges
    with hgood | hbad
  · exact hgood
  · have hactual := C.ordinary_budget hR (by norm_num : (0 : ℝ)≤1)
      (by norm_num : (223881/1000000 : ℝ)≤289163/1000000)
      Capacity.SupportLines.b13F_line Capacity.SupportLines.b13G_line
    rw [hB] at hactual
    have hbadR : (rationalBudget 13 C.cycle.length C.K
        1 (223881/1000000) (289163/1000000) : ℝ)<1 := by exact_mod_cast hbad
    rw [budget_cast] at hbadR
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_one] at hbadR
    linarith

include hR in
/-- All 3≤k≤I≤7 and 1≤K≤k cases have been checked. -/
theorem b14_resource_pairs (hB : D.B=14) : Allowed14 C.cycle.length C.K := by
  have hk : C.cycle.length≤7 := by
    have hlen := C.length_le_interior_sites
    have hcount := D.boundary_add_interior
    have hbudget := D.within_budget
    change C.cycle.length≤D.I at hlen
    omega
  let k : Fin 8 := ⟨C.cycle.length, by omega⟩
  let K : Fin 8 := ⟨C.K, by have := C.used_count_le_edges; omega⟩
  rcases b14_finite_gate k K C.three_le_length C.used_count_pos C.used_count_le_edges
    with hgood | hbad
  · exact hgood
  · have hactual := C.ordinary_budget hR (by norm_num : (0 : ℝ)≤63/100)
      (by norm_num : (253183/1250000 : ℝ)≤26831/100000)
      Capacity.SupportLines.b14F_line Capacity.SupportLines.b14G_line
    rw [hB] at hactual
    have hbadR : (rationalBudget 14 C.cycle.length C.K
        (63/100) (253183/1250000) (26831/100000) : ℝ)<1 := by exact_mod_cast hbad
    rw [budget_cast] at hbadR
    norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_one] at hbadR
    linarith

end
end DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle
