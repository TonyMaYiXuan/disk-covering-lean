module

public import DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps

@[expose] public section

/-!
Measure of actual directional footprints in one fixed turn interval.

A group's footprint can simultaneously use one common owner cone and a
union of smaller edge cones.  Convex combinations are taken between two
bounds for the same real measure; no signed angular sum is substituted for
the measure of a possibly disconnected union.  All sets are bounded by the
one-turn interval.  Outer measure suffices, so no unproved measurability of
a projected geometric set is assumed.
-/

namespace DiskCovering.N22.Lower.Geometry.DirectionalMeasure

open Set MeasureTheory DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps
open scoped BigOperators
noncomputable section

def width (S : Set ℝ) : ℝ := volume.real S

theorem width_nonneg (S : Set ℝ) : 0 ≤ width S := measureReal_nonneg

theorem finite_of_subset_turn {S : Set ℝ} (hS : S ⊆ Icc (0 : ℝ) 1) :
    volume S ≠ ⊤ := by
  have hunit : volume (Icc (0 : ℝ) 1) < ⊤ := by simp
  exact (lt_of_le_of_lt (measure_mono hS) hunit).ne

theorem width_mono {S T : Set ℝ} (hST : S ⊆ T) (hT : T ⊆ Icc (0 : ℝ) 1) :
    width S ≤ width T := measureReal_mono hST (finite_of_subset_turn hT)

theorem one_le_sum_widths {ι : Type*} [Fintype ι] (S : ι → Set ℝ)
    (hS : ∀ i, S i ⊆ Icc (0 : ℝ) 1)
    (hcover : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, t ∈ S i) :
    1 ≤ ∑ i, width (S i) := by
  have heq : (⋃ i, S i)=Icc (0 : ℝ) 1 := by
    ext t
    constructor
    · intro ht
      obtain ⟨i, hi⟩ := mem_iUnion.mp ht
      exact hS i hi
    · intro ht
      obtain ⟨i, hi⟩ := hcover t ht
      exact mem_iUnion.mpr ⟨i, hi⟩
  have h := measureReal_iUnion_fintype_le (μ := volume) S
  rw [heq] at h
  simpa [width] using h

theorem width_le_cap {S : Set ℝ} {c w : ℝ}
    (hS : S ⊆ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (hcap : ∀ t ∈ S, PeriodicCap c w t) : width S ≤ w := by
  have hsub : S ⊆ cap c w := fun t ht => periodicCap_mem hc hw (hS ht) (hcap t ht)
  exact (width_mono hsub (cap_subset_unit c w)).trans (cap_length_le hc hw)

/-- A finite union keeps the same index fiber, including an empty fiber. -/
theorem width_biUnion_le {ι : Type*} (I : Finset ι) (S : ι → Set ℝ) :
    width (⋃ i ∈ I, S i) ≤ ∑ i ∈ I, width (S i) :=
  measureReal_biUnion_finset_le (μ := volume) I S

theorem width_le_sum_caps {ι : Type*} {S : Set ℝ} (I : Finset ι)
    (c w : ι → ℝ) (hS : S ⊆ Icc (0 : ℝ) 1)
    (hc : ∀ i ∈ I, c i ∈ Icc (0 : ℝ) 1)
    (hw : ∀ i ∈ I, w i ∈ Icc (0 : ℝ) 1)
    (hcover : ∀ t ∈ S, ∃ i ∈ I, PeriodicCap (c i) (w i) t) :
    width S ≤ ∑ i ∈ I, w i := by
  have hsub : S ⊆ ⋃ i ∈ I, cap (c i) (w i) := by
    intro t ht
    obtain ⟨i, hi, hcap⟩ := hcover t ht
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr
      ⟨hi, periodicCap_mem (hc i hi) (hw i hi) (hS ht) hcap⟩⟩
  have hturn : (⋃ i ∈ I, cap (c i) (w i)) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    obtain ⟨_, hcap⟩ := mem_iUnion.mp hi
    exact cap_subset_unit (c i) (w i) hcap
  calc
    width S ≤ width (⋃ i ∈ I, cap (c i) (w i)) := width_mono hsub hturn
    _ ≤ ∑ i ∈ I, width (cap (c i) (w i)) := width_biUnion_le I _
    _ ≤ ∑ i ∈ I, w i := Finset.sum_le_sum (fun i hi => cap_length_le (hc i hi) (hw i hi))

/-- Both bounds concern one actual set, so this interpolation is valid
without requiring its pieces to be consecutive or disjoint. -/
theorem width_le_convex {S : Set ℝ} {a b weight : ℝ}
    (ha : width S ≤ a) (hb : width S ≤ b) (hweight0 : 0 ≤ weight) (hweight1 : weight ≤ 1) :
    width S ≤ (1-weight)*a+weight*b := by
  have hleft := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hweight1)
  have hright := mul_le_mul_of_nonneg_left hb hweight0
  nlinarith

/-- An exact one-turn budget with each actual group measured only once. -/
theorem one_le_sum_convex {ι : Type*} [Fintype ι] (S : ι → Set ℝ)
    (hS : ∀ i, S i ⊆ Icc (0 : ℝ) 1)
    (hcover : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, t ∈ S i)
    (a b weight : ι → ℝ) (ha : ∀ i, width (S i) ≤ a i)
    (hb : ∀ i, width (S i) ≤ b i)
    (hweight0 : ∀ i, 0 ≤ weight i) (hweight1 : ∀ i, weight i ≤ 1) :
    1 ≤ ∑ i, ((1-weight i)*a i+weight i*b i) :=
  (one_le_sum_widths S hS hcover).trans (Finset.sum_le_sum
    (fun i _ => width_le_convex (ha i) (hb i) (hweight0 i) (hweight1 i)))

end
end DiskCovering.N22.Lower.Geometry.DirectionalMeasure
