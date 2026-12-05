module

public import DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps

@[expose] public section

/-! Two simultaneous capacity bounds for each physical owner.

The same actual direction belongs to an edge cap and to its owner's
common cap.  Intersecting these sets and grouping by the original owner
label proves any nonnegative convex mixture of the two bounds.  Repeated
supports need not be consecutive and no oriented shell order is assumed. -/
namespace DiskCovering.MixedCircularCaps
open Set MeasureTheory FiniteCircularCaps
open scoped BigOperators
noncomputable section

theorem mixed_budget {Edge Owner : Type*} [DecidableEq Owner]
    (edges : Finset Edge) (owner : Edge → Owner)
    (edgeCenter edgeWidth : Edge → ℝ) (ownerCenter ownerWidth mix : Owner → ℝ)
    (hec : ∀ i ∈ edges, edgeCenter i ∈ Icc (0 : ℝ) 1)
    (hew : ∀ i ∈ edges, edgeWidth i ∈ Icc (0 : ℝ) 1)
    (hoc : ∀ o ∈ edges.image owner, ownerCenter o ∈ Icc (0 : ℝ) 1)
    (how : ∀ o ∈ edges.image owner, ownerWidth o ∈ Icc (0 : ℝ) 1)
    (hmix : ∀ o ∈ edges.image owner, mix o ∈ Icc (0 : ℝ) 1)
    (hcover : ∀ x ∈ Icc (0 : ℝ) 1, ∃ i ∈ edges,
      PeriodicCap (edgeCenter i) (edgeWidth i) x ∧
        PeriodicCap (ownerCenter (owner i)) (ownerWidth (owner i)) x) :
    1 ≤ ∑ o ∈ edges.image owner,
      ((1 - mix o) * ∑ i ∈ edges.filter (fun i => owner i = o), edgeWidth i +
        mix o * ownerWidth o) := by
  classical
  let edgeSet (o : Owner) : Set ℝ :=
    ⋃ i ∈ edges.filter (fun i => owner i = o), cap (edgeCenter i) (edgeWidth i)
  let ownerSet (o : Owner) : Set ℝ :=
    cap (ownerCenter o) (ownerWidth o) ∩ edgeSet o
  have edgeSet_sub (o : Owner) : edgeSet o ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨hiMem, hiCap⟩ := mem_iUnion.mp hi
    exact cap_subset_unit _ _ hiCap
  have ownerSet_sub (o : Owner) : ownerSet o ⊆ Icc (0 : ℝ) 1 :=
    fun x hx => cap_subset_unit _ _ hx.1
  have hfinite {S : Set ℝ} (hS : S ⊆ Icc (0 : ℝ) 1) : volume S ≠ ⊤ :=
    measure_ne_top_of_subset hS (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hwhole : Icc (0 : ℝ) 1 = ⋃ o ∈ edges.image owner, ownerSet o := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, he, ho⟩ := hcover x hx
      have hoi : owner i ∈ edges.image owner := Finset.mem_image.mpr ⟨i, hi, rfl⟩
      refine mem_iUnion.mpr ⟨owner i, mem_iUnion.mpr ⟨hoi, ?_⟩⟩
      refine ⟨periodicCap_mem (hoc _ hoi) (how _ hoi) hx ho, ?_⟩
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨hi, rfl⟩, periodicCap_mem (hec _ hi) (hew _ hi) hx he⟩⟩
    · intro hx
      obtain ⟨o, ho⟩ := mem_iUnion.mp hx
      obtain ⟨hoMem, hx⟩ := mem_iUnion.mp ho
      exact ownerSet_sub o hx
  have howner (o : Owner) (ho : o ∈ edges.image owner) :
      volume.real (ownerSet o) ≤ ownerWidth o := by
    calc
      _ ≤ volume.real (cap (ownerCenter o) (ownerWidth o)) :=
        measureReal_mono inter_subset_left (hfinite (cap_subset_unit _ _))
      _ ≤ _ := cap_length_le (hoc o ho) (how o ho)
  have hedge (o : Owner) : volume.real (ownerSet o) ≤
      ∑ i ∈ edges.filter (fun i => owner i = o), edgeWidth i := by
    calc
      _ ≤ volume.real (edgeSet o) :=
        measureReal_mono inter_subset_right (hfinite (edgeSet_sub o))
      _ ≤ ∑ i ∈ edges.filter (fun i => owner i = o),
          volume.real (cap (edgeCenter i) (edgeWidth i)) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ _ := Finset.sum_le_sum (fun i hi => cap_length_le
        (hec i (Finset.mem_filter.mp hi).1) (hew i (Finset.mem_filter.mp hi).1))
  calc
    1 = volume.real (Icc (0 : ℝ) 1) := by norm_num
    _ = volume.real (⋃ o ∈ edges.image owner, ownerSet o) := by rw [hwhole]
    _ ≤ ∑ o ∈ edges.image owner, volume.real (ownerSet o) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro o ho
      calc
        volume.real (ownerSet o) =
            (1 - mix o) * volume.real (ownerSet o) +
              mix o * volume.real (ownerSet o) := by ring
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (hedge o) (by linarith [(hmix o ho).2]))
          (mul_le_mul_of_nonneg_left (howner o ho) (hmix o ho).1)

end
end DiskCovering.MixedCircularCaps
