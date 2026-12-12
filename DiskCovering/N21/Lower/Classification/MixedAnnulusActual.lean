module

public import DiskCovering.N21.Lower.Classification.MixedAnnulusOffsets
public import DiskCovering.N21.Lower.Classification.MixedFanFootprint
public import DiskCovering.N21.Lower.Classification.MixedAnnulusRoots

@[expose] public section

/-!
The actual mixed-annulus provider, with no normal-form premise.

Every field is supplied by the preceding real-cover theorems: complete
physical inner fans; the same oriented active outer ring; all original
owner step weights; whole-fan six-rod bounds; one common guard prefix;
and actual BBI roots with their full original BBB cap decorations.
The five finite prefix checks identify positive steps with the number
of distinct physical support owners only after these facts are proved.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open scoped BigOperators
noncomputable section

namespace AnnulusPrefix

/-- This is only the exact finite prefix theorem.  The geometric provider
below proves its size, range and total from the same original covering. -/
theorem five_domain_properties {k B : ℕ} [NeZero k] (hB : 0<B)
    (s : Fin k→ℕ)
    (hshape : (k=8 ∧ B=12) ∨ (k=7 ∧ B=13) ∨ (k=8 ∧ B=13) ∨
      (k=6 ∧ B=14) ∨ (k=7 ∧ B=14))
    (hbound : ∀ i,s i+10≤B) (hsum : (∑ i,s i)=B) :
    DiskCovering.N21.Lower.Classification.GuardWordGeometry.Properties B hB s := by
  rcases hshape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact DiskCovering.N21.Lower.Classification.GuardWordGeometry.b12 s (fun i=>by have := hbound i;omega) hsum
  · exact DiskCovering.N21.Lower.Classification.GuardWordGeometry.b13_seven s (fun i=>by have := hbound i;omega) hsum
  · exact DiskCovering.N21.Lower.Classification.GuardWordGeometry.b13_eight s (fun i=>by have := hbound i;omega) hsum
  · exact DiskCovering.N21.Lower.Classification.GuardWordGeometry.b14_six s (fun i=>by have := hbound i;omega) hsum
  · exact DiskCovering.N21.Lower.Classification.GuardWordGeometry.b14_seven s (fun i=>by have := hbound i;omega) hsum

end AnnulusPrefix

namespace StrictVoronoiCover.ActualAngularCycle

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)
variable {hR : R≤(upperRadius : ℝ)} {hB : D.B=12 ∨ D.B=13 ∨ D.B=14}

namespace AnnulusDirection

variable {C} (A : C.AnnulusDirection hR hB)

theorem actual_prefix_properties :
    DiskCovering.N21.Lower.Classification.GuardWordGeometry.Properties D.B D.boundary_count_positive A.step := by
  have hshape : (C.cycle.length=8 ∧ D.B=12) ∨
      (C.cycle.length=7 ∧ D.B=13) ∨ (C.cycle.length=8 ∧ D.B=13) ∨
      (C.cycle.length=6 ∧ D.B=14) ∨ (C.cycle.length=7 ∧ D.B=14) := by
    rcases hB with h12 | h13 | h14
    · exact Or.inl ⟨(C.b12_exact_resources hR h12).1,h12⟩
    · have hh := C.b13_resource_pairs hR h13
      rcases hh with ⟨hk,_⟩ | ⟨hk,_⟩
      · exact Or.inr (Or.inl ⟨hk,h13⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hk,h13⟩))
    · have hh := C.b14_resource_pairs hR h14
      rcases hh with ⟨hk,_⟩ | ⟨hk,_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk,h14⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hk,h14⟩)))
  exact DiskCovering.N21.Lower.Classification.AnnulusPrefix.five_domain_properties D.boundary_count_positive A.step hshape
    A.step_bound A.step_sum

theorem positive_count_eq_K : DiskCovering.N21.Lower.Classification.GuardWordGeometry.positiveCount A.step=C.K :=
  (A.support_count_eq_marks.trans A.actual_prefix_properties.1).symm

end AnnulusDirection

/-- A complete normal form is constructed from an arbitrary strict
competitor's actual supported cycle.  No annular geometry, discrete word,
shape classification, face list or physical rod bound is an input. -/
def actual_mixed_annulus (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) : C.MixedAnnulusNormalForm hR hB := by
  let A := C.annulusDirection hR hB
  refine {
    step:=A.step
    step_sum:=A.step_sum
    step_bound:=A.step_bound
    positive_count:=A.positive_count_eq_K
    frame:=A.frame
    reversed:=A.reversed
    support_eq:=A.support_eq_nat
    offsets:=A.offsets
    offsets_increasing:=A.offsets_increasing
    offsets_first:=A.offsets_first
    offsets_last:=A.offsets_last
    fan_eq:=A.fan_eq
    root:=fun i a b hab=>A.pairRoot i (A.fanOwnerAt i a) (A.fanOwnerAt i b)
      (A.offsets_pair i a b hab).1
    root_step:=?_ }
  intro i a b hab
  exact (A.pairRoot_step i (A.fanOwnerAt i a) (A.fanOwnerAt i b)
    (A.offsets_pair i a b hab).1).trans (A.offsets_pair i a b hab).2

theorem actual_mixed_annulus_exists (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) : Nonempty (C.MixedAnnulusNormalForm hR hB) :=
  ⟨C.actual_mixed_annulus hR hB⟩

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N21.Lower.Classification
