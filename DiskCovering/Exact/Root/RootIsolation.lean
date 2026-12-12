module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.Exact.Root
open Function
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def preconditioned (F : E → E) (A : E →ₗ[ℝ] E) (x : E) : E := x - A (F x)

theorem preconditioned_fixed_iff (F : E → E) (A : E →ₗ[ℝ] E)
    (hA : Function.Injective A) (x : E) :
    IsFixedPt (preconditioned F A) x ↔ F x = 0 := by
  change x - A (F x) = x ↔ F x = 0
  constructor
  · intro h
    apply hA
    simpa using sub_eq_self.mp h
  · intro h
    simp [h]

/-- Soundness interface for a Krawczyk/Banach certificate. Both contraction
and invertibility of the preconditioner must be proved for the actual data. -/
theorem exists_unique_zero_of_contraction (F : E → E) (A : E →ₗ[ℝ] E)
    (hA : Function.Injective A) (s : Set E) (K : ℝ≥0)
    (hcomplete : IsComplete s) (hmap : Set.MapsTo (preconditioned F A) s s)
    (hcontract : ContractingWith K (hmap.restrict (preconditioned F A) s s))
    (hne : s.Nonempty) : ∃! x : s, F x = 0 := by
  have := hcomplete.completeSpace_coe
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, _, _⟩ := hcontract.exists_fixedPoint ⟨x, hx⟩ (edist_ne_top _ _)
  have hyv : IsFixedPt (preconditioned F A) (y : E) := congrArg Subtype.val hy
  refine ⟨y, (preconditioned_fixed_iff F A hA y).mp hyv, ?_⟩
  intro z hz
  apply hcontract.fixedPoint_unique'
  · apply Subtype.ext
    exact (preconditioned_fixed_iff F A hA z).mpr hz
  · exact hy

end DiskCovering.Exact.Root
