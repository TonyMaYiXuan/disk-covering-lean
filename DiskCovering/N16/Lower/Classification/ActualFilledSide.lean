module

public import DiskCovering.N16.Lower.Classification.ActualCycleFilling

@[expose] public section

/-! The F₂ coefficients of the actual filling identify a real face
subfamily with exactly the same boundary chain on every original edge. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open scoped BigOperators

noncomputable section

def actualFilledFaces {m : ℕ} {centers : Fin m → Point}
    (coeff : VoronoiFace centers → ZMod 2) : Finset (VoronoiFace centers) := by
  classical
  exact Finset.univ.filter fun f => coeff f = 1

theorem actualFilledFaces_boundary {m : ℕ} {centers : Fin m → Point}
    (coeff : VoronoiFace centers → ZMod 2) (cycle : ActualEdge centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) = cycle)
    (e : ActualEdge centers) :
    (∑ f ∈ actualFilledFaces coeff, actualEdgeFaceBoundary f e) = cycle e := by
  classical
  have hbinary : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide +kernel
  calc
    _ = ∑ f, coeff f * actualEdgeFaceBoundary f e := by
      simp only [actualFilledFaces, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro f _
      rcases hbinary (coeff f) with h | h <;> simp [h]
    _ = cycle e := by
      have h := congrFun hfill e
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h

end
end DiskCovering.N16.Lower.Classification
