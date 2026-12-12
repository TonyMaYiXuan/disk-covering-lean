module

public import DiskCovering.N16.Lower.Classification.ActualSideRing
public import DiskCovering.N16.Lower.Classification.BoundaryAngleWeight

@[expose] public section

/-! The real face side has zero angle weight when its actual boundary is a
zero-winding ring.  The result permits either orientation of that boundary. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular)

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

theorem actualSide_ring_weight_zero {m n : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (VoronoiFace centers)) (hn : 3 ≤ n)
    (b : Fin n → Fin m) (hb : Function.Injective b)
    (hadj : ∀ i, (actualLinkSkeleton centers).Adj (b i) (b (finRotate n i)))
    (hparity : ∀ e : ActualEdge centers,
      (∑ f ∈ faces, actualEdgeFaceBoundary f e) ≠ 0 ↔
        ∃ i : Fin n, e.val = s(b i,b (finRotate n i)))
    (hweight : ∀ i, boundaryAngleWeight centers (b i,b (finRotate n i)) =
      signedIncrement (centers (b i)) (centers (b (finRotate n i))))
    (hzero : (∑ i : Fin n, signedIncrement (centers (b i))
      (centers (b (finRotate n i)))) = 0) :
    (∑ e ∈ actualDirectedBoundary faces, boundaryAngleWeight centers e) = 0 := by
  classical
  have hforward : Function.Injective (fun i : Fin n => (b i,b (finRotate n i))) := by
    intro i j h
    exact hb (congrArg Prod.fst h)
  have hreverse : Function.Injective (fun i : Fin n => (b (finRotate n i),b i)) := by
    intro i j h
    exact hb (congrArg Prod.snd h)
  have hsum : (∑ i : Fin n, boundaryAngleWeight centers (b i,b (finRotate n i))) = 0 := by
    calc
      _ = ∑ i : Fin n, signedIncrement (centers (b i)) (centers (b (finRotate n i))) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hweight i
      _ = 0 := hzero
  rcases actualSide_mod_ring_is_directed_ring hinj hnoThree hnoFour hnoBoundary
      faces hn b hb hadj hparity with h | h
  · rw [h, Finset.sum_image hforward.injOn]
    exact hsum
  · rw [h, Finset.sum_image hreverse.injOn]
    calc
      _ = ∑ i : Fin n, -boundaryAngleWeight centers (b i,b (finRotate n i)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact boundaryAngleWeight_swap centers (b i,b (finRotate n i))
      _ = 0 := by rw [Finset.sum_neg_distrib, hsum, neg_zero]

end
end DiskCovering.N16.Lower.Classification
