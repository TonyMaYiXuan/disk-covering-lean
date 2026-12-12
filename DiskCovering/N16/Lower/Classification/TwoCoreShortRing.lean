module

public import DiskCovering.N16.Lower.Classification.TwoCoreShortCap
public import DiskCovering.N16.Lower.Classification.TwoCoreSideRing

@[expose] public section

/-! The three/four vertices of the real short chord side use the input's
actual anchor order.  Its geometric zero winding feeds the F₂ side bridge. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

def twoCoreShortOwners (ρ : ℝ) (s : TwoCoreInput ρ) (start : Fin s.B)
    (d : ℕ) (hd : d < s.B) : Fin (d+1) → Fin 16 := fun j =>
  ⟨cyclicTurnIndex s.B start.val j.val false,by
    have hq := cyclicTurnIndex_lt s.B start.val j.val false start.isLt (by omega)
    exact lt_of_lt_of_le hq s.boundary_le⟩

theorem twoCoreShortOwners_injective (ρ : ℝ) (s : TwoCoreInput ρ)
    (start : Fin s.B) (d : ℕ) (hd : d < s.B) :
    Function.Injective (twoCoreShortOwners ρ s start d hd) := by
  intro i j he
  apply Fin.ext
  have hv := congrArg Fin.val he
  simp only [twoCoreShortOwners,cyclicTurnIndex,Bool.false_eq_true,ite_false] at hv
  split_ifs at hv <;> omega

theorem twoCoreShortOwners_boundary (ρ : ℝ) (s : TwoCoreInput ρ)
    (start : Fin s.B) (d : ℕ) (hd : d < s.B) (i : Fin (d+1)) :
    (twoCoreShortOwners ρ s start d hd i).val < s.B := by
  exact cyclicTurnIndex_lt s.B start.val i.val false start.isLt (by omega)

theorem twoCore_short_cap_side_weight_zero (ρ : ℝ) (s : TwoCoreInput ρ)
    (ib ic : Fin s.B) (h : Fin s.faces.length)
    (hb : ib.val ∈ faceVertices (s.faces.get h))
    (hc : ic.val ∈ faceVertices (s.faces.get h))
    (d : ℕ) (hd : d = 2 ∨ d = 3) (hend : d+1 < s.B)
    (hic : ic.val = cyclicTurnIndex s.B ib.val d false)
    (faces : Finset (VoronoiFace s.centers))
    (hadj : ∀ i : Fin (d+1),
      (actualLinkSkeleton s.centers).Adj
        (twoCoreShortOwners ρ s ib d (by omega) i)
        (twoCoreShortOwners ρ s ib d (by omega) (finRotate (d+1) i)))
    (hparity : ∀ e : ActualEdge s.centers,
      (∑ f ∈ faces, actualEdgeFaceBoundary f e) ≠ 0 ↔
        ∃ i : Fin (d+1), e.val =
          s(twoCoreShortOwners ρ s ib d (by omega) i,
            twoCoreShortOwners ρ s ib d (by omega) (finRotate (d+1) i))) :
    (∑ e ∈ actualDirectedBoundary faces, boundaryAngleWeight s.centers e) = 0 := by
  let owner := twoCoreShortOwners ρ s ib d (by omega)
  have hnext (i : Fin (d+1)) : finRotate (d+1) i = next i := by
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    rfl
  have hz := twoCore_short_cap_owner_winding_zero ρ s ib ic h hb hc d hd hend hic
  have hz' : (∑ i : Fin (d+1), signedIncrement (s.centers (owner i))
      (s.centers (owner (finRotate (d+1) i)))) = 0 := by
    simpa only [owner,twoCoreShortOwners,hnext] using hz
  exact twoCore_side_ring_weight_zero ρ s faces (by rcases hd with h | h <;> omega)
    owner (twoCoreShortOwners_injective ρ s ib d (by omega))
    (twoCoreShortOwners_boundary ρ s ib d (by omega)) hadj hparity hz'

end
end DiskCovering.N16.Lower.Classification
