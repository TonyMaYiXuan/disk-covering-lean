module

public import DiskCovering.N16.Lower.Classification.BoundaryWinding

@[expose] public section

/-! A polygon of actual boundary owners has the same winding as the anchor
polygon: each intervening short-rod triangle lies in a ball avoiding zero. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter length length_nonneg length_sq sqNorm vsub)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

private theorem sqDist_symm_owner (p q : Point) : sqDist p q = sqDist q p := by
  dsimp [sqDist]
  ring

private theorem sqDist_le_of_length_owner {p q : Point} {r : ℝ}
    (hr : 0 ≤ r) (h : length (vsub p q) ≤ r) : sqDist p q ≤ r^2 := by
  have hl := length_nonneg (vsub p q)
  have hs : length (vsub p q)^2 = sqDist p q := length_sq (vsub p q)
  nlinarith

/-- Generic finite anchor-to-owner winding transport. The anchor and owner
arrays carry the same cyclic permutation and both rods at every anchor. -/
theorem owner_winding_of_anchor_rods {ι : Type*} [Fintype ι]
    (next : Equiv.Perm ι) (q b : ι → Point) (r : ℝ)
    (hr : 0 ≤ r) (hsmall : 2*r < 1)
    (hunit : ∀ i, sqNorm (q i) = 1)
    (hleft : ∀ i, length (vsub (q i) (b i)) ≤ r)
    (hright : ∀ i, length (vsub (q (next i)) (b i)) ≤ r) :
    (∑ i, signedIncrement (b i) (b (next i))) =
      ∑ i, signedIncrement (q i) (q (next i)) := by
  classical
  have hrr : r^2 < 1 := by nlinarith [sq_nonneg (r-1/2)]
  have hstep (i : ι) :
      signedIncrement (b i) (b (next i)) =
        signedIncrement (q i) (q (next i)) +
          signedIncrement (b i) (q i) - signedIncrement (b (next i)) (q (next i)) := by
    have howner := boundary_owner_far_from_origin (hunit i) hr hsmall (hleft i)
    have hqleft : sqDist (q i) (b i) ≤ r^2 :=
      sqDist_le_of_length_owner hr (hleft i)
    have hqright : sqDist (q (next i)) (b i) ≤ r^2 :=
      sqDist_le_of_length_owner hr (hright i)
    have hbself : sqDist (b i) (b i) ≤ r^2 := by
      simpa [sqDist] using sq_nonneg r
    have htri1 := triangle_signedIncrement_zero howner hbself hqleft hqright
    have hanchor : r^2 < sqNorm (q (next i)) := by rw [hunit]; exact hrr
    have hbisq : sqDist (b i) (q (next i)) ≤ r^2 := by
      rw [sqDist_symm_owner]; exact hqright
    have hbnext : sqDist (b (next i)) (q (next i)) ≤ r^2 := by
      rw [sqDist_symm_owner]
      exact sqDist_le_of_length_owner hr (hleft (next i))
    have hqself : sqDist (q (next i)) (q (next i)) ≤ r^2 := by
      simpa [sqDist] using sq_nonneg r
    have htri2 := triangle_signedIncrement_zero hanchor hbisq hqself hbnext
    have hn1 := signedIncrement_common_disk hanchor hqself hbisq
    have hn2 := signedIncrement_common_disk hanchor hbisq hqself
    have hn3 := signedIncrement_common_disk hanchor hbnext hbisq
    have hn4 := signedIncrement_common_disk hanchor hbisq hbnext
    have hn5 := signedIncrement_common_disk hanchor hqself hbnext
    have hn6 := signedIncrement_common_disk hanchor hbnext hqself
    linarith
  have hperm : (∑ i, signedIncrement (b (next i)) (q (next i))) =
      ∑ i, signedIncrement (b i) (q i) :=
    Equiv.sum_comp next (fun i => signedIncrement (b i) (q i))
  calc
    (∑ i, signedIncrement (b i) (b (next i))) =
      ∑ i, (signedIncrement (q i) (q (next i)) +
        signedIncrement (b i) (q i) - signedIncrement (b (next i)) (q (next i))) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hstep i
    _ = ∑ i, signedIncrement (q i) (q (next i)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hperm]
      ring

/-- The cyclic sequence of real boundary owners turns exactly once. -/
theorem CyclicBoundaryOwnerWalk.boundary_owner_winding
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    (∑ i : Fin model.ownerEntrySequence.length,
      signedIncrement (model.anchorOwner i)
        (model.anchorOwner (model.nextEntryIndex i))) = 2*Real.pi := by
  let B := model.ownerEntrySequence.length
  let a := model.boundaryAnchors hnoBoundary
  let q : Fin B → Point := fun i => circlePoint (a.angle ⟨i.val, by omega⟩)
  let σ : Equiv.Perm (Fin B) :=
    ⟨model.nextEntryIndex, model.previousEntryIndex,
      model.previousEntryIndex_nextEntryIndex,
      model.nextEntryIndex_previousEntryIndex⟩
  have hqnext (i : Fin B) : q (σ i) = circlePoint (a.angle ⟨i.val+1, by omega⟩) := by
    change circlePoint (2*Real.pi*model.anchorTurn
        ⟨(model.nextEntryIndex i).val, by omega⟩) =
      circlePoint (2*Real.pi*model.anchorTurn ⟨i.val+1, by omega⟩)
    rw [model.anchorPoint_right i]
    simp [CyclicBoundaryOwnerWalk.anchorTurn,
      (model.nextEntryIndex i).isLt, circlePoint, boundaryPoint,
      Geometry.UnitDiskVoronoi.boundaryPoint]
  have hunit (i : Fin B) : sqNorm (q i) = 1 := by
    simp [q, sqNorm, circlePoint, Real.cos_sq_add_sin_sq]
  have hleft (i : Fin B) : length (vsub (q i) (model.anchorOwner i)) ≤ r := a.left_rod i
  have hright (i : Fin B) :
      length (vsub (q (σ i)) (model.anchorOwner i)) ≤ r := by
    rw [hqnext]
    exact a.right_rod i
  have hsum := owner_winding_of_anchor_rods σ q model.anchorOwner r model.cover.1
    (by nlinarith [model.radius_below_candidate, radius_twice_lt_one]) hunit hleft hright
  have hanchor := model.boundary_anchor_winding hnoBoundary
  have hanchor' : (∑ i : Fin B, signedIncrement (q i) (q (σ i))) = 2*Real.pi := by
    convert hanchor using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hqnext]
    rfl
  exact hsum.trans hanchor'

end DiskCovering.N16.Lower.Classification
