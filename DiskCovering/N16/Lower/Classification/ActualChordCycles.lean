module

public import DiskCovering.N16.Lower.Classification.ActualCycleFilling

@[expose] public section

/-! Closed F₂ chains for each actual boundary arc plus an actual chord.
The edge chain counts the original unordered Voronoi edges modulo two. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical

noncomputable section

def actualWalkChain {m : ℕ} {centers : Fin m → Point} {u v : Fin m}
    (p : (actualLinkSkeleton centers).Walk u v) : ActualEdge centers → ZMod 2 :=
  fun e => (p.edges.count e.val : ZMod 2)

theorem actualWalkChain_cons {m : ℕ} {centers : Fin m → Point}
    {u v w : Fin m} (h : (actualLinkSkeleton centers).Adj u v)
    (p : (actualLinkSkeleton centers).Walk v w) :
    actualWalkChain (p.cons h) =
      Pi.single (⟨s(u,v), by simpa only [SimpleGraph.mem_edgeSet] using h⟩ :
        ActualEdge centers) 1 + actualWalkChain p := by
  classical
  funext e
  simp [actualWalkChain, SimpleGraph.Walk.edges_cons, List.count_cons,
    Pi.single_apply, Subtype.ext_iff, add_comm]
  simp only [eq_comm]

theorem actualIncidence_single {m : ℕ} {centers : Fin m → Point}
    (e : ActualEdge centers) :
    (incidence (@actualEdgeSrc m centers) (@actualEdgeDst m centers)).mulVecLin
      (Pi.single e 1) =
      Pi.single (actualEdgeSrc e) 1 + Pi.single (actualEdgeDst e) 1 := by
  classical
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  funext v
  simp only [Matrix.col_apply, incidence, Pi.add_apply]
  have hne := actualEdge_ne e
  by_cases h₁ : v = actualEdgeSrc e
  · subst v
    simp [hne]
  · by_cases h₂ : v = actualEdgeDst e
    · subst v
      simp [Ne.symm hne]
    · simp [h₁, h₂]

private theorem zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  calc
    z + z = z + -z := congrArg (z + ·) (ZMod.neg_eq_self_mod_two z).symm
    _ = 0 := add_neg_cancel z

/-- The boundary of a walk is the sum of its endpoints in F₂. -/
theorem actualWalkChain_boundary {m : ℕ} {centers : Fin m → Point}
    {u v : Fin m} (p : (actualLinkSkeleton centers).Walk u v) :
    (incidence (@actualEdgeSrc m centers) (@actualEdgeDst m centers)).mulVecLin
      (actualWalkChain p) = Pi.single u 1 + Pi.single v 1 := by
  classical
  induction p with
  | @nil u =>
    have hnil : actualWalkChain (.nil : (actualLinkSkeleton centers).Walk u u) = 0 := by
      funext e
      simp [actualWalkChain]
    rw [hnil, map_zero]
    ext x
    simp only [Pi.zero_apply, Pi.add_apply]
    exact (zmod2_add_self _).symm
  | @cons u v w h p ih =>
    let e : ActualEdge centers := ⟨s(u,v), by simpa only [SimpleGraph.mem_edgeSet] using h⟩
    rw [actualWalkChain_cons, map_add, actualIncidence_single, ih]
    have heq : s(actualEdgeSrc e, actualEdgeDst e) = s(u,v) := actualEdge_endpoints e
    have hor : (actualEdgeSrc e = u ∧ actualEdgeDst e = v) ∨
        (actualEdgeSrc e = v ∧ actualEdgeDst e = u) := Sym2.eq_iff.mp heq
    have hends : (Pi.single (actualEdgeSrc e) 1 : Fin m → ZMod 2) + Pi.single (actualEdgeDst e) 1 =
        Pi.single u 1 + Pi.single v 1 := by
      rcases hor with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha,hb,add_comm]
    change (Pi.single (actualEdgeSrc e) 1 + Pi.single (actualEdgeDst e) 1) +
      (Pi.single v 1 + Pi.single w 1) = _
    rw [hends]
    ext x
    simp only [Pi.add_apply]
    have hz := zmod2_add_self ((Pi.single v 1 : Fin m → ZMod 2) x)
    calc
      _ = (Pi.single u 1 : Fin m → ZMod 2) x +
          ((Pi.single v 1 : Fin m → ZMod 2) x + (Pi.single v 1 : Fin m → ZMod 2) x) +
          (Pi.single w 1 : Fin m → ZMod 2) x := by abel
      _ = _ := by rw [hz]; simp

theorem actualClosedWalkChain {m : ℕ} {centers : Fin m → Point} {v : Fin m}
    (p : (actualLinkSkeleton centers).Walk v v) :
    (incidence (@actualEdgeSrc m centers) (@actualEdgeDst m centers)).mulVecLin
      (actualWalkChain p) = 0 := by
  rw [actualWalkChain_boundary]
  ext x
  exact zmod2_add_self _

/-- The actual owner-cycle arc beginning at i and taking k forward steps. -/
def CyclicBoundaryOwnerWalk.actualBoundaryArcWalk
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) (k : ℕ) :
    (actualLinkSkeleton centers).Walk (model.boundaryCycleSiteIndex i)
      (model.boundaryCycleSiteIndex ((finRotate model.ownerEntrySequence.length)^[k] i)) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    let j := (finRotate model.ownerEntrySequence.length)^[k] i
    have hnext : model.nextEntryIndex j = finRotate model.ownerEntrySequence.length j := by
      apply Fin.ext
      simpa [CyclicBoundaryOwnerWalk.nextEntryIndex] using
        (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val j).symm
    have h : (actualLinkSkeleton centers).Adj (model.boundaryCycleSiteIndex j)
        (model.boundaryCycleSiteIndex (finRotate model.ownerEntrySequence.length j)) := by
      rw [← hnext]
      exact model.boundaryCycleIndex_step_edge j
    simpa only [Function.iterate_succ_apply'] using ih.concat h

/-- Append a real BB edge to the chosen boundary arc. -/
def CyclicBoundaryOwnerWalk.actualBoundaryChordWalk
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) (k : ℕ)
    (chord : (actualLinkSkeleton centers).Adj (model.boundaryCycleSiteIndex i)
      (model.boundaryCycleSiteIndex ((finRotate model.ownerEntrySequence.length)^[k] i))) :
    (actualLinkSkeleton centers).Walk (model.boundaryCycleSiteIndex i)
      (model.boundaryCycleSiteIndex i) :=
  (model.actualBoundaryArcWalk i k).concat chord.symm

/-- Exact data identity: the chain counts the original arc edges and the
actual chord, modulo two. -/
theorem CyclicBoundaryOwnerWalk.actualBoundaryChord_chain_count
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) (k : ℕ)
    (chord : (actualLinkSkeleton centers).Adj (model.boundaryCycleSiteIndex i)
      (model.boundaryCycleSiteIndex ((finRotate model.ownerEntrySequence.length)^[k] i)))
    (e : ActualEdge centers) :
    actualWalkChain (model.actualBoundaryChordWalk i k chord) e =
      (((model.actualBoundaryArcWalk i k).edges.concat
        s(model.boundaryCycleSiteIndex ((finRotate model.ownerEntrySequence.length)^[k] i),
          model.boundaryCycleSiteIndex i)).count e.val : ZMod 2) := by
  simp [actualWalkChain, CyclicBoundaryOwnerWalk.actualBoundaryChordWalk]

theorem CyclicBoundaryOwnerWalk.actualBoundaryChord_chain_closed
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) (k : ℕ)
    (chord : (actualLinkSkeleton centers).Adj (model.boundaryCycleSiteIndex i)
      (model.boundaryCycleSiteIndex ((finRotate model.ownerEntrySequence.length)^[k] i))) :
    (incidence (@actualEdgeSrc m centers) (@actualEdgeDst m centers)).mulVecLin
      (actualWalkChain (model.actualBoundaryChordWalk i k chord)) = 0 :=
  actualClosedWalkChain (model.actualBoundaryChordWalk i k chord)

/-- The complementary arc makes a second closed chain over the same real
chord.  Choosing k ≤ B-k selects the first arc as the shorter one. -/
theorem CyclicBoundaryOwnerWalk.actualBoundaryChord_both_chains
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) (k : ℕ)
    (hk : k ≤ model.ownerEntrySequence.length)
    (chord : (actualLinkSkeleton centers).Adj (model.boundaryCycleSiteIndex i)
      (model.boundaryCycleSiteIndex ((finRotate model.ownerEntrySequence.length)^[k] i))) :
    let n := model.ownerEntrySequence.length
    let j := (finRotate n)^[k] i
    ∃ first second : ActualEdge centers → ZMod 2,
      first = actualWalkChain (model.actualBoundaryChordWalk i k chord) ∧
      (incidence (@actualEdgeSrc m centers) (@actualEdgeDst m centers)).mulVecLin first = 0 ∧
      (incidence (@actualEdgeSrc m centers) (@actualEdgeDst m centers)).mulVecLin second = 0 ∧
      ∃ _hreturn : (finRotate n)^[n-k] j = i,
        ∃ back : (actualLinkSkeleton centers).Adj (model.boundaryCycleSiteIndex j)
          (model.boundaryCycleSiteIndex ((finRotate n)^[n-k] j)),
          second = actualWalkChain (model.actualBoundaryChordWalk j (n-k) back) := by
  classical
  let n := model.ownerEntrySequence.length
  let j := (finRotate n)^[k] i
  have hreturn : (finRotate n)^[n-k] j = i := by
    apply Fin.ext
    change (((finRotate n)^[n-k] ((finRotate n)^[k] i)).val = i.val)
    rw [← Function.iterate_add_apply]
    have hsum : n-k+k=n := by omega
    rw [hsum, Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show i.val < n from i.isLt)]
  have back : (actualLinkSkeleton centers).Adj (model.boundaryCycleSiteIndex j)
      (model.boundaryCycleSiteIndex ((finRotate n)^[n-k] j)) := by
    rw [hreturn]
    exact chord.symm
  refine ⟨actualWalkChain (model.actualBoundaryChordWalk i k chord),
    actualWalkChain (model.actualBoundaryChordWalk j (n-k) back),rfl,?_,?_,hreturn,back,rfl⟩
  · exact model.actualBoundaryChord_chain_closed i k chord
  · exact model.actualBoundaryChord_chain_closed j (n-k) back

end
end DiskCovering.N16.Lower.Classification
