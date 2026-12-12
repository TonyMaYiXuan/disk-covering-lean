module

public import DiskCovering.N27.Lower.Classification.NonownerFilling

@[expose] public section

/-!
An original nonowner path avoiding an original site gives an actual closed
edge chain after the two incident end edges are added.  Its F₂ filling
retains its precise local boundary at that site, which is used to prove
the block's neighbor links by parity.
-/

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (C : ActualCompetitor R)

def vertexIndicator (v : Fin C.siteCount) : Fin C.siteCount → ZMod 2 :=
  fun x => if x = v then 1 else 0

def edgeIndicator (e : ActualEdge C.centers) : ActualEdge C.centers → ZMod 2 :=
  fun q => if e = q then 1 else 0

def edgeBoundary : (ActualEdge C.centers → ZMod 2) →ₗ[ZMod 2]
    (Fin C.siteCount → ZMod 2) :=
  (incidence (@actualEdgeSrc C.siteCount C.centers)
    (@actualEdgeDst C.siteCount C.centers)).mulVecLin

theorem zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  calc
    x + x = x + -x := congrArg (x + ·) (ZMod.neg_eq_self_mod_two x).symm
    _ = 0 := add_neg_cancel x

theorem vertexIndicator_add_self (v : Fin C.siteCount) :
    C.vertexIndicator v + C.vertexIndicator v = 0 := by
  funext x
  exact zmod_two_add_self _

theorem edgeIndicator_boundary (i j : Fin C.siteCount)
    (hij : (actualLinkSkeleton C.centers).Adj i j) :
    C.edgeBoundary (C.edgeIndicator (C.actualPairEdge i j hij)) =
      C.vertexIndicator i + C.vertexIndicator j := by
  funext v
  have hcoord : C.edgeBoundary (C.edgeIndicator (C.actualPairEdge i j hij)) v =
      incidence (@actualEdgeSrc C.siteCount C.centers)
        (@actualEdgeDst C.siteCount C.centers) v (C.actualPairEdge i j hij) := by
    simp [edgeBoundary,edgeIndicator,Matrix.mulVec,dotProduct]
  rw [hcoord]
  simp only [incidence,actualEdge_mem,actualPairEdge,Sym2.mem_iff,
    Pi.add_apply,vertexIndicator]
  by_cases hvi : v = i
  · simp [hvi,hij.1]
  · by_cases hvj : v = j
    · simp [hvj,Ne.symm hij.1]
    · simp [hvi,hvj]

theorem edgeIndicator_zero_of_avoids (q e : ActualEdge C.centers)
    {v : Fin C.siteCount} (hq : v ∉ q.val) (he : v ∈ e.val) :
    C.edgeIndicator q e = 0 := by
  have hne : q ≠ e := by
    intro h
    exact hq (by simpa only [h] using he)
  simp only [edgeIndicator,hne,ite_false]

theorem pairIndicator_owner_zero {i j : Fin C.siteCount}
    (hi : i ∈ C.nonowners) (hj : j ∈ C.nonowners)
    (hij : (actualLinkSkeleton C.centers).Adj i j)
    (e : ActualEdge C.centers) (o : Fin C.siteCount)
    (ho : o ∈ C.owners) (hoe : o ∈ e.val) :
    C.edgeIndicator (C.actualPairEdge i j hij) e = 0 := by
  apply C.edgeIndicator_zero_of_avoids _ e ?_ hoe
  intro hm
  change o ∈ s(i,j) at hm
  rcases Sym2.mem_iff.mp hm with rfl | rfl
  · exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp hi) ho
  · exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp hj) ho

/-- The edge chain of a path, with repetitions canceled in F₂.  Its end
boundary and both kinds of excluded sites are proved inductively from the
actual deletion path. -/
theorem avoidingPathChain (v a b : InteriorVertex C.centers)
    (hp : Relation.ReflTransGen (Combinatorics.RootBlock.edgeWithout (adj C.centers) v) a b) :
    ∃ chain : ActualEdge C.centers → ZMod 2,
      C.edgeBoundary chain = C.vertexIndicator a.val + C.vertexIndicator b.val ∧
      (∀ (e : ActualEdge C.centers) (o : Fin C.siteCount),
        o ∈ C.owners → o ∈ e.val → chain e = 0) ∧
      (∀ e : ActualEdge C.centers, v.val ∈ e.val → chain e = 0) := by
  induction hp with
  | refl =>
      refine ⟨0,?_,by simp,by simp⟩
      rw [map_zero,C.vertexIndicator_add_self]
  | @tail x y hp hxy ih =>
      obtain ⟨chain,hboundary,howner,hv⟩ := ih
      change x ≠ v ∧ y ≠ v ∧ adj C.centers x y at hxy
      obtain ⟨hxv,hyv,hxy⟩ := hxy
      have hadj : (actualLinkSkeleton C.centers).Adj x.val y.val := hxy
      let e := C.actualPairEdge x.val y.val hadj
      refine ⟨chain + C.edgeIndicator e,?_,?_,?_⟩
      · rw [map_add,hboundary,C.edgeIndicator_boundary x.val y.val hadj]
        calc
          (C.vertexIndicator a.val + C.vertexIndicator x.val) +
              (C.vertexIndicator x.val + C.vertexIndicator y.val) =
            C.vertexIndicator a.val +
              (C.vertexIndicator x.val + C.vertexIndicator x.val) +
                C.vertexIndicator y.val := by abel
          _ = C.vertexIndicator a.val + C.vertexIndicator y.val := by
            rw [C.vertexIndicator_add_self,add_zero]
      · intro q o ho hoq
        change chain q + C.edgeIndicator e q = 0
        rw [howner q o ho hoq,
          C.pairIndicator_owner_zero x.property y.property hadj q o ho hoq,zero_add]
      · intro q hvq
        have hvout : v.val ∉ e.val := by
          intro hm
          change v.val ∈ s(x.val,y.val) at hm
          rcases Sym2.mem_iff.mp hm with hx | hy
          · exact hxv (Subtype.ext hx.symm)
          · exact hyv (Subtype.ext hy.symm)
        rw [Pi.add_apply,hv q hvq,C.edgeIndicator_zero_of_avoids e q hvout hvq,add_zero]

/-- A deletion path plus its two original incident edges has an actual
nonowner filling.  On every edge at the deleted site its boundary consists
of exactly the two named edges, with no implicit edge reconstruction. -/
theorem filling_of_avoidingPath (v a b : InteriorVertex C.centers)
    (hva : (actualLinkSkeleton C.centers).Adj v.val a.val)
    (hvb : (actualLinkSkeleton C.centers).Adj v.val b.val)
    (hp : Relation.ReflTransGen (Combinatorics.RootBlock.edgeWithout (adj C.centers) v) a b) :
    ∃ F : NonownerFilling C, ∀ e : ActualEdge C.centers, v.val ∈ e.val →
      F.chain e = C.edgeIndicator (C.actualPairEdge v.val a.val hva) e +
        C.edgeIndicator (C.actualPairEdge v.val b.val hvb) e := by
  obtain ⟨chain,hboundary,howner,hv⟩ := C.avoidingPathChain v a b hp
  let ea := C.actualPairEdge v.val a.val hva
  let eb := C.actualPairEdge v.val b.val hvb
  let cycle := chain + C.edgeIndicator ea + C.edgeIndicator eb
  have hclosed : C.edgeBoundary cycle = 0 := by
    dsimp [cycle]
    rw [map_add,map_add,hboundary,C.edgeIndicator_boundary,C.edgeIndicator_boundary]
    calc
      (C.vertexIndicator a.val + C.vertexIndicator b.val) +
          (C.vertexIndicator v.val + C.vertexIndicator a.val) +
          (C.vertexIndicator v.val + C.vertexIndicator b.val) =
        (C.vertexIndicator a.val + C.vertexIndicator a.val) +
          (C.vertexIndicator b.val + C.vertexIndicator b.val) +
          (C.vertexIndicator v.val + C.vertexIndicator v.val) := by abel
      _ = 0 := by simp only [C.vertexIndicator_add_self,add_zero]
  have hcycleOwner : ∀ (e : ActualEdge C.centers) (o : Fin C.siteCount),
      o ∈ C.owners → o ∈ e.val → cycle e = 0 := by
    intro e o ho hoe
    simp only [cycle,ea,eb,Pi.add_apply,howner e o ho hoe,
      C.pairIndicator_owner_zero v.property a.property hva e o ho hoe,
      C.pairIndicator_owner_zero v.property b.property hvb e o ho hoe,add_zero]
  let F := C.fillNonownerChain cycle hclosed hcycleOwner
  refine ⟨F,?_⟩
  intro e hve
  change (chain e + C.edgeIndicator ea e) + C.edgeIndicator eb e = _
  rw [hv e hve,zero_add]



end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
