module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.SideModBoundary
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation

@[expose] public section

/-! A real side whose mod-two boundary is one simple ring has that same
ring as its positively oriented boundary, forward or backward. -/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve)

open DiskCovering
open Geometry.UnitDiskVoronoi
open Geometry.FiniteComplex.FiniteDirectedCycles
open Function
open scoped BigOperators

noncomputable section

theorem actualSide_mod_ring_is_directed_ring {m n : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Geometry.Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (ActualFace centers)) (hn : 3 ≤ n)
    (b : Fin n → Fin m) (hb : Function.Injective b)
    (hadj : ∀ i, (actualLinkSkeleton centers).Adj (b i) (b (finRotate n i)))
    (hparity : ∀ e : ActualEdge centers,
      (∑ f ∈ faces, actualEdgeFaceBoundary f e) ≠ 0 ↔
        ∃ i : Fin n, e.val = s(b i,b (finRotate n i))) :
    actualDirectedBoundary faces =
        Finset.univ.image (fun i : Fin n => (b i,b (finRotate n i))) ∨
      actualDirectedBoundary faces =
        Finset.univ.image (fun i : Fin n => (b (finRotate n i),b i)) := by
  classical
  let E := actualDirectedBoundary faces
  have hbal : Balanced E := by
    intro v
    exact actualDirectedBoundary_balanced hinj hnoThree hnoFour hnoBoundary faces v
  have hrev : ∀ u v, (u,v) ∈ E → (v,u) ∉ E := by
    intro u v he
    exact (actualDirectedBoundary_simple hnoThree faces).2 (u,v) he
  have hsupport : ∀ u v, (u,v) ∈ E → ∃ i : Fin n,
      (u = b i ∧ v = b (finRotate n i)) ∨ (v = b i ∧ u = b (finRotate n i)) := by
    intro u v he
    have he' := (Finset.mem_filter.mp he).1
    obtain ⟨f,hf,hfe⟩ := Finset.mem_biUnion.mp he'
    obtain ⟨hne,_,_,_,hfu,hfv,_,_⟩ := f.positive_edge_side hnoThree (u,v) hfe
    have hmem : s(u,v) ∈ f.linkTriangle.edges :=
      (f.linkTriangle_edge u v).mpr ⟨hne,hfu,hfv⟩
    have hedge : s(u,v) ∈ (actualLinkSkeleton centers).edgeSet :=
      (f.linkTriangle.valid_iff_edges_subset (actualLinkSkeleton centers)).mp
        (f.linkTriangle_valid hnoThree) _ hmem
    let e : ActualEdge centers := ⟨s(u,v),hedge⟩
    have hpairs : (actualEdgeSrc e = u ∧ actualEdgeDst e = v) ∨
        (actualEdgeSrc e = v ∧ actualEdgeDst e = u) := by
      apply Sym2.eq_iff.mp
      exact actualEdge_endpoints e
    have hdir : (actualEdgeSrc e,actualEdgeDst e) ∈ E ∨
        (actualEdgeDst e,actualEdgeSrc e) ∈ E := by
      rcases hpairs with ⟨hu,hv⟩ | ⟨hu,hv⟩
      · left; simpa [hu,hv] using he
      · right; simpa [hu,hv] using he
    have hnonzero := (actualSide_mod_boundary_support hinj hnoThree hnoFour hnoBoundary faces e).mpr hdir
    obtain ⟨i,hi⟩ := (hparity e).mp hnonzero
    have heq : s(u,v) = s(b i,b (finRotate n i)) := hi
    obtain hi | hi := Sym2.eq_iff.mp heq
    · exact ⟨i,Or.inl hi⟩
    · exact ⟨i,Or.inr ⟨hi.2,hi.1⟩⟩
  have hcover : ∀ i : Fin n, (b i,b (finRotate n i)) ∈ E ∨
      (b (finRotate n i),b i) ∈ E := by
    intro i
    let e : ActualEdge centers := ⟨s(b i,b (finRotate n i)),
      by simpa only [SimpleGraph.mem_edgeSet] using hadj i⟩
    have hnonzero : (∑ f ∈ faces, actualEdgeFaceBoundary f e) ≠ 0 :=
      (hparity e).mpr ⟨i,rfl⟩
    have hdir := (actualSide_mod_boundary_support hinj hnoThree hnoFour hnoBoundary faces e).mp hnonzero
    have hpairs : (actualEdgeSrc e = b i ∧ actualEdgeDst e = b (finRotate n i)) ∨
        (actualEdgeSrc e = b (finRotate n i) ∧ actualEdgeDst e = b i) := by
      apply Sym2.eq_iff.mp
      exact actualEdge_endpoints e
    rcases hpairs with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · simpa [hu,hv] using hdir
    · simpa [hu,hv,or_comm] using hdir
  rcases coherent_cycle_orientation hn b hb E hbal hrev hsupport hcover with hf | hr
  · left
    ext ⟨u,v⟩
    constructor
    · intro he
      obtain ⟨i,hi | hi⟩ := hsupport u v he
      · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Prod.ext hi.1.symm hi.2.symm⟩
      · have hreverse : (b (finRotate n i),b i) ∈ E := by simpa [hi.1,hi.2] using he
        exact False.elim (hrev _ _ (hf i) hreverse)
    · intro he
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
      simpa only [hi] using hf i
  · right
    ext ⟨u,v⟩
    constructor
    · intro he
      obtain ⟨i,hi | hi⟩ := hsupport u v he
      · have hforward : (b i,b (finRotate n i)) ∈ E := by simpa [hi.1,hi.2] using he
        exact False.elim (hrev _ _ (hr i) hforward)
      · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Prod.ext hi.2.symm hi.1.symm⟩
    · intro he
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
      simpa only [hi] using hr i

end
end DiskCovering.N20.Lower.Classification.SupportedCycle
