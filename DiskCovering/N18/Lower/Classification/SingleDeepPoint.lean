module

public import DiskCovering.N18.Lower.Classification.SupportExtractionInner

@[expose] public section

/-!
The omitted inner site is strictly inside the actual filled disk.

This strengthens membership in the finite III carrier to topological
interior. The proved frontier inclusion supplies the separation: a site
off the circle cannot lie on a circle segment, by actual general position.
The same site is the unique disk covering the origin and has no outer
neighbor. No Jordan theorem or independent origin-disk choice is assumed.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (PerturbationCurve blend cross length sqNorm vsub)

open scoped Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section

variable {R : ℝ} (P : StrictInput R)

theorem InnerCycle.site_not_carrier (C : InnerCycle P) (v : Vertex P)
    (hv : v∉C.vertices P) : P.diagram.center v∉C.carrier P := by
  intro h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  let a := C.vertex i
  let b := C.vertex (finRotate C.length i)
  have hab : a≠b := innerBoundary_ne P _ (C.edge_mem i)
  have hav : a≠v := by
    intro heq
    apply hv
    rw [← heq]
    exact C.vertex_mem P i
  have hbv : b≠v := by
    intro heq
    apply hv
    rw [← heq]
    exact C.vertex_mem P (finRotate C.length i)
  obtain ⟨t,_,_,ht⟩ := hull_pair_blend P hab hi
  apply P.diagram.general_position.no_three a b v hab hbv hav
  rw [← ht]
  dsimp [Geometry.Basic.PerturbationCurve.orientation,cross,vsub,blend]
  ring

namespace SupportedExtraction

variable (S : SupportedExtraction P)

theorem inner_site_mem_carrier (v : Vertex P) (hv : v∈P.innerSites) :
    P.diagram.center v∈filledCarrier P S.coeff := by
  obtain ⟨f,hf,hvf⟩ := (mem_fillingVertices _ _ _).1 (S.all_inner_selected P v hv)
  exact (mem_filledCarrier P S.coeff _).2
    ⟨f,hf,(site_in_face_iff P f v).2 hvf⟩

theorem origin_interior : (0,0)∈interior (filledCarrier P S.coeff) := by
  by_contra hn
  have hf : (0,0)∈frontier (filledCarrier P S.coeff) :=
    ⟨subset_closure (S.origin_mem P),hn⟩
  exact S.circle.origin_not_carrier P (S.frontier_subset_circle P hf)

theorem deep_interior (v : Vertex P) (hv : v∈P.innerSites)
    (hc : v∉S.circle.vertices P) :
    P.diagram.center v∈interior (filledCarrier P S.coeff) := by
  by_contra hn
  have hf : P.diagram.center v∈frontier (filledCarrier P S.coeff) :=
    ⟨subset_closure (S.inner_site_mem_carrier P v hv),hn⟩
  exact S.circle.site_not_carrier P v hc (S.frontier_subset_circle P hf)

/-- The unique omitted site, its strict physical position, its original
origin disk, and its absence of outer neighbors are bound in one statement. -/
theorem single_deep_location (hdeep : P.innerSites.card=S.circle.length+1) :
    ∃ v : Vertex P,
      v∈P.innerSites ∧ v∉S.circle.vertices P ∧
      P.diagram.center v∈interior (filledCarrier P S.coeff) ∧
      sqNorm (P.diagram.center v)≤P.rho^2 ∧
      (∀ w : Vertex P, sqNorm (P.diagram.center w)≤P.rho^2 → w=v) ∧
      (∀ w∈P.innerSites, w∉S.circle.vertices P → w=v) ∧
      (∀ a∈P.diagram.toPreparedCover.boundaryOwners, ¬(graph P).Adj v a) := by
  obtain ⟨v,hvf,hvo⟩ := S.selected_origin_site P
  have hv : v∈P.innerSites := S.origin.inner v hvf
  have hc : v∉S.circle.vertices P := by
    intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (not_lt_of_ge hvo) (S.deep_circle_no_origin P hdeep i)
  obtain ⟨o,ho,hunique⟩ := S.unique_deep_origin P hdeep
  have hvoeq : v=o := hunique v hvo
  have hcard : (P.innerSites\S.circle.vertices P).card=1 := by
    rw [Finset.card_sdiff_of_subset (S.circle.vertices_inner P),
      S.circle.vertices_card P,hdeep]
    omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hcard
  have hvz : v=z := by
    have h : v∈P.innerSites\S.circle.vertices P := Finset.mem_sdiff.mpr ⟨hv,hc⟩
    simpa only [hz,Finset.mem_singleton] using h
  refine ⟨v,hv,hc,S.deep_interior P v hv hc,hvo,?_,?_,
    S.deep_no_outer_neighbor P v hv hc⟩
  · intro w hw
    exact (hunique w hw).trans hvoeq.symm
  · intro w hw hnot
    have h : w∈P.innerSites\S.circle.vertices P := Finset.mem_sdiff.mpr ⟨hw,hnot⟩
    have hwz : w=z := by simpa only [hz,Finset.mem_singleton] using h
    exact hwz.trans hvz.symm

end SupportedExtraction


end
end DiskCovering.N18.Lower.Classification.ActualDisk
