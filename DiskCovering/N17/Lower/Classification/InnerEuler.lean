module

public import DiskCovering.N17.Lower.Classification.BranchCounts
public import DiskCovering.N17.Lower.Classification.InnerFilling
public import DiskCovering.Geometry.FiniteComplex.FiniteSubcomplexFilling

@[expose] public section

/-! The actual inner complex has Euler characteristic one.

A supported Hamiltonian cycle makes the original inner graph connected.
The preceding III-only filling theorem identifies its entire F₂ cycle
space with the independent original III face boundaries.  The dimension
identity gives Euler directly, retaining all original labels.
-/

namespace DiskCovering.N17.Lower.Classification
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi
open Geometry.FiniteComplex.FiniteCycleFilling
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators Classical

noncomputable section

namespace PreparedCover
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {ρ : ℝ} (G : PreparedCover ρ)

abbrev InnerVertex := {v : Fin 17 // G.InnerSite v}
abbrev InnerFace := {f : G.Face // f ∈ innerVoronoiFaces G.centers}

def FaceEdge (e : ActualEdge G.centers) : Prop :=
  ∃ f : G.Face, f ∈ innerVoronoiFaces G.centers ∧ e.val ∈ f.linkTriangle.edges

theorem face_edge_inner {e : ActualEdge G.centers} (he : G.FaceEdge e) :
    G.InnerEdge e := by
  obtain ⟨f,hf,he⟩ := he
  have hs : actualEdgeSrc e ∈ e.val := (actualEdge_mem e _).mp (Or.inl rfl)
  have hd : actualEdgeDst e ∈ e.val := (actualEdge_mem e _).mp (Or.inr rfl)
  have hsf : actualEdgeSrc e ∈ f.val := by
    rw [← f.linkTriangle_vertices]
    exact f.linkTriangle.edge_endpoint_mem he hs
  have hdf : actualEdgeDst e ∈ f.val := by
    rw [← f.linkTriangle_vertices]
    exact f.linkTriangle.edge_endpoint_mem he hd
  exact ⟨(G.inner_face_iff f).mp hf _ hsf,(G.inner_face_iff f).mp hf _ hdf⟩

theorem inner_vertex_card : Fintype.card G.InnerVertex = G.innerCount := by
  have heq : G.InnerVertex ≃ ↥((unitBoundaryCells G.centers)ᶜ) :=
    { toFun := fun v => ⟨v.val,Finset.mem_compl.mpr v.property⟩
      invFun := fun v => ⟨v.val,Finset.mem_compl.mp v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq,Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
  rw [← G.boundary.count_eq_boundary_card]
  rfl

end PreparedCover

namespace SupportedCycle
open Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

def innerVertex (i : Fin S.cycle.length) : G.InnerVertex :=
  ⟨S.cycle.vertex i,S.vertex_inner i⟩

def actualEdge (i : Fin S.cycle.length) : ActualEdge G.centers := by
  refine ⟨s(S.cycle.vertex i,S.cycle.vertex (finRotate S.cycle.length i)),?_⟩
  simp only [SimpleGraph.mem_edgeSet]
  have hkeep := Finset.mem_filter.mp (S.cycle.edge_mem i)
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp hkeep.1
  obtain ⟨hne,_,_,_,hu,hv,_,_⟩ := f.positive_edge_side
    G.normalized.no_three_collinear _ hef
  exact ⟨hne,f.witness,G.face_witness_cell f _ hu,G.face_witness_cell f _ hv⟩

theorem actualEdge_face (i : Fin S.cycle.length) : G.FaceEdge (S.actualEdge i) := by
  have hkeep := Finset.mem_filter.mp (S.cycle.edge_mem i)
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp hkeep.1
  obtain ⟨hne,_,_,_,hu,hv,_,_⟩ := f.positive_edge_side
    G.normalized.no_three_collinear _ hef
  refine ⟨f,hf,?_⟩
  exact (f.linkTriangle_edge _ _).mpr ⟨hne,hu,hv⟩

theorem actualEdge_inner (i : Fin S.cycle.length) : G.InnerEdge (S.actualEdge i) :=
  G.face_edge_inner (S.actualEdge_face i)

/-- The same Hamiltonian cycle proves connectivity for any original edge
restriction containing its edges and using only inner endpoints. -/
theorem restricted_label_connected (pe : ActualEdge G.centers → Prop)
    (hends : ∀ e, pe e → G.InnerEdge e)
    (hcycle : ∀ i, pe (S.actualEdge i)) :
    LabelConnected
      (restrictedSrc (@actualEdgeSrc 17 G.centers) (@actualEdgeDst 17 G.centers)
        G.InnerSite pe hends)
      (restrictedDst (@actualEdgeSrc 17 G.centers) (@actualEdgeDst 17 G.centers)
        G.InnerSite pe hends) := by
  intro label hedge u v
  let src := restrictedSrc (@actualEdgeSrc 17 G.centers) (@actualEdgeDst 17 G.centers)
    G.InnerSite pe hends
  let dst := restrictedDst (@actualEdgeSrc 17 G.centers) (@actualEdgeDst 17 G.centers)
    G.InnerSite pe hends
  have hstep (i : Fin S.cycle.length) :
      label (S.innerVertex i) = label (S.innerVertex (finRotate S.cycle.length i)) := by
    let e : {e : ActualEdge G.centers // pe e} := ⟨S.actualEdge i,hcycle i⟩
    have hp : s(actualEdgeSrc e.val,actualEdgeDst e.val) =
        s(S.cycle.vertex i,S.cycle.vertex (finRotate S.cycle.length i)) :=
      actualEdge_endpoints e.val
    have h := hedge e
    change label (src e) = label (dst e) at h
    rcases Sym2.eq_iff.mp hp with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · have hs' : src e = S.innerVertex i := Subtype.ext hs
      have hd' : dst e = S.innerVertex (finRotate S.cycle.length i) := Subtype.ext hd
      simpa only [hs',hd'] using h
    · have hs' : src e = S.innerVertex (finRotate S.cycle.length i) := Subtype.ext hs
      have hd' : dst e = S.innerVertex i := Subtype.ext hd
      simpa only [hs',hd'] using h.symm
  let zero : Fin S.cycle.length := ⟨0,S.cycle.length_pos⟩
  have hseq : ∀ k : ℕ, label (S.innerVertex zero) =
      label (S.innerVertex ((finRotate S.cycle.length)^[k] zero)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simpa only [Function.iterate_succ_apply'] using
        ih.trans (hstep ((finRotate S.cycle.length)^[k] zero))
  have hall (i : Fin S.cycle.length) : label (S.innerVertex zero) = label (S.innerVertex i) := by
    have hi : (finRotate S.cycle.length)^[i.val] zero = i := by
      apply Fin.ext
      rw [finRotate_iterate_val]
      simp [zero,Nat.mod_eq_of_lt i.isLt]
    simpa only [hi] using hseq i.val
  obtain ⟨i,hi⟩ := S.all_inner_sites u.val u.property
  obtain ⟨j,hj⟩ := S.all_inner_sites v.val v.property
  have hi' : S.innerVertex i = u := Subtype.ext hi
  have hj' : S.innerVertex j = v := Subtype.ext hj
  rw [← hi',← hj']
  exact (hall i).symm.trans (hall j)

/- Euler for the actual inner edge restriction, with the complete III
face family unchanged.  It applies both to all II edges and to the union
of the III face edges. -/
include S in
theorem inner_euler_for (pe : ActualEdge G.centers → Prop) [DecidablePred pe]
    (hends : ∀ e, pe e → G.InnerEdge e)
    (hfaces : ∀ e, G.FaceEdge e → pe e) :
    Fintype.card G.InnerFace + G.innerCount = Fintype.card {e // pe e} + 1 := by
  have : Nonempty G.InnerVertex := ⟨S.innerVertex ⟨0,S.cycle.length_pos⟩⟩
  have h := restricted_euler (@actualEdgeSrc 17 G.centers) (@actualEdgeDst 17 G.centers)
    actualEdge_ne actualEdgeFaceBoundary
    (actualFaceBoundary_independent G.normalized.distinct G.normalized.no_three_collinear
      G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter)
    (actualFaceBoundary_closed G.normalized.no_three_collinear)
    G.InnerSite pe (fun f : G.Face => f ∈ innerVoronoiFaces G.centers) hends
    (by
      intro f hf e he
      have hnot : e.val ∉ f.linkTriangle.edges := fun hedge => he (hfaces e ⟨f,hf,hedge⟩)
      simp [actualEdgeFaceBoundary,hnot])
    (S.restricted_label_connected pe hends (fun i => hfaces _ (S.actualEdge_face i)))
    (by
      intro z hz hs
      have hsII : ∀ e, ¬ G.InnerEdge e → z e = 0 := by
        intro e he
        exact hs e (fun hep => he (hends e hep))
      obtain ⟨c,hc,_⟩ := G.inner_cycle_filling z hz hsII
      exact ⟨c,hc⟩)
  simpa only [DiskCovering.N17.Lower.Classification.PreparedCover.InnerFace,Fintype.card_coe,G.inner_vertex_card] using h

include S in
theorem inner_euler :
    Fintype.card G.InnerFace + G.innerCount =
      Fintype.card {e : ActualEdge G.centers // G.InnerEdge e} + 1 :=
  S.inner_euler_for G.InnerEdge (fun _ h => h) (fun _ h => G.face_edge_inner h)

include S in
theorem face_edge_euler :
    Fintype.card G.InnerFace + G.innerCount =
      Fintype.card {e : ActualEdge G.centers // G.FaceEdge e} + 1 :=
  S.inner_euler_for G.FaceEdge (fun _ h => G.face_edge_inner h) (fun _ h => h)

/- Every genuine II edge occurs in an actual III face.  The two inner
Euler identities have the same vertex and face counts, so the original
edge inclusion is surjective. -/
include S in
theorem inner_edge_has_face (e : ActualEdge G.centers) (he : G.InnerEdge e) :
    G.FaceEdge e := by
  let f : {e : ActualEdge G.centers // G.FaceEdge e} →
      {e : ActualEdge G.centers // G.InnerEdge e} :=
    fun a => ⟨a.val,G.face_edge_inner a.property⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    simpa only [f] using congrArg
      (fun e : {e : ActualEdge G.centers // G.InnerEdge e} => e.val) hab
  have hcard : Fintype.card {e : ActualEdge G.centers // G.FaceEdge e} =
      Fintype.card {e : ActualEdge G.centers // G.InnerEdge e} := by
    have h₁ := S.inner_euler
    have h₂ := S.face_edge_euler
    omega
  have himage : Finset.univ.image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_image_of_injective _ hinj]
    simpa only [Finset.card_univ] using hcard.symm.le
  have hmem : (⟨e,he⟩ : {e : ActualEdge G.centers // G.InnerEdge e}) ∈
      Finset.univ.image f := by rw [himage]; exact Finset.mem_univ _
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hmem
  have heq : a.val = e := congrArg Subtype.val ha
  exact heq ▸ a.property

end SupportedCycle
end
end DiskCovering.N17.Lower.Classification
