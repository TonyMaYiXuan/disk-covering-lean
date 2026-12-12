module

public import DiskCovering.N26.Lower.B15.Core.Finite
public import DiskCovering.N26.Lower.Residual.StarFaces
public import DiskCovering.N26.Lower.Minimality.CoreChart
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
meta import DiskCovering.N26.Lower.B15.Core.Finite
meta import DiskCovering.N26.Lower.Residual.StarFaces
meta import DiskCovering.N26.Lower.Minimality.CoreChart

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Core.Residual.B15Core
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.CentralPatch.CentralPatchEuler DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N26.Lower.Minimality
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Frame D.center D.rho D.boundary)

private theorem image_subset_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {φ : α → β} (hi : Function.Injective φ) (s t : Finset α) :
    s.image φ⊆t.image φ ↔ s⊆t := by
  constructor
  · intro h x hx
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem φ hx))
    exact hi he ▸ hy
  · exact Finset.image_subset_image

variable {A}
variable (l : Label → Fin D.m) (il : Function.Injective l) (hl : Finset.univ.image l=originalBlock A.root)

def realFaces : Finset Face :=
  Finset.univ.filter (fun f => (triple f).image l∈faceSets D.center (originalBlock A.root))

include hl in
private theorem preimage (x : Finset (Fin D.m)) (hx : x⊆originalBlock A.root) :
    ∃ s : Finset Label, s.image l=x := by
  refine ⟨Finset.univ.filter (fun i => l i∈x),?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hu).2
  · intro hv
    have hux := hx hv
    rw [←hl] at hux
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hux
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨by simp,hv⟩,rfl⟩

include il hl in
theorem allFaces :
    (realFaces (A:=A) l).image (fun f => (triple f).image l)=faceSets D.center (originalBlock A.root) := by
  ext x
  constructor
  · intro hm
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hm
    exact (Finset.mem_filter.mp hf).2
  · intro hx
    obtain ⟨s,hs⟩ := preimage l hl x (Finset.mem_filter.mp hx).2
    have ch := DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_card_three hx
    rw [←hs,Finset.card_image_of_injective _ il] at ch
    obtain ⟨f,hf⟩ := finiteShape.2.2.2.2.2 s ch
    exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨by simp,by simpa [hf,hs] using hx⟩,by rw [hf,hs]⟩

include il hl in
theorem card_actual (e : Edge) : count (realFaces (A:=A) l) e =
    ((faceSets D.center (originalBlock A.root)).filter (fun f => (pair e).image l⊆f)).card := by
  let emb := fun f : Face => (triple f).image l
  have inj : Function.Injective emb := (Finset.image_injective il).comp finiteShape.2.2.2.1
  have hmap : (incident (realFaces (A:=A) l) e).image emb =
      ((realFaces (A:=A) l).image emb).filter (fun f => (pair e).image l⊆f) := by
    rw [Finset.filter_image]
    apply congrArg (Finset.image emb)
    unfold incident
    exact Finset.filter_congr (fun f _ =>
      ((finiteShape.2.1 e f).1).trans (image_subset_iff il (pair e) (triple f)).symm)
  rw [←allFaces l il hl,←hmap,Finset.card_image_of_injective _ inj]
  rfl

private theorem pair_two (e : Edge) : (pair e).card=2 := by
  have h : ∀ i : Edge, (pair i).card=2 := by native_decide
  exact h e

include il hl in
theorem incidence_for (r : Edge → Bool) (e : Edge)
    (eR : r e=true ↔ (pair e).image l∈boundaryPairs D.center (originalBlock A.root)) :
    Good r (realFaces (A:=A) l) e := by
  let p := (pair e).image l
  have key := card_actual l il hl e
  by_cases he : p∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges D.center (originalBlock A.root)
  · have cert := original_edge_incidence D.normalizedCover A.root A.rootDeep A.deep
      (by have := A.nine; omega) p he
    by_cases h : r e=true
    · have hr : p∈boundaryPairs D.center (originalBlock A.root) := eR.mp h
      rw [Good,ite_eq_left h,key]
      exact cert.trans (ite_eq_left hr)
    · have hr : p∉boundaryPairs D.center (originalBlock A.root) := fun z => h (eR.mpr z)
      rw [Good,ite_eq_right h,key]
      exact Or.inr (cert.trans (ite_eq_right hr))
  · have nr : r e=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact he (boundaryPairs_subset D.normalizedCover _ (eR.mp h))
    have empty : ((faceSets D.center (originalBlock A.root)).filter (fun f => p⊆f))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f h
      obtain ⟨ft,ps⟩ := Finset.mem_filter.mp h
      exact he (face_pair_mem_edges ft p ps (by rw [Finset.card_image_of_injective _ il,pair_two]))
    simp [Good,nr,key,empty,p] at *

include hl in
theorem labeled_mem (i : Label) : l i∈originalBlock A.root := by
  rw [←hl]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

include il hl in
theorem adjacent {i j : Label} (ne : i≠j) (e : Edge) (ep : pair e={i,j}) :
    0<count (realFaces (A:=A) l) e ↔ VoronoiAdjacent D.center (l i) (l j) := by
  rw [card_actual l il hl,Finset.card_pos]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨hc,hs⟩ := Finset.mem_filter.mp hf
    let g : VoronoiFace D.center := ⟨f,(Finset.mem_filter.mp hc).1⟩
    rw [ep] at hs
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover g (il.ne ne)
      (hs (by simp)) (hs (by simp))
  · intro ha
    obtain ⟨f,hi,hj,sub⟩ := DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_edge_has_face D.normalizedCover A.root
      A.rootDeep A.deep (by have := A.nine; omega) (labeled_mem l hl i) (labeled_mem l hl j) ha
    exact ⟨f.val,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨f.property,sub⟩,by
      rw [ep]; simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hi,hj]⟩⟩

set_option maxRecDepth 4096 in
include il hl in
theorem complete_triangle (f : Face)
    (sides : ∀ e∈edges f,0<count (realFaces (A:=A) l) e) : f∈realFaces (A:=A) l := by
  obtain ⟨a,b,c,hab,hac,hbc,eq⟩ := Finset.card_eq_three.mp (finiteShape.1 f).2
  have adj (i j : Label) (ne : i≠j) (hi : i∈triple f) (hj : j∈triple f) :
      VoronoiAdjacent D.center (l i) (l j) := by
    obtain ⟨e,he⟩ := finiteShape.2.2.2.2.1 ({i,j}:Finset Label) (Finset.card_pair ne)
    have contained : pair e⊆triple f := by
      rw [he]
      exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
    exact (adjacent l il hl ne e he).mp (sides e ((finiteShape.2.1 e f).1.mpr contained))
  have ab := adj a b hab (by simp [eq]) (by simp [eq])
  have bc := adj b c hbc (by simp [eq]) (by simp [eq])
  have ca := adj c a hac.symm (by simp [eq]) (by simp [eq])
  have face := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
    D.normalizedCover D.prepared.private_points ab bc ca
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
  · rw [eq,Finset.image_insert,Finset.image_insert,Finset.image_singleton]
    exact face
  · intro v hv
    have image : v∈(triple f).image l := hv
    obtain ⟨i,_,eq'⟩ := Finset.mem_image.mp image
    rw [←eq']
    exact labeled_mem l hl i

include il hl in
theorem degree_of_deep (full : originalBlock A.root=interiorSites D.center)
    (v : Label) (deep : l v∈deepSites D.center) : 4≤degree (realFaces (A:=A) l) v := by
  have inQ := labeled_mem l hl v
  have four := interior_degree_at_least_four D.normalizedCover D.prepared.private_points (l v)
    (mem_interiorSites.mp (originalBlock_subset A.root inQ))
  let F := realFaces (A:=A) l
  let used := (List.finRange 55).filter (fun e => decide (v∈pair e ∧ 0<count F e))
  have choose_edge (a : Fin D.m) (ha : a∈neighbors D.center (l v)) :
      ∃ e∈used, (pair e).image l={l v,a} := by
    have adj := mem_neighbors.mp ha
    have ai := DiskCovering.N26.Lower.Residual.Star.deep_neighbor_interior deep adj
    have haQ : a∈Finset.univ.image l := by rw [hl,full]; exact mem_interiorSites.mpr ai
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp haQ
    have nv : v≠u := fun h => adj.1 ((congrArg l h).trans hu)
    obtain ⟨e,he⟩ := finiteShape.2.2.2.2.1 ({v,u}:Finset Label) (Finset.card_pair nv)
    have c := (adjacent l il hl nv e he).mpr (by simpa [hu] using adj)
    exact ⟨e,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ⟨by simp [he],c⟩⟩,by simp [he,hu]⟩
  let hit (a : Fin D.m) := if h : a∈neighbors D.center (l v) then (choose_edge a h).choose else 0
  have get {a : Fin D.m} (ha : a∈neighbors D.center (l v)) :
      hit a∈used.toFinset ∧ (pair (hit a)).image l={l v,a} := by
    simp only [hit,dite_eq_left ha,List.mem_toFinset]
    exact (choose_edge a ha).choose_spec
  have bound := Finset.card_le_card_of_injOn hit (fun a ha => (get ha).1) (by
    intro a ha b hb he
    have eq := ((get ha).2.symm.trans (congrArg (fun i => (pair i).image l) he)).trans (get hb).2
    have hm : a∈({l v,b}:Finset (Fin D.m)) := eq ▸ (by simp : a∈({l v,a}:Finset (Fin D.m)))
    exact (Finset.mem_insert.mp hm).resolve_left (mem_neighbors.mp ha).1.symm |> Finset.mem_singleton.mp)
  have eq : used.toFinset.card=used.length := List.toFinset_card_of_nodup ((List.nodup_finRange 55).filter _)
  exact four.trans (bound.trans_eq eq)

end
end DiskCovering.N26.Lower.B15.Core.Residual.B15Core
