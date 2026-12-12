module

public import DiskCovering.N26.Lower.B16.Uniform.Census
public import DiskCovering.N26.Lower.B16.Uniform.CoreLabels
public import DiskCovering.N26.Lower.Classification.ActualWord
public import DiskCovering.N26.Lower.Residual.StarFaces
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
meta import DiskCovering.N26.Lower.B16.Uniform.Census
meta import DiskCovering.N26.Lower.B16.Uniform.CoreLabels
meta import DiskCovering.N26.Lower.Classification.ActualWord
meta import DiskCovering.N26.Lower.Residual.StarFaces
meta import DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform.Census
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.CentralPatch.CentralPatchEuler DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
variable (A : Frame D.center D.rho D.boundary)

private theorem image_subset_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {φ : α → β} (hi : Function.Injective φ) (s t : Finset α) :
    s.image φ⊆t.image φ ↔ s⊆t := by
  constructor
  · intro h x hx
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem φ hx))
    exact hi he ▸ hy
  · exact Finset.image_subset_image

variable {A}
variable (s8 : A.rim.size=8) (ten : (originalBlock A.root).card=10)
variable (l : Label → Fin D.m) (il : Function.Injective l) (hl : Finset.univ.image l=originalBlock A.root)
variable (ho : ∀ i : Fin 8, l (innerIndex i)=A.rim.vertex (Fin.cast s8.symm i))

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
    rw [Finset.filter_image,incident]
    exact congrArg (fun t : Finset Face => t.image emb) (Finset.filter_congr (fun f _ =>
      ((finiteShape.2.1 e f).1).trans (image_subset_iff il (pair e) (triple f)).symm))
  rw [←allFaces l il hl,←hmap,Finset.card_image_of_injective _ inj]
  rfl

include il ho in
private theorem boundary_id (e : Edge) :
    rim e=true ↔ (pair e).image l ∈ boundaryPairs D.center (originalBlock A.root) := by
  have step (i : Fin 8) : Fin.cast s8.symm (finRotate 8 i) = finRotate A.rim.size (Fin.cast s8.symm i) :=
    DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate s8.symm i
  have labPair (i : Fin 8) :
      ({innerIndex i,innerIndex (finRotate 8 i)}:Finset Label).image l =
      {A.rim.vertex (Fin.cast s8.symm i),A.rim.vertex (finRotate A.rim.size (Fin.cast s8.symm i))} := by
    simp only [Finset.image_insert,Finset.image_singleton,ho,step]
  rw [boundaryPairs,A.rim.rim_complete,Finset.image_image]
  simp only [rim,decide_eq_true_eq,rimList,List.mem_ofFn,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨Fin.cast s8.symm i,?_⟩
    change ({_,_}:Finset (Fin D.m)) = (pair e).image l
    rw [←hi]
    exact (labPair i).symm
  · rintro ⟨j,hj⟩
    let i := Fin.cast s8 j
    refine ⟨i,(Finset.image_injective il) ?_⟩
    change ({innerIndex i,innerIndex (finRotate 8 i)}:Finset Label).image l = _
    have back : Fin.cast s8.symm i=j := Fin.ext rfl
    rw [labPair,back]
    exact hj

private theorem pair_two (e : Edge) : (pair e).card=2 := by
  have h : ∀ i : Edge, (pair i).card=2 := by native_decide
  exact h e

include il hl in
theorem incidence_for (r : Edge → Bool) (e : Edge)
    (eR : r e=true ↔ (pair e).image l∈boundaryPairs D.center (originalBlock A.root)) :
    Search.Good r (realFaces (A:=A) l) e := by
  let p := (pair e).image l
  have key := card_actual l il hl e
  by_cases he : p∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges D.center (originalBlock A.root)
  · have cert := original_edge_incidence D.normalizedCover A.root A.rootDeep A.deep
      (by have := A.nine; omega) p he
    cases h : r e with
    | false =>
      have hr : p∉boundaryPairs D.center (originalBlock A.root) := fun z => by
        have hit := eR.mpr z
        rw [h] at hit
        contradiction
      have c : count (realFaces (A:=A) l) e=2 := key.trans (cert.trans (ite_eq_right hr))
      rw [Search.Good,h]
      exact Or.inr c
    | true =>
      have hr : p∈boundaryPairs D.center (originalBlock A.root) := eR.mp h
      rw [Search.Good,h]
      exact key.trans (cert.trans (ite_eq_left hr))
  · have nr : r e=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact he (boundaryPairs_subset D.normalizedCover _ (eR.mp h))
    have empty : ((faceSets D.center (originalBlock A.root)).filter (fun f => p⊆f))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f h
      obtain ⟨ft,ps⟩ := Finset.mem_filter.mp h
      exact he (face_pair_mem_edges ft p ps (by rw [Finset.card_image_of_injective _ il,pair_two]))
    simp [Search.Good,nr,key,empty,p] at *

include il hl ho in
private theorem incidence (e : Edge) : goodCount (realFaces (A:=A) l) e :=
  incidence_for l il hl rim e (boundary_id s8 l il ho e)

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

include il hl in
theorem complete_triangle (f : Face)
    (sides : ∀ e∈edges f,0<count (realFaces (A:=A) l) e) : f∈realFaces (A:=A) l := by
  obtain ⟨a,b,c,hab,hac,hbc,eq⟩ := Finset.card_eq_three.mp (finiteShape.1 f).2
  have adj (i j : Label) (ne : i≠j) (hi : i∈triple f) (hj : j∈triple f) :
      VoronoiAdjacent D.center (l i) (l j) := by
    obtain ⟨e,he⟩ := finiteShape.2.2.2.2.1 ({i,j}:Finset Label) (Finset.card_pair ne)
    have contained : pair e⊆triple f := by
      rw [he,Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨hi,hj⟩
    exact (adjacent l il hl ne e he).mp (sides e ((finiteShape.2.1 e f).1.mpr contained))
  have ab := adj a b hab (by simp [eq]) (by simp [eq])
  have bc := adj b c hbc (by simp [eq]) (by simp [eq])
  have ca := adj c a hac.symm (by simp [eq]) (by simp [eq])
  have face := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
    D.normalizedCover D.prepared.private_points ab bc ca
  apply Finset.mem_filter.mpr
  refine ⟨by simp,Finset.mem_filter.mpr ⟨by simpa [eq] using face,?_⟩⟩
  intro v hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  exact labeled_mem l hl i

include il hl in
theorem degree_of_deep (full : originalBlock A.root=interiorSites D.center)
    (v : Label) (deep : l v∈deepSites D.center) : 4≤degree (realFaces (A:=A) l) v := by
  have inQ := labeled_mem l hl v
  have four := interior_degree_at_least_four D.normalizedCover D.prepared.private_points (l v)
    (mem_interiorSites.mp (originalBlock_subset A.root inQ))
  let F := realFaces (A:=A) l
  let used := (List.finRange 45).filter (fun e => decide (v∈pair e ∧ 0<count F e))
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
  have eq : used.toFinset.card=used.length := List.toFinset_card_of_nodup ((List.nodup_finRange 45).filter _)
  exact four.trans (bound.trans_eq eq)

include il hl ho in
private theorem deep_degree (full : originalBlock A.root=interiorSites D.center)
    (v : Label) (off : 8≤v.val) : 4≤degree (realFaces (A:=A) l) v := by
  have inQ := labeled_mem l hl v
  have deep : l v∈deepSites D.center := by
    refine Finset.mem_sdiff.mpr ⟨originalBlock_subset A.root inQ,?_⟩
    intro hs
    have hr : l v∈Finset.univ.image A.rim.vertex := by rw [A.rim.vertex_image]; exact Finset.mem_inter.mpr ⟨inQ,hs⟩
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hr
    let j := Fin.cast s8 i
    have hj : l (innerIndex j)=l v := by simpa [j] using (ho j).trans (by simpa [j] using he)
    have hh := congrArg Fin.val (il hj)
    change j.val=v.val at hh
    omega
  exact degree_of_deep l il hl full v deep

/-- At a ten-site root block with eight cyclic shell vertices, the physical
    diagram supplies a ten-face set satisfying every predicate of the census.
    Neither an encoded central triangulation nor a finite domain index is given. -/
theorem actual_shape (A : Frame D.center D.rho D.boundary) (hm : D.m=26) (hb : D.B=16)
    (ten : (originalBlock A.root).card=10) (s8 : A.rim.size=8) :
    ∃ l : Label → Fin D.m, Function.Injective l ∧ Finset.univ.image l=originalBlock A.root ∧
      (∀ i : Fin 8, l (innerIndex i)=A.rim.vertex (Fin.cast s8.symm i)) ∧
      Shape (realFaces (A:=A) l) := by
  obtain ⟨l,il,hl,ho⟩ := labelsForRim A (finCongr s8.symm) ten
  have full : originalBlock A.root=interiorSites D.center := by
    have budget := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
    change D.B+(interiorSites D.center).card=D.m at budget
    exact Finset.eq_of_subset_of_card_le (originalBlock_subset A.root) (by omega)
  refine ⟨l,il,hl,ho,?_,incidence s8 l il hl ho,complete_triangle l il hl,
    deep_degree s8 l il hl ho full 8 (by decide),deep_degree s8 l il hl ho full 9 (by decide)⟩
  have card := congrArg Finset.card (allFaces l il hl)
  have injective : Function.Injective (fun f : Face => (triple f).image l) :=
    (Finset.image_injective il).comp finiteShape.2.2.2.1
  rw [Finset.card_image_of_injective _ injective] at card
  have faces := A.faces
  omega

theorem actual_orbit (A : Frame D.center D.rho D.boundary) (hm : D.m=26) (hb : D.B=16)
    (ten : (originalBlock A.root).card=10) (s8 : A.rim.size=8) :
    ∃ (l : Label → Fin D.m) (g : Action), Function.Injective l ∧ Finset.univ.image l=originalBlock A.root ∧
      (∀ i : Fin 8, l (innerIndex i)=A.rim.vertex (Fin.cast s8.symm i)) ∧
      g.reverse=false ∧ encoded g (realFaces (A:=A) l)∈coreOptions ∧
      ∀ i : Face, (encoded g (realFaces (A:=A) l)).testBit i.val=true ↔
        ∃ f : Face, (triple f).image l∈faceSets D.center (originalBlock A.root) ∧ triple i=moved g f := by
  obtain ⟨l,il,hl,ho,hs⟩ := actual_shape A hm hb ten s8
  obtain ⟨g,_,forward,hg⟩ := orbit_of_shape hs
  exact ⟨l,g,il,hl,ho,forward,hg,fun i => by simpa [realFaces] using moved_faces g (realFaces (A:=A) l) i⟩

end
end DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform.Census
