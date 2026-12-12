module

public import DiskCovering.N27.Lower.Classification.ActualOuterFaceTransport

@[expose] public section

/-! Construct the finite sector face table FROM original Voronoi faces.
This file supplies both directions of the face correspondence and chooses
the nonzero coefficients of the same global F₂ filling. No abstract face
table or orientation is an input. -/
namespace DiskCovering.N27.Lower.Classification.ActualSectorFaceData

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open DiskCovering.N27.Lower.Classification.SupportRunOrder DiskCovering.N27.Lower.Classification.ActualSectorFilling DiskCovering.N27.Lower.Classification.ActualOuterFaceTransport
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)
variable (L : ActualSupportLift C D) (j : Fin D.size)

abbrev N := DiskCovering.N27.Lower.Classification.ActualSectorLabels.count C D L j
abbrev label := DiskCovering.N27.Lower.Classification.ActualSectorLabels.site C D L j
abbrev graph := DiskCovering.N27.Lower.Classification.ActualSectorLabels.actualGraph C D L j

def triangles : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Faces (N C D L j) := DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangles (graph C D L j)

theorem graph_edge_real (e : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge (N C D L j)) (he : e ∈ graph C D L j) :
    VoronoiAdjacent C.centers (label C D L j e.1) (label C D L j e.2) :=
  ((DiskCovering.N27.Lower.Classification.ActualSectorLabels.actualGraph_edge C D L j e).mp he).2

def face (t : ↥(triangles C D L j)) : C.Face :=
  (cliques_have_original_faces C (label C D L j) (graph C D L j)
    (graph_edge_real C D L j) t.val t.property).choose

theorem face_labels (t : ↥(triangles C D L j)) :
    (face C D L j t).val =
      {label C D L j t.val.1,label C D L j t.val.2.1,label C D L j t.val.2.2} :=
  (cliques_have_original_faces C (label C D L j) (graph C D L j)
    (graph_edge_real C D L j) t.val t.property).choose_spec

theorem face_injective : Function.Injective (face C D L j) :=
  labeled_faces_injective C (label C D L j) (DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_injective C D L j)
    (triangles C D L j)
    (fun _ ht => ⟨((Finset.mem_filter.mp ht).2).1,((Finset.mem_filter.mp ht).2).2.1⟩)
    (face C D L j) (face_labels C D L j)

theorem face_subset_carrier (t : ↥(triangles C D L j)) :
    (face C D L j t).val ⊆ carrier C D L j := by
  rw [face_labels]
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact ⟨DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_mem C D L j _,DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_mem C D L j _,
    DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_mem C D L j _⟩

def indices (f : C.Face) : Finset (Fin (N C D L j)) :=
  Finset.univ.filter (fun i => label C D L j i ∈ f.val)

theorem indices_image (f : C.Face) (hf : f.val ⊆ carrier C D L j) :
    (indices C D L j f).image (label C D L j) = f.val := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hi).2
  · intro hv
    obtain ⟨i,hi⟩ := DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_surjective C D L j v (hf hv)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by simpa only [hi] using hv⟩,hi⟩

theorem indices_card (f : C.Face) (hf : f.val ⊆ carrier C D L j) :
    (indices C D L j f).card = 3 := by
  rw [←Finset.card_image_of_injective _ (DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_injective C D L j),
    indices_image C D L j f hf]
  exact f.card

def indexLabels (f : C.Face) (hf : f.val ⊆ carrier C D L j) : Fin 3 ↪o Fin (N C D L j) :=
  (indices C D L j f).orderEmbOfFin (indices_card C D L j f hf)

theorem indexLabels_mem (f : C.Face) (hf : f.val ⊆ carrier C D L j) (i : Fin 3) :
    label C D L j (indexLabels C D L j f hf i) ∈ f.val :=
  (Finset.mem_filter.mp ((indices C D L j f).orderEmbOfFin_mem
    (indices_card C D L j f hf) i)).2

def index (f : C.Face) (hf : f.val ⊆ carrier C D L j) : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Triangle (N C D L j) :=
  (indexLabels C D L j f hf 0,indexLabels C D L j f hf 1,indexLabels C D L j f hf 2)

theorem index_ordered (f : C.Face) (hf : f.val ⊆ carrier C D L j) :
    Ordered (index C D L j f hf) := by
  exact ⟨(indexLabels C D L j f hf).strictMono (by decide),
    (indexLabels C D L j f hf).strictMono (by decide)⟩

theorem index_face_labels (f : C.Face) (hf : f.val ⊆ carrier C D L j) :
    f.val = {label C D L j (index C D L j f hf).1,
      label C D L j (index C D L j f hf).2.1,
      label C D L j (index C D L j f hf).2.2} := by
  let φ := label C D L j
  have hφ := DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_injective C D L j
  have hi := index_ordered C D L j f hf
  exact f.eq_three_members (hφ.ne hi.1.ne) (hφ.ne (hi.1.trans hi.2).ne)
    (hφ.ne hi.2.ne) (indexLabels_mem C D L j f hf 0)
    (indexLabels_mem C D L j f hf 1) (indexLabels_mem C D L j f hf 2)

theorem index_mem_triangles (f : C.Face) (hf : f.val ⊆ carrier C D L j) :
    index C D L j f hf ∈ triangles C D L j := by
  let t := index C D L j f hf
  have ht := index_ordered C D L j f hf
  have hφ := DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_injective C D L j
  have hab : VoronoiAdjacent C.centers (label C D L j t.1) (label C D L j t.2.1) :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f (hφ.ne ht.1.ne)
      (indexLabels_mem C D L j f hf 0) (indexLabels_mem C D L j f hf 1)
  have hbc : VoronoiAdjacent C.centers (label C D L j t.2.1) (label C D L j t.2.2) :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f (hφ.ne ht.2.ne)
      (indexLabels_mem C D L j f hf 1) (indexLabels_mem C D L j f hf 2)
  have hac : VoronoiAdjacent C.centers (label C D L j t.1) (label C D L j t.2.2) :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f (hφ.ne (ht.1.trans ht.2).ne)
      (indexLabels_mem C D L j f hf 0) (indexLabels_mem C D L j f hf 2)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,ht.1,ht.2,?_⟩
  intro e he
  simp only [DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangleEdges,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · apply (DiskCovering.N27.Lower.Classification.ActualSectorLabels.actualGraph_edge C D L j _).mpr
    simpa only [DiskCovering.N27.Lower.Classification.OuterFanGrammar.edge,min_eq_left ht.1.le,max_eq_right ht.1.le] using
      And.intro ht.1 hab
  · apply (DiskCovering.N27.Lower.Classification.ActualSectorLabels.actualGraph_edge C D L j _).mpr
    simpa only [DiskCovering.N27.Lower.Classification.OuterFanGrammar.edge,min_eq_left ht.2.le,max_eq_right ht.2.le] using
      And.intro ht.2 hbc
  · apply (DiskCovering.N27.Lower.Classification.ActualSectorLabels.actualGraph_edge C D L j _).mpr
    simpa only [DiskCovering.N27.Lower.Classification.OuterFanGrammar.edge,min_eq_left (ht.1.trans ht.2).le,
      max_eq_right (ht.1.trans ht.2).le] using And.intro (ht.1.trans ht.2) hac

theorem face_index (f : C.Face) (hf : f.val ⊆ carrier C D L j) :
    face C D L j ⟨index C D L j f hf,index_mem_triangles C D L j f hf⟩ = f := by
  apply Subtype.ext
  exact (face_labels C D L j _).trans (index_face_labels C D L j f hf).symm

/-- The concrete finite table selected by the original nonzero F₂
coefficients. It has neither arbitrary triangles nor chosen witnesses. -/
def selected : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Faces (N C D L j) :=
  (triangles C D L j).filter (fun t =>
    if ht : t ∈ triangles C D L j then
      (filling C D L j).coeff (face C D L j ⟨t,ht⟩) ≠ 0 else False)

theorem selected_subset : selected C D L j ⊆ triangles C D L j := Finset.filter_subset _ _

theorem mem_selected (t : ↥(triangles C D L j)) :
    t.val ∈ selected C D L j ↔ (filling C D L j).coeff (face C D L j t) ≠ 0 := by
  simp only [selected,Finset.mem_filter,t.property,dite_eq_left,true_and]

theorem selected_complete
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (f : C.Face) (hcoef : (filling C D L j).coeff f ≠ 0) :
    ∃ t : ↥(triangles C D L j), t.val ∈ selected C D L j ∧ face C D L j t = f := by
  have hf := filled_face_subset_carrier C D L j hp ha hdeep f hcoef
  let t : ↥(triangles C D L j) :=
    ⟨index C D L j f hf,index_mem_triangles C D L j f hf⟩
  have he : face C D L j t = f := face_index C D L j f hf
  exact ⟨t,(mem_selected C D L j t).mpr (by simpa only [he] using hcoef),he⟩

theorem selected_orientable : DiskCovering.N27.Lower.Classification.OuterFanGrammar.orientable (selected C D L j) = true :=
  actual_clique_subset_orientable C (label C D L j) (DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_injective C D L j)
    (graph C D L j) (graph_edge_real C D L j) (selected C D L j) (selected_subset C D L j)

/-- Exact cardinality transport, including an arbitrary original-face
predicate. It applies both to all original carrier faces and to precisely
the nonzero coefficients of the original filling. -/
theorem predicate_pair_count (P : C.Face → Prop) [DecidablePred P]
    (S : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Faces (N C D L j)) (hS : S ⊆ triangles C D L j)
    (hmem : ∀ t : ↥(triangles C D L j), t.val ∈ S ↔ P (face C D L j t))
    (e : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge (N C D L j)) (he : e.1 < e.2) :
    DiskCovering.N27.Lower.Classification.OuterFanGrammar.count S e =
      (Finset.univ.filter (fun f : C.Face => label C D L j e.1 ∈ f.val ∧
        label C D L j e.2 ∈ f.val ∧ f.val ⊆ carrier C D L j ∧ P f)).card := by
  let T := S.filter (fun t => e ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangleEdges t)
  let Q := Finset.univ.filter (fun f : C.Face => label C D L j e.1 ∈ f.val ∧
    label C D L j e.2 ∈ f.val ∧ f.val ⊆ carrier C D L j ∧ P f)
  let lift (t : ↥T) : ↥(triangles C D L j) := ⟨t.val,hS (Finset.mem_filter.mp t.property).1⟩
  have memQ (t : ↥T) : face C D L j (lift t) ∈ Q := by
    have ht := (Finset.mem_filter.mp (lift t).property).2
    have hv := original_face_contains_edge C (label C D L j) t.val ⟨ht.1,ht.2.1⟩
      (face C D L j (lift t)) (face_labels C D L j (lift t)) e
      (Finset.mem_filter.mp t.property).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv.1,hv.2,
      face_subset_carrier C D L j (lift t),
      (hmem (lift t)).mp (Finset.mem_filter.mp t.property).1⟩
  let f : ↥T → ↥Q := fun t => ⟨face C D L j (lift t),memQ t⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hh := face_injective C D L j (congrArg (fun x : ↥Q => x.val) hab)
    exact Subtype.ext (congrArg (fun x : ↥(triangles C D L j) => x.val) hh)
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨ha,hb,hqC,hP⟩ := (Finset.mem_filter.mp q.property).2
    let t : ↥(triangles C D L j) :=
      ⟨index C D L j q.val hqC,index_mem_triangles C D L j q.val hqC⟩
    have htface : face C D L j t = q.val := face_index C D L j q.val hqC
    have htS : t.val ∈ S := (hmem t).mpr (by simpa only [htface] using hP)
    have hte : e ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangleEdges t.val :=
      (original_face_contains_edge_iff C (label C D L j)
        (DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_injective C D L j) t.val (index_ordered C D L j q.val hqC)
        q.val (index_face_labels C D L j q.val hqC) e he).mpr ⟨ha,hb⟩
    let t' : ↥T := ⟨t.val,Finset.mem_filter.mpr ⟨htS,hte⟩⟩
    refine ⟨t',Subtype.ext ?_⟩
    exact htface
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)
  simp only [Fintype.card_coe] at hc
  exact hc

theorem all_pair_count (e : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge (N C D L j)) (he : e.1 < e.2) :
    DiskCovering.N27.Lower.Classification.OuterFanGrammar.count (triangles C D L j) e =
      (Finset.univ.filter (fun f : C.Face => label C D L j e.1 ∈ f.val ∧
        label C D L j e.2 ∈ f.val ∧ f.val ⊆ carrier C D L j)).card := by
  simpa only [and_true] using predicate_pair_count C D L j (fun _ => True)
    (triangles C D L j) (Finset.Subset.refl _)
    (fun t => ⟨fun _ => trivial,fun _ => t.property⟩) e he

theorem selected_pair_count (e : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge (N C D L j)) (he : e.1 < e.2) :
    DiskCovering.N27.Lower.Classification.OuterFanGrammar.count (selected C D L j) e =
      (Finset.univ.filter (fun f : C.Face => label C D L j e.1 ∈ f.val ∧
        label C D L j e.2 ∈ f.val ∧ f.val ⊆ carrier C D L j ∧
        (filling C D L j).coeff f ≠ 0)).card :=
  predicate_pair_count C D L j (fun f => (filling C D L j).coeff f ≠ 0)
    (selected C D L j) (selected_subset C D L j) (mem_selected C D L j) e he

theorem zmod_two_sum_nonzero (A : Finset C.Face) (a : C.Face → ZMod 2) :
    (∑ f ∈ A, a f) = ((A.filter (fun f => a f ≠ 0)).card : ZMod 2) := by
  have hv (f : C.Face) : a f = if a f ≠ 0 then 1 else 0 := by
    by_cases hf : a f = 0
    · simp only [hf,ne_eq,not_true_eq_false,ite_false]
    · have hh : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      have he : a f = 1 := (hh (a f)).resolve_left hf
      rw [ite_eq_left hf]
      exact he
  calc
    _ = ∑ f ∈ A, if a f ≠ 0 then (1 : ZMod 2) else 0 :=
      Finset.sum_congr rfl (fun f _ => hv f)
    _ = ∑ _f ∈ A.filter (fun f => a f ≠ 0), (1 : ZMod 2) := by
      simp only [Finset.sum_filter]
    _ = _ := by simp

/-- The selected finite triangle count has exactly the coefficient of
the SAME original closed sector chain. This is the full F₂ transport;
only evaluation of that explicit polygon chain remains for `fills`. -/
theorem selected_boundary_coefficient
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (e : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge (N C D L j)) (he : e.1 < e.2)
    (hadj : VoronoiAdjacent C.centers (label C D L j e.1) (label C D L j e.2)) :
    (DiskCovering.N27.Lower.Classification.OuterFanGrammar.count (selected C D L j) e : ZMod 2) =
      chain C D L j (edgeOfAdjacent hadj) := by
  let Q := Finset.univ.filter (fun f : C.Face => touch f (edgeOfAdjacent hadj))
  have heq : Finset.univ.filter (fun f : C.Face => label C D L j e.1 ∈ f.val ∧
      label C D L j e.2 ∈ f.val ∧ f.val ⊆ carrier C D L j ∧
      (filling C D L j).coeff f ≠ 0) =
      Q.filter (fun f => (filling C D L j).coeff f ≠ 0) := by
    ext f
    simp only [Q,Finset.mem_filter,Finset.mem_univ,true_and,touch,edgeOfAdjacent,
      Finset.insert_subset_iff,Finset.singleton_subset_iff]
    constructor
    · rintro ⟨h0,h1,_,hc⟩
      exact ⟨⟨h0,h1⟩,hc⟩
    · rintro ⟨⟨h0,h1⟩,hc⟩
      exact ⟨h0,h1,filled_face_subset_carrier C D L j hp ha hdeep f hc,hc⟩
  rw [selected_pair_count C D L j e he,heq,
    ←zmod_two_sum_nonzero C Q (filling C D L j).coeff]
  have hh := (filling C D L j).edge_equation (C := C) (edgeOfAdjacent hadj)
  rw [edgeCoefficient_eq_filter] at hh
  exact hh

theorem triangle_pair_bound (e : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge (N C D L j))
    (he : e ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.allEdges (N C D L j)) :
    DiskCovering.N27.Lower.Classification.OuterFanGrammar.count (triangles C D L j) e ≤ 2 :=
  actual_triangle_count_le_two C (label C D L j) (DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_injective C D L j)
    (graph C D L j) (graph_edge_real C D L j) e he

theorem original_witness (t : ↥(triangles C D L j)) :
    ∀ v ∈ (face C D L j t).val,
      sqDist (C.faceWitness (face C D L j t)) (C.centers v) ≤ C.coveringRadius^2 :=
  fun _ hv => C.faceWitness_rods _ hv












end
end DiskCovering.N27.Lower.Classification.ActualSectorFaceData
