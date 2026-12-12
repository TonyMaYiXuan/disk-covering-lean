module

public import DiskCovering.N23.Lower.Candidate.CentralCut
public import DiskCovering.N23.Lower.Classification.CentralWheel
public import DiskCovering.N23.Lower.Geometry.FiniteBoundaryMap
public import DiskCovering.Geometry.CentralPatch.CentralPatchLink

@[expose] public section

/-! The seven rim labels and unique deep label refer to the original
central block. Its complete original face family is transported to the
finite root-face/Catalan construction. No planar-disk enumeration or
recursive peeling order is an input assumption.
-/
namespace DiskCovering.N23.Lower.Candidate.ActualCentralDisk

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N23.Lower.Geometry.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open DiskCovering.N23.Lower.Candidate.CentralCatalogue
open scoped Classical
noncomputable section

structure Data (D : StrictVoronoiCover) : Prop where
  rim : D.centralBoundary.size=7
  deep : D.centralDeep.card=1

namespace Data
variable {D : StrictVoronoiCover} (P : Data D)

def rimIndex (i : Fin 7) : Fin D.centralBoundary.size := Fin.cast P.rim.symm i

theorem rimIndex_next (i : Fin 7) :
    P.rimIndex (finRotate 7 i)=finRotate D.centralBoundary.size (P.rimIndex i) := by
  apply Fin.ext
  simp only [rimIndex,Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,P.rim]

def vertex (i : Fin 8) : Fin D.m :=
  if h : i.val<7 then D.centralBoundary.vertex (P.rimIndex ⟨i.val,h⟩)
  else D.centralRoot.val

theorem vertex_rim (i : Fin 7) : P.vertex (DiskCovering.N23.Lower.Candidate.CentralCatalogue.rim i)=
    D.centralBoundary.vertex (P.rimIndex i) := by
  unfold vertex
  rw [dite_eq_left (show (DiskCovering.N23.Lower.Candidate.CentralCatalogue.rim i).val < 7 from i.isLt)]
  simp only [DiskCovering.N23.Lower.Candidate.CentralCatalogue.rim, Fin.val_castSucc, Fin.eta]

theorem vertex_root : P.vertex root=D.centralRoot.val := by
  norm_num [vertex,root]

theorem vertex_injective : Function.Injective P.vertex := by
  intro a b hab
  by_cases ha : a.val<7
  · by_cases hb : b.val<7
    · simp only [vertex,dite_eq_left ha,dite_eq_left hb,rimIndex] at hab
      have h := congrArg Fin.val (D.centralBoundary.vertex.injective hab)
      exact Fin.ext h
    · simp only [vertex,dite_eq_left ha,dite_eq_right hb] at hab
      exact (D.centralRoot_ne_rim _ hab.symm).elim
  · by_cases hb : b.val<7
    · simp only [vertex,dite_eq_right ha,dite_eq_left hb] at hab
      exact (D.centralRoot_ne_rim _ hab).elim
    · apply Fin.ext
      have hA := a.isLt
      have hB := b.isLt
      omega

theorem vertex_mem (i : Fin 8) : P.vertex i∈D.centralBlock := by
  unfold vertex
  split_ifs
  · exact (Finset.mem_inter.mp (D.centralBoundary.vertex_mem _)).1
  · exact origin_mem D.centralRoot

theorem vertex_image : Finset.univ.image P.vertex=D.centralBlock := by
  apply Finset.ext
  intro v
  constructor
  · rintro hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact P.vertex_mem i
  · intro hv
    by_cases hs : v∈shellSites D.center
    · have hm : v∈Finset.univ.image D.centralBoundary.vertex := by
        rw [D.centralBoundary.vertex_image]
        exact Finset.mem_inter.mpr ⟨hv,hs⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
      let j : Fin 7 := Fin.cast P.rim i
      refine Finset.mem_image.mpr ⟨DiskCovering.N23.Lower.Candidate.CentralCatalogue.rim j,Finset.mem_univ _,?_⟩
      rw [P.vertex_rim]
      exact hi
    · have hd : v∈D.centralDeep := Finset.mem_sdiff.mpr ⟨hv,hs⟩
      rw [D.unique_deep P.deep] at hd
      refine Finset.mem_image.mpr ⟨root,Finset.mem_univ _,?_⟩
      rw [P.vertex_root]
      exact (Finset.mem_singleton.mp hd).symm

def vertexEquiv : Fin 8 ≃ ↥D.centralBlock := Equiv.ofBijective
  (fun i => ⟨P.vertex i,P.vertex_mem i⟩)
  ⟨by intro a b h; exact P.vertex_injective (congrArg Subtype.val h),by
    intro v
    have hv : v.val ∈ Finset.univ.image P.vertex := by
      rw [P.vertex_image]
      exact v.property
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
    exact ⟨i,Subtype.ext hi⟩⟩

def index (v : Fin D.m) (hv : v∈D.centralBlock) : Fin 8 :=
  P.vertexEquiv.symm ⟨v,hv⟩

theorem vertex_index (v : Fin D.m) (hv : v∈D.centralBlock) :
    P.vertex (P.index v hv)=v :=
  congrArg Subtype.val (P.vertexEquiv.apply_symm_apply ⟨v,hv⟩)

theorem index_vertex (i : Fin 8) : P.index (P.vertex i) (P.vertex_mem i)=i :=
  P.vertexEquiv.symm_apply_apply i

abbrev Face (_P : Data D) := ↥D.centralFaces

theorem face_subset (f : P.Face) : f.val.val⊆D.centralBlock :=
  (D.mem_centralFaces f.val).mp f.property

theorem triangle_vertex_mem (f : P.Face) :
    (positiveTriangle f.val).a∈D.centralBlock ∧
    (positiveTriangle f.val).b∈D.centralBlock ∧
    (positiveTriangle f.val).c∈D.centralBlock := by
  have hsub : (positiveTriangle f.val).vertices⊆D.centralBlock := by
    rw [positiveTriangle_vertices]
    exact P.face_subset f
  exact ⟨hsub (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]),hsub (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]),
    hsub (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])⟩

def tri (f : P.Face) : Triangle (Fin 8) :=
  ⟨P.index (positiveTriangle f.val).a (P.triangle_vertex_mem f).1,
   P.index (positiveTriangle f.val).b (P.triangle_vertex_mem f).2.1,
   P.index (positiveTriangle f.val).c (P.triangle_vertex_mem f).2.2⟩

theorem tri_vertices (f : P.Face) : (P.tri f).vertices.image P.vertex=f.val.val := by
  simp only [tri,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.image_insert,Finset.image_singleton,P.vertex_index]
  exact positiveTriangle_vertices f.val

theorem tri_edges (f : P.Face) :
    (directedEdges (P.tri f)).image (pairMap P.vertex)=directedEdges (positiveTriangle f.val) := by
  simp only [tri,directedEdges,Finset.image_insert,Finset.image_singleton,pairMap,P.vertex_index]

theorem mem_vertex_image (s : Finset (Fin 8)) (i : Fin 8) :
    P.vertex i∈s.image P.vertex ↔ i∈s := by
  constructor
  · rintro h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    exact P.vertex_injective he ▸ hj
  · exact Finset.mem_image_of_mem _

theorem mem_tri_edges (f : P.Face) (e : Fin 8 × Fin 8) :
    e∈directedEdges (P.tri f) ↔
      pairMap P.vertex e∈directedEdges (positiveTriangle f.val) := by
  rw [← P.tri_edges]
  constructor
  · exact Finset.mem_image_of_mem _
  · rintro h
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp h
    exact (pairMap_injective P.vertex_injective) he ▸ hd

set_option maxHeartbeats 2000000 in
def cutData : DiskCovering.N23.Lower.Candidate.CentralCut.Data P.Face where
  tri := P.tri
  distinct := by
    intro f
    have ht := positiveTriangle_valid D.normalizedCover f.val
    refine ⟨?_,?_,?_⟩ <;> intro h
    · apply ht.1.1
      simpa only [tri,P.vertex_index] using congrArg P.vertex h
    · apply ht.2.1.1
      simpa only [tri,P.vertex_index] using congrArg P.vertex h
    · apply ht.2.2.1
      simpa only [tri,P.vertex_index] using congrArg P.vertex h
  face_injective := by
    intro f g h
    have he := congrArg (fun s : Finset (Fin 8) => s.image P.vertex) h
    rw [P.tri_vertices,P.tri_vertices] at he
    exact Subtype.ext (Subtype.ext he)
  directed_unique := by
    intro f g e hf hg
    apply Subtype.ext
    exact directed_edge_unique D.normalizedCover f.val g.val (pairMap P.vertex e)
      ((P.mem_tri_edges f e).mp hf) ((P.mem_tri_edges g e).mp hg)
  free := by
    intro S hS
    let T := S.image (Subtype.val : P.Face → D.Face)
    obtain ⟨e,he,hcount⟩ := exists_free_directed_edge D.normalizedCover T (hS.image _)
    obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp he
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    rw [← P.tri_edges g] at hef
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hef
    refine ⟨a,Finset.mem_biUnion.mpr ⟨g,hg,ha⟩,?_⟩
    have hm :
        (S.filter (fun f => a∈directedEdges (P.tri f) ∨ a.swap∈directedEdges (P.tri f))).image
          Subtype.val = T.filter (fun f =>
            pairMap P.vertex a∈directedEdges (positiveTriangle f) ∨
            (pairMap P.vertex a).swap∈directedEdges (positiveTriangle f)) := by
      ext f
      simp only [Finset.mem_image,Finset.mem_filter,T,P.mem_tri_edges,pairMap_swap]
      aesop
    have hc := congrArg Finset.card hm
    rw [Finset.card_image_of_injective _ Subtype.val_injective,hcount] at hc
    exact hc
  boundary := by
    apply (Finset.image_injective (pairMap_injective P.vertex_injective))
    rw [← boundaryEdges_image _ P.vertex_injective]
    simp_rw [P.tri_edges]
    rw [boundaryEdges_finset_subtype D.centralFaces
      (fun f : D.Face => directedEdges (positiveTriangle f))]
    change DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim D.center D.centralBlock = _
    rw [D.centralBoundary.rim_complete]
    unfold DiskCovering.N23.Lower.Candidate.CentralCut.rimEdges
    rw [Finset.image_image]
    apply Finset.ext
    intro e
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_def,pairMap,
      P.vertex_rim,P.rimIndex_next]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨Fin.cast P.rim i,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨P.rimIndex i,hi⟩
  face_count := by
    calc
      Fintype.card P.Face = D.centralFaces.card := Fintype.card_coe _
      _ = 7 := by rw [D.single_deep_face_count P.deep, P.rim]

def disk : DiskCovering.N23.Lower.Candidate.CentralCatalogue.Disk := P.cutData.faces

theorem disk_face_image : P.disk.image (fun t => t.image P.vertex)=
    D.centralFaces.image (fun f => f.val) := by
  unfold disk CentralCut.Data.faces
  rw [Finset.image_image]
  have himage (f : P.Face) :
      ((P.cutData.tri f).vertices).image P.vertex = f.val.val := P.tri_vertices f
  simp only [Function.comp_def, himage]
  ext t
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f.val,f.property,hf⟩
  · rintro ⟨f,hf,he⟩
    exact ⟨⟨f,hf⟩,he⟩

theorem disk_face (t : DiskCovering.N23.Lower.Candidate.CentralCatalogue.Face) (ht : t∈P.disk) :
    ∃ f : P.Face, f.val.val=t.image P.vertex := by
  obtain ⟨f,_,hf⟩ := Finset.mem_image.mp ht
  exact ⟨f,(P.tri_vertices f).symm.trans (congrArg (fun s => s.image P.vertex) hf)⟩

theorem disk_adjacent {a b : Fin 8} (h : DiskCovering.N23.Lower.Candidate.CentralCatalogue.adjacent P.disk a b) :
    VoronoiAdjacent D.center (P.vertex a) (P.vertex b) := by
  obtain ⟨hab,t,ht,ha,hb⟩ := h
  obtain ⟨f,hf⟩ := P.disk_face t ht
  have hfa : P.vertex a∈f.val.val := by rw [hf]; exact Finset.mem_image_of_mem _ ha
  have hfb : P.vertex b∈f.val.val := by rw [hf]; exact Finset.mem_image_of_mem _ hb
  exact ⟨P.vertex_injective.ne hab,f.val.witness,
    D.witness_nearest f.val hfa,D.witness_nearest f.val hfb⟩

theorem disk_adjacent_iff (a b : Fin 8) :
    DiskCovering.N23.Lower.Candidate.CentralCatalogue.adjacent P.disk a b ↔
      VoronoiAdjacent D.center (P.vertex a) (P.vertex b) := by
  constructor
  · exact P.disk_adjacent
  · intro hab
    obtain ⟨f,haf,hbf,hQ⟩ := DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_edge_has_face D.normalizedCover
      D.centralRoot D.centralRoot_not_shell D.all_deep_in_centralBlock
      D.three_le_originalBlock (P.vertex_mem a) (P.vertex_mem b) hab
    let f' : P.Face := ⟨f,(D.mem_centralFaces f).mpr hQ⟩
    refine ⟨fun he => hab.1 (congrArg P.vertex he),(P.tri f').vertices,
      Finset.mem_image.mpr ⟨f',Finset.mem_univ _,rfl⟩,?_,?_
      ⟩
    · apply (P.mem_vertex_image _ a).mp
      rw [P.tri_vertices]
      exact haf
    · apply (P.mem_vertex_image _ b).mp
      rw [P.tri_vertices]
      exact hbf

theorem neighbor_image (a : Fin 8) :
    (DiskCovering.N23.Lower.Candidate.CentralCatalogue.neighbors P.disk a).image P.vertex =
      (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center (P.vertex a)).filter (fun v => v∈D.centralBlock) := by
  ext v
  constructor
  · rintro hv
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr
      ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr
        (P.disk_adjacent (Finset.mem_filter.mp hb).2),P.vertex_mem b⟩
  · intro hv
    obtain ⟨hv,hQ⟩ := Finset.mem_filter.mp hv
    let b := P.index v hQ
    refine Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_
      ⟩,P.vertex_index v hQ⟩
    apply (P.disk_adjacent_iff a b).mpr
    rw [P.vertex_index]
    exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hv

theorem degree_eq_central_neighbors (a : Fin 8) :
    DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree P.disk a =
      ((DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center (P.vertex a)).filter
        (fun v => v∈D.centralBlock)).card := by
  have h := congrArg Finset.card (P.neighbor_image a)
  rw [Finset.card_image_of_injective _ P.vertex_injective] at h
  exact h

include P in
theorem root_face_central (f : D.Face) (hzf : D.centralRoot.val∈f.val) :
    f∈D.centralFaces := by
  apply (D.mem_centralFaces f).mpr
  intro v hv
  by_cases he : v=D.centralRoot.val
  · rw [he]
    exact origin_mem D.centralRoot
  · have hadj : VoronoiAdjacent D.center D.centralRoot.val v :=
      ⟨fun h => he h.symm,f.witness,D.witness_nearest f hzf,D.witness_nearest f hv⟩
    exact (Finset.mem_inter.mp (D.rootNeighbors_centralShell P.deep
      (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj))).1

theorem root_neighbor_image :
    (DiskCovering.N23.Lower.Candidate.CentralCatalogue.neighbors P.disk root).image P.vertex=D.rootNeighbors := by
  ext v
  constructor
  · rintro hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    have hadj := P.disk_adjacent (Finset.mem_filter.mp ha).2
    rw [P.vertex_root] at hadj
    exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj
  · intro hv
    have hadj := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hv
    have hvQ := (Finset.mem_inter.mp (D.rootNeighbors_centralShell P.deep hv)).1
    obtain ⟨f,hzf,hvf⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face D.normalizedCover
      (mem_interiorSites.mp D.centralRoot.property) hv
    let f' : P.Face := ⟨f,P.root_face_central f hzf⟩
    let a := P.index v hvQ
    refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_
      ⟩,P.vertex_index v hvQ⟩
    refine ⟨?_,(P.tri f').vertices,Finset.mem_image.mpr ⟨f',Finset.mem_univ _,rfl⟩,?_,?_
      ⟩
    · intro he
      have h := congrArg P.vertex he
      rw [P.vertex_root,P.vertex_index] at h
      exact hadj.1 h
    · have h : P.vertex root∈(P.tri f').vertices.image P.vertex := by
        rw [P.tri_vertices,P.vertex_root]
        exact hzf
      exact (P.mem_vertex_image _ _).mp h
    · have h : P.vertex a∈(P.tri f').vertices.image P.vertex := by
        rw [P.tri_vertices,P.vertex_index]
        exact hvf
      exact (P.mem_vertex_image _ _).mp h

theorem root_degree : DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree P.disk root=D.rootDegree := by
  have h := congrArg Finset.card P.root_neighbor_image
  rw [Finset.card_image_of_injective _ P.vertex_injective] at h
  exact h

def spokeRim : Finset (Fin 7) := Finset.univ.filter
  (fun i => DiskCovering.N23.Lower.Candidate.CentralCatalogue.adjacent P.disk root (DiskCovering.N23.Lower.Candidate.CentralCatalogue.rim i))

theorem spokeRim_image : P.spokeRim.image DiskCovering.N23.Lower.Candidate.CentralCatalogue.rim=
    DiskCovering.N23.Lower.Candidate.CentralCatalogue.neighbors P.disk root := by
  ext v
  constructor
  · rintro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · intro hv
    have h := (Finset.mem_filter.mp hv).2
    have hv7 : v.val<7 := by
      have hn : v≠root := h.1.symm
      have hl := v.isLt
      by_contra hh
      apply hn
      apply Fin.ext
      simp only [root]
      omega
    exact Finset.mem_image.mpr ⟨⟨v.val,hv7⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,Fin.ext rfl⟩

theorem exists_root_face : ∃ i : Fin 7, ∃ f : P.Face,
    (P.tri f).vertices=rootFace i ∧
      (DiskCovering.N23.Lower.Candidate.CentralCatalogue.rim i,DiskCovering.N23.Lower.Candidate.CentralCatalogue.rim (finRotate 7 i))∈directedEdges (P.tri f) := by
  have hs : 4≤P.spokeRim.card := by
    have hc := congrArg Finset.card P.spokeRim_image
    rw [Finset.card_image_of_injective _ (by
      intro a b h
      exact Fin.ext (congrArg (fun j : Fin 8 => j.val) h))] at hc
    have hd := D.root_degree_four
    rw [← P.root_degree] at hd
    exact hc.symm ▸ hd
  obtain ⟨i,hi,hj⟩ := four_neighbors_have_consecutive P.spokeRim hs
  have ha := P.disk_adjacent (Finset.mem_filter.mp hi).2
  have hb := P.disk_adjacent (Finset.mem_filter.mp hj).2
  rw [P.vertex_root,P.vertex_rim] at ha hb
  have hc := D.centralRim_adjacent (P.rimIndex i)
  rw [← P.rimIndex_next] at hc
  obtain ⟨f,hf⟩ := D.three_cycle_is_face ha hc (voronoiDualGraph_symmetric D.center hb)
  have hz : D.centralRoot.val∈f.val := by rw [hf]; simp
  have hmem := P.root_face_central f hz
  have he := D.centralRim_face_unique (P.rimIndex i) f ((D.mem_centralFaces f).mp hmem)
    (by rw [hf]; simp) (by rw [hf,← P.rimIndex_next]; simp)
  let f' : P.Face := ⟨f,hmem⟩
  refine ⟨i,f',?_,?_
    ⟩
  · apply Finset.image_injective P.vertex_injective
    rw [P.tri_vertices]
    simp only [rootFace,Finset.image_insert,Finset.image_singleton,P.vertex_root,P.vertex_rim]
    exact hf
  · apply (P.mem_tri_edges f' _).mpr
    simp only [pairMap,P.vertex_rim]
    change (_, _) ∈ directedEdges (positiveTriangle f)
    rw [P.rimIndex_next, he]
    exact D.centralBoundary.inside_edge (P.rimIndex i)

theorem disk_mem_catalogue : P.disk∈DiskCovering.N23.Lower.Candidate.CentralCatalogue.catalogue := by
  obtain ⟨i,f,hf,he⟩ := P.exists_root_face
  exact P.cutData.mem_catalogue i f hf he (by
    change 4≤DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree P.disk root
    rw [P.root_degree]
    exact D.root_degree_four)

end Data

end
end DiskCovering.N23.Lower.Candidate.ActualCentralDisk
