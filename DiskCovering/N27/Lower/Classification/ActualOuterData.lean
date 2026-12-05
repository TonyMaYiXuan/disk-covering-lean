module

public import DiskCovering.N27.Lower.Classification.ActualSectorIncidence
public import DiskCovering.N27.Lower.Classification.ActualGraphFilters

@[expose] public section

/-! Complete noncanonical outer data on one ORIGINAL shell cycle and one
support lift. Every sector uses its actual original F₂ face choice. The
union retains all OII faces and EVERY OI edge. Adding the full central
faces and original owner circle gives a necessary network whose entire
nonowner neighborhoods equal the actual graph, so degree and four-four
filters are still applied to the full actual nonowner degrees.

The remaining canonical-word transport must use one common shell
dihedral action on this data and on the already classified central graph.
It may not select the central and outer frames independently. -/
namespace DiskCovering.N27.Classification.ActualOuterData

open UnitDiskVoronoi CentralBarrier CentralPatchBoundary TwoLayerBoundaryCount
open VoronoiInteriorLink InteriorVoronoiDegree OwnerBoundaryCoefficients
open AnnularCutFilling SupportRunOrder ActualOuterArc ActualSectorFilling
open ActualSectorFaceData ActualSectorIncidence
open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)
variable (L : ActualSupportLift C D)

def sectorFaces (j : Fin D.size) : Finset C.Face :=
  if 0 < width C D L j then
    Finset.univ.filter (fun f => (filling C D L j).coeff f ≠ 0) else ∅

def oiiFaces : Finset C.Face := Finset.univ.image D.outsideFace

def outerFaces : Finset C.Face := oiiFaces C D ∪ Finset.univ.biUnion (sectorFaces C D L)

def centralFaces : Finset C.Face := Finset.univ.filter (fun f => f.val ⊆ C.block)

def allFaces : Finset C.Face := centralFaces C ∪ outerFaces C D L

def OwnerEdge (v w : Fin C.siteCount) : Prop :=
  ∃ i : Fin C.ownerCycle.count,
    (v=C.ownerCycle.owner i ∧ w=C.ownerCycle.owner (C.ownerCycle.next i)) ∨
    (w=C.ownerCycle.owner i ∧ v=C.ownerCycle.owner (C.ownerCycle.next i))

def Adj (v w : Fin C.siteCount) : Prop := OwnerEdge C v w ∨
  (v ≠ w ∧ ∃ f ∈ allFaces C D L, v ∈ f.val ∧ w ∈ f.val)

def neighbors (v : Fin C.siteCount) : Finset (Fin C.siteCount) :=
  Finset.univ.filter (fun w => Adj C D L v w)

theorem selected_face_mem_sector (j : Fin D.size) (hw : 0 < width C D L j)
    (t : ↥(triangles C D L j)) (ht : t.val ∈ selected C D L j) :
    face C D L j t ∈ sectorFaces C D L j := by
  rw [sectorFaces,ite_eq_left hw]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_selected C D L j t).mp ht⟩

theorem sector_face_mem_outer (j : Fin D.size) {f : C.Face}
    (hf : f ∈ sectorFaces C D L j) : f ∈ outerFaces C D L :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hf⟩)

theorem outside_face_mem_outer (j : Fin D.size) : D.outsideFace j ∈ outerFaces C D L :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)

/-- The exact original selected face family is represented by the finite
Catalan member, in BOTH directions. -/
theorem sector_faces_eq_selected_image
    (hp : SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (j : Fin D.size) (hw : 0 < width C D L j) :
    sectorFaces C D L j =
      ((Finset.univ : Finset ↥(triangles C D L j)).filter
        (fun t => t.val ∈ selected C D L j)).image (face C D L j) := by
  ext f
  constructor
  · intro hf
    rw [sectorFaces,ite_eq_left hw] at hf
    obtain ⟨t,ht,he⟩ := selected_complete C D L j hp ha hdeep f (Finset.mem_filter.mp hf).2
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩,he⟩
  · intro hf
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hf
    exact selected_face_mem_sector C D L j hw t (Finset.mem_filter.mp ht).2

theorem outer_oi_retained
    (hp : SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (j : Fin D.size) (o : Fin C.siteCount) (ho : o ∈ C.owners)
    (hadj : VoronoiAdjacent C.centers (D.vertex j) o) :
    ∃ f ∈ outerFaces C D L, D.vertex j ∈ f.val ∧ o ∈ f.val := by
  by_cases hw : 0 < width C D L j
  · obtain ⟨a,haLabel⟩ := (C.ownerCycle_exact o).mp ho
    have hpos := owner_neighbor_in_closed_arc C D hp hdeep L j a
      (by simpa only [haLabel] using hadj)
    change ShellArcData.position (start C D L j) a ≤ width C D L j at hpos
    let k : Fin (width C D L j+1) :=
      ⟨ShellArcData.position (start C D L j) a,by omega⟩
    let z : Fin (N C D L j) := (0 : Fin 1).castAdd (width C D L j+1)
    let b : Fin (N C D L j) := Fin.natAdd 1 k
    let e : OuterFanGrammar.Edge (N C D L j) := (z,b)
    have hz : label C D L j z = D.vertex j := ActualSectorLabels.site_shell C D L j 0
    have hb : label C D L j b = o := by
      refine (ActualSectorLabels.site_owner C D L j k).trans ?_
      change C.ownerCycle.owner (ShellArcData.point (start C D L j)
        (ShellArcData.position (start C D L j) a)) = o
      rw [owner_point_position]
      exact haLabel
    have heG : e ∈ graph C D L j := (ActualSectorLabels.actualGraph_edge C D L j e).mpr
      ⟨by change 0 < 1+k.val; omega,by simpa only [e,hz,hb] using hadj⟩
    have hretain := (actual_catalan_and_all_oi C D L j hp ha hdeep hw).2
    obtain ⟨t,ht,hte⟩ := hretain e heG rfl
    let t' : ↥(triangles C D L j) := ⟨t,selected_subset C D L j ht⟩
    have htO := (Finset.mem_filter.mp t'.property).2
    have hfaces := ActualOuterFaceTransport.original_face_contains_edge C (label C D L j)
      t ⟨htO.1,htO.2.1⟩ (face C D L j t') (face_labels C D L j t') e hte
    refine ⟨face C D L j t',sector_face_mem_outer C D L j
      (selected_face_mem_sector C D L j hw t' ht),?_,?_⟩
    · simpa only [e,hz] using hfaces.1
    · simpa only [e,hb] using hfaces.2
  · have hw0 : width C D L j = 0 := by omega
    have he := zero_width_owner_neighbor C D L j hp hdeep hw0 o ho hadj
    refine ⟨D.outsideFace j,outside_face_mem_outer C D L j,?_,?_⟩
    · rw [D.outside_vertices]; simp
    · rw [D.outside_vertices,he]; simp

theorem adj_real {v w : Fin C.siteCount} (h : Adj C D L v w) :
    VoronoiAdjacent C.centers v w := by
  rcases h with ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨hne,f,_,hv,hw⟩
  · exact owner_step_adjacent C i
  · exact ((siteGraph C.centers).adj_comm _ _).mp (owner_step_adjacent C i)
  · exact VoronoiFourStar.face_edge C.prepared.normalizedCover f hne hv hw

/-- Full actual nonowner neighborhoods are preserved after the allowed
omission of extra pure OO edges. This is the central degree-filter guard. -/
theorem adj_iff_at_nonowner
    (hp : SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    {v : Fin C.siteCount} (hv : v ∉ C.owners) (w : Fin C.siteCount) :
    Adj C D L v w ↔ VoronoiAdjacent C.centers v w := by
  constructor
  · exact adj_real C D L
  · intro hadj
    have hvB := C.noOutside_nonowner_mem_block ha (mem_interiorSites.mpr hv)
    by_cases hw : w ∈ C.owners
    · have hvS : v ∈ shellSites C.centers :=
        Finset.mem_filter.mpr ⟨mem_interiorSites.mpr hv,w,hw,hadj⟩
      have hmem : v ∈ C.block ∩ shellSites C.centers := Finset.mem_inter.mpr ⟨hvB,hvS⟩
      rw [←D.vertex_image] at hmem
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨f,hf,hv,hw⟩ := outer_oi_retained C D L hp ha hdeep j w hw hadj
      exact Or.inr ⟨hadj.1,f,Finset.mem_union_right _ hf,hv,hw⟩
    · have hwB := C.noOutside_nonowner_mem_block ha (mem_interiorSites.mpr hw)
      obtain ⟨f,hvf,hwf,hfB⟩ := CentralPatchLink.original_edge_has_face
        C.prepared.normalizedCover C.root (Finset.mem_sdiff.mp C.originLabel_deep).2
        hdeep C.block_card_ge_three hvB hwB hadj
      exact Or.inr ⟨hadj.1,f,Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfB⟩),hvf,hwf⟩

theorem neighbors_eq_actual
    (hp : SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    {v : Fin C.siteCount} (hv : v ∉ C.owners) :
    neighbors C D L v = InteriorVoronoiDegree.neighbors C.centers v := by
  ext w
  simp only [neighbors,Finset.mem_filter,Finset.mem_univ,true_and,
    InteriorVoronoiDegree.mem_neighbors]
  exact adj_iff_at_nonowner C D L hp ha hdeep hv w

theorem degree_ge_four
    (hp : SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    {v : Fin C.siteCount} (hv : v ∉ C.owners) : 4 ≤ (neighbors C D L v).card := by
  rw [neighbors_eq_actual C D L hp ha hdeep hv]
  exact interior_degree_at_least_four C.prepared.normalizedCover C.prepared.private_points _ hv

theorem no_adjacent_four_four
    (hp : SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    {v w : Fin C.siteCount} (hv : v ∉ C.owners) (hw : w ∉ C.owners)
    (hadj : Adj C D L v w) (hdv : (neighbors C D L v).card = 4)
    (hdw : (neighbors C D L w).card = 4) : False := by
  rw [neighbors_eq_actual C D L hp ha hdeep hv] at hdv
  rw [neighbors_eq_actual C D L hp ha hdeep hw] at hdw
  exact C.no_adjacent_nonowner_degree_four hv hw (adj_real C D L hadj) hdv hdw

theorem original_face_witness (f : C.Face) (_hf : f ∈ allFaces C D L) :
    ∀ v ∈ f.val, sqDist (C.faceWitness f) (C.centers v) ≤ C.coveringRadius^2 :=
  fun _ hv => C.faceWitness_rods f hv

theorem actual_outer_data
    (hp : SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block) :
    (∀ j : Fin D.size, 0 < width C D L j →
      selected C D L j ∈ OuterFanGrammar.catalog (N C D L j)) ∧
    (∀ v w, Adj C D L v w → VoronoiAdjacent C.centers v w) ∧
    (∀ v ∉ C.owners, neighbors C D L v = InteriorVoronoiDegree.neighbors C.centers v) ∧
    (∀ f ∈ allFaces C D L, ∀ v ∈ f.val,
      sqDist (C.faceWitness f) (C.centers v) ≤ C.coveringRadius^2) := by
  exact ⟨fun j hw => (actual_catalan_and_all_oi C D L j hp ha hdeep hw).1,
    fun _ _ h => adj_real C D L h,
    fun _ hv => neighbors_eq_actual C D L hp ha hdeep hv,
    original_face_witness C D L⟩








end
end DiskCovering.N27.Classification.ActualOuterData
