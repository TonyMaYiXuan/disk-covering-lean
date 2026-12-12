module

public import DiskCovering.N27.Lower.Classification.ActualSectorIncidence
public import DiskCovering.N27.Lower.Classification.ActualGraphFilters
public import DiskCovering.N27.Lower.Classification.FilledLinks

@[expose] public section

section
/-! Complete noncanonical outer data on one ORIGINAL shell cycle and one
support lift. Every sector uses its actual original F₂ face choice. The
union retains all OII faces and EVERY OI edge. Adding the full central
faces and original owner circle gives a necessary network whose entire
nonowner neighborhoods equal the actual graph, so degree and four-four
filters are still applied to the full actual nonowner degrees.

The remaining canonical-word transport must use one common shell
dihedral action on this data and on the already classified central graph.
It may not select the central and outer frames independently. -/
namespace DiskCovering.N27.Lower.Classification.ActualOuterData

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N27.Lower.Classification.OwnerBoundaryCoefficients
open DiskCovering.N27.Lower.Classification.AnnularCutFilling DiskCovering.N27.Lower.Classification.SupportRunOrder DiskCovering.N27.Lower.Classification.ActualOuterArc DiskCovering.N27.Lower.Classification.ActualSectorFilling
open DiskCovering.N27.Lower.Classification.ActualSectorFaceData DiskCovering.N27.Lower.Classification.ActualSectorIncidence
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
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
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
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (j : Fin D.size) (o : Fin C.siteCount) (ho : o ∈ C.owners)
    (hadj : VoronoiAdjacent C.centers (D.vertex j) o) :
    ∃ f ∈ outerFaces C D L, D.vertex j ∈ f.val ∧ o ∈ f.val := by
  by_cases hw : 0 < width C D L j
  · obtain ⟨a,haLabel⟩ := (C.ownerCycle_exact o).mp ho
    have hpos := owner_neighbor_in_closed_arc C D hp hdeep L j a
      (by simpa only [haLabel] using hadj)
    change DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L j) a ≤ width C D L j at hpos
    let k : Fin (width C D L j+1) :=
      ⟨DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L j) a,by omega⟩
    let z : Fin (N C D L j) := (0 : Fin 1).castAdd (width C D L j+1)
    let b : Fin (N C D L j) := Fin.natAdd 1 k
    let e : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge (N C D L j) := (z,b)
    have hz : label C D L j z = D.vertex j := DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_shell C D L j 0
    have hb : label C D L j b = o := by
      refine (DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_owner C D L j k).trans ?_
      change C.ownerCycle.owner (DiskCovering.N27.Lower.Classification.ShellArcData.point (start C D L j)
        (DiskCovering.N27.Lower.Classification.ShellArcData.position (start C D L j) a)) = o
      rw [owner_point_position]
      exact haLabel
    have heG : e ∈ graph C D L j := (DiskCovering.N27.Lower.Classification.ActualSectorLabels.actualGraph_edge C D L j e).mpr
      ⟨by change 0 < 1+k.val; omega,by simpa only [e,hz,hb] using hadj⟩
    have hretain := (actual_catalan_and_all_oi C D L j hp ha hdeep hw).2
    obtain ⟨t,ht,hte⟩ := hretain e heG rfl
    let t' : ↥(triangles C D L j) := ⟨t,selected_subset C D L j ht⟩
    have htO := (Finset.mem_filter.mp t'.property).2
    have hfaces := DiskCovering.N27.Lower.Classification.ActualOuterFaceTransport.original_face_contains_edge C (label C D L j)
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
  · exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f hne hv hw

/-- Full actual nonowner neighborhoods are preserved after the allowed
omission of extra pure OO edges. This is the central degree-filter guard. -/
theorem adj_iff_at_nonowner
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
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
      obtain ⟨f,hvf,hwf,hfB⟩ := DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_edge_has_face
        C.prepared.normalizedCover C.root (Finset.mem_sdiff.mp C.originLabel_deep).2
        hdeep C.block_card_ge_three hvB hwB hadj
      exact Or.inr ⟨hadj.1,f,Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfB⟩),hvf,hwf⟩

theorem neighbors_eq_actual
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    {v : Fin C.siteCount} (hv : v ∉ C.owners) :
    neighbors C D L v = DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers v := by
  ext w
  simp only [neighbors,Finset.mem_filter,Finset.mem_univ,true_and,
    DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors]
  exact adj_iff_at_nonowner C D L hp ha hdeep hv w

theorem degree_ge_four
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    {v : Fin C.siteCount} (hv : v ∉ C.owners) : 4 ≤ (neighbors C D L v).card := by
  rw [neighbors_eq_actual C D L hp ha hdeep hv]
  exact interior_degree_at_least_four C.prepared.normalizedCover C.prepared.private_points _ hv

theorem no_adjacent_four_four
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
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
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block) :
    (∀ j : Fin D.size, 0 < width C D L j →
      selected C D L j ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.catalog (N C D L j)) ∧
    (∀ v w, Adj C D L v w → VoronoiAdjacent C.centers v w) ∧
    (∀ v ∉ C.owners, neighbors C D L v = DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers v) ∧
    (∀ f ∈ allFaces C D L, ∀ v ∈ f.val,
      sqDist (C.faceWitness f) (C.centers v) ≤ C.coveringRadius^2) := by
  exact ⟨fun j hw => (actual_catalan_and_all_oi C D L j hp ha hdeep hw).1,
    fun _ _ h => adj_real C D L h,
    fun _ hv => neighbors_eq_actual C D L hp ha hdeep hv,
    original_face_witness C D L⟩








end
end DiskCovering.N27.Lower.Classification.ActualOuterData
end

section
/-!
The original central block has connected triangular links at all its
vertices.  The deletion paths remain paths in the ambient nonowner graph;
their actual face fillings turn them into block links, using the already
proved two-neighbor closure only after the fill has excluded owners.
-/

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (C : ActualCompetitor R)

def blockLink (v : Fin C.siteCount) : SimpleGraph (Fin C.siteCount) :=
  triangleLinkGraph (fun f : ↥C.blockFaces => f.val.linkTriangle) v

/-- The root-block deletion condition is converted into a path of actual
block triangles, with every label unchanged. -/
theorem blockLink_connected_on_block_neighbors
    (v a b : Fin C.siteCount) (hv : v ∈ C.block) (ha : a ∈ C.block) (hb : b ∈ C.block)
    (hva : (actualLinkSkeleton C.centers).Adj v a)
    (hvb : (actualLinkSkeleton C.centers).Adj v b) : (C.blockLink v).Reachable a b := by
  by_cases hab : a = b
  · subst b
    exact SimpleGraph.Reachable.rfl
  let vi : InteriorVertex C.centers := ⟨v,C.block_subset_nonowners hv⟩
  let ai : InteriorVertex C.centers := ⟨a,C.block_subset_nonowners ha⟩
  let bi : InteriorVertex C.centers := ⟨b,C.block_subset_nonowners hb⟩
  have hvi : vi ≠ ai := fun he => hva.1 (congrArg Subtype.val he)
  have hvb' : vi ≠ bi := fun he => hvb.1 (congrArg Subtype.val he)
  have havoid := C.block_pair_avoids ai bi vi ha hb hvi hvb'
  obtain ⟨F,hlocal⟩ := C.filling_of_avoidingPath vi ai bi hva hvb havoid.2.2
  have hreach := F.link_reachable_of_local_boundary v a b hva hvb hab hlocal
  have hpath := (SimpleGraph.reachable_iff_reflTransGen a b).mp hreach
  have lift : ∀ {x : Fin C.siteCount}, Relation.ReflTransGen (F.link v).Adj a x →
      x ∈ C.block ∧ Relation.ReflTransGen (C.blockLink v).Adj a x := by
    intro x hx
    induction hx with
    | refl => exact ⟨ha,.refl⟩
    | @tail x y hp hxy ih =>
        obtain ⟨hne,hxv,hyv,f,hvf,hxf,hyf⟩ := hxy
        simp only [ActualFaceGeometry.Face.linkTriangle_vertices] at hvf hxf hyf
        have hyn := F.faces_nonowners f.property hyf
        have hyB := C.block_closed_under_two_neighbors hv ih.1 hxv.symm hyn
          (C.face_adjacency f.val hyf hvf hyv)
          (C.face_adjacency f.val hyf hxf hne.symm)
        have hfB : f.val ∈ C.blockFaces := by
          apply (C.mem_blockFaces f.val).mpr
          rw [f.val.eq_three_members hxv.symm hyv.symm hne hvf hxf hyf]
          intro q hq
          simp only [Finset.mem_insert,Finset.mem_singleton] at hq
          rcases hq with he | he | he
          · exact he.symm ▸ hv
          · exact he.symm ▸ ih.1
          · exact he.symm ▸ hyB
        have hedge : (C.blockLink v).Adj x y := by
          refine ⟨hne,hxv,hyv,⟨f.val,hfB⟩,?_,?_,?_⟩
          · simpa only [ActualFaceGeometry.Face.linkTriangle_vertices] using hvf
          · simpa only [ActualFaceGeometry.Face.linkTriangle_vertices] using hxf
          · simpa only [ActualFaceGeometry.Face.linkTriangle_vertices] using hyf
        exact ⟨hyB,ih.2.tail hedge⟩
  exact (SimpleGraph.reachable_iff_reflTransGen a b).mpr (lift hpath).2

def blockFaceGraph : SimpleGraph ↥C.blockFaces :=
  DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph (fun f : ↥C.blockFaces => fun e => e ∈ f.val.linkTriangle.edges)

theorem blockFaces_reachable_of_shared_pair (f g : ↥C.blockFaces)
    (v a : Fin C.siteCount) (hva : v ≠ a)
    (hvf : v ∈ f.val.val) (haf : a ∈ f.val.val)
    (hvg : v ∈ g.val.val) (hag : a ∈ g.val.val) :
    C.blockFaceGraph.Reachable f g := by
  by_cases hfg : f = g
  · subst g
    exact SimpleGraph.Reachable.rfl
  exact (show C.blockFaceGraph.Adj f g from
    ⟨hfg,s(v,a),(f.val.linkTriangle_edge v a).mpr ⟨hva,hvf,haf⟩,
      (g.val.linkTriangle_edge v a).mpr ⟨hva,hvg,hag⟩⟩).reachable

/-- A path in the actual block link gives a shared-edge path of its
original block faces. -/
theorem blockFaces_reachable_of_link {v a b : Fin C.siteCount}
    (hva : v ≠ a) (hvb : v ≠ b)
    (hpath : (C.blockLink v).Reachable a b)
    (f g : ↥C.blockFaces)
    (hvf : v ∈ f.val.val) (haf : a ∈ f.val.val)
    (hvg : v ∈ g.val.val) (hbg : b ∈ g.val.val) :
    C.blockFaceGraph.Reachable f g := by
  obtain ⟨walk⟩ := hpath
  induction walk generalizing f with
  | nil => exact C.blockFaces_reachable_of_shared_pair f g v _ hva hvf haf hvg hbg
  | @cons a x b hax walk ih =>
      obtain ⟨_hax,hav,hxv,h,hvh,hah,hxh⟩ := hax
      simp only [ActualFaceGeometry.Face.linkTriangle_vertices] at hvh hah hxh
      have hfirst := C.blockFaces_reachable_of_shared_pair f h v a hav.symm hvf haf hvh hah
      exact hfirst.trans (ih hxv.symm hvb h hvh hxh hbg)

/-- Two actual block faces sharing even one original vertex are connected
by shared original edges.  This is where the original block's two-vertex
deletion semantics rules out separate face fans at a cut vertex. -/
theorem blockFaces_reachable_of_shared_vertex (f g : ↥C.blockFaces)
    {v : Fin C.siteCount} (hvf : v ∈ f.val.val) (hvg : v ∈ g.val.val) :
    C.blockFaceGraph.Reachable f g := by
  obtain ⟨a,haf,hav,_⟩ := face_exists_third_label f.val v v
  obtain ⟨b,hbg,hbv,_⟩ := face_exists_third_label g.val v v
  have hvB := (C.mem_blockFaces f.val).mp f.property hvf
  have haB := (C.mem_blockFaces f.val).mp f.property haf
  have hbB := (C.mem_blockFaces g.val).mp g.property hbg
  have hlink := C.blockLink_connected_on_block_neighbors v a b hvB haB hbB
    (C.face_adjacency f.val hvf haf hav.symm)
    (C.face_adjacency g.val hvg hbg hbv.symm)
  exact C.blockFaces_reachable_of_link hav.symm hbv.symm hlink f g hvf haf hvg hbg



end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-!
The complete original block complex is connected by shared faces.
Every block edge has a block face, proved by filling a cycle formed from
two original deletion paths.  A simple path to the original root stays
in the original root block.  Together with connected block links, these
facts give shared-edge connectivity of all actual block faces.
-/

namespace DiskCovering.N27.Lower.Classification.RootBlockPaths

open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem walk_avoids (G : SimpleGraph V) (s : V) {a b : V} (p : G.Walk a b) :
    (∀ x ∈ p.support, x ≠ s) → Combinatorics.RootBlock.Avoid G.Adj s a b := by
  induction p with
  | nil =>
      intro hs
      exact Combinatorics.RootBlock.avoid_refl G.Adj (hs _ (by simp))
  | @cons a x b hax p ih =>
      intro hs
      have hs' : ∀ y ∈ p.support, y ≠ s := by
        intro y hy
        exact hs y (by simp only [SimpleGraph.Walk.support_cons,List.mem_cons]; exact Or.inr hy)
      have ht := ih hs'
      exact (Combinatorics.RootBlock.avoid_single G.Adj (hs a (by simp)) ht.1 hax).trans G.Adj ht

theorem predecessor_in_block (G : SimpleGraph V) (root : V) {v u : V}
    (hv : v ∈ Combinatorics.RootBlock.block G.Adj root)
    (hav : Combinatorics.RootBlock.Avoid G.Adj v root u) (huv : G.Adj u v) :
    u ∈ Combinatorics.RootBlock.block G.Adj root := by
  apply (Combinatorics.RootBlock.mem_block G.Adj).mpr
  refine ⟨hav.reachable G.Adj,?_⟩
  intro s hsroot hsu
  by_cases hsv : s = v
  · simpa only [hsv] using hav
  · exact (((Combinatorics.RootBlock.mem_block G.Adj).mp hv).2 s hsroot hsv).tail
      G.Adj hsu.symm huv.symm

/-- A no-repeat original path ending at root stays in its original root
block whenever its starting vertex belongs to that block. -/
theorem walk_support_in_block (G : SimpleGraph V) (root : V) {v : V}
    (p : G.Walk v root) : p.support.Nodup → v ∈ Combinatorics.RootBlock.block G.Adj root →
      ∀ x ∈ p.support, x ∈ Combinatorics.RootBlock.block G.Adj root := by
  induction p with
  | nil =>
      intro _ hv x hx
      exact SimpleGraph.Walk.mem_support_nil_iff.mp hx ▸ hv
  | @cons u v root huv p ih =>
      intro hn hu x hx
      have hnp : u ∉ p.support ∧ p.support.Nodup := by
        simpa only [SimpleGraph.Walk.support_cons,List.nodup_cons] using hn
      have hav : Combinatorics.RootBlock.Avoid G.Adj u v root := walk_avoids G u p (by
        intro y hy hyu
        exact hnp.1 (hyu ▸ hy))
      have hv := predecessor_in_block G root hu
        (hav.symm G.Adj (fun _ _ h => h.symm)) huv.symm
      simp only [SimpleGraph.Walk.support_cons,List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hu
      · exact ih hnp.2 hv x hx

end
end DiskCovering.N27.Lower.Classification.RootBlockPaths

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (C : ActualCompetitor R)

def nonownerSkeleton : SimpleGraph (InteriorVertex C.centers) where
  Adj := adj C.centers
  symm := ⟨adj_symm C.centers⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem block_walk_to_root (v : InteriorVertex C.centers) (hv : v.val ∈ C.block) :
    ∃ p : C.nonownerSkeleton.Walk v C.root, p.support.Nodup ∧
      ∀ x ∈ p.support, x.val ∈ C.block := by
  have hvB := (mem_originalBlock C.root v).mp hv
  have hp := ((Combinatorics.RootBlock.mem_block (adj C.centers)).mp hvB).1
  have hreach : C.nonownerSkeleton.Reachable v C.root := by
    rw [SimpleGraph.reachable_iff_reflTransGen]
    exact Combinatorics.RootBlock.reachable_symm (adj C.centers) (adj_symm C.centers) hp
  obtain ⟨p,hpPath⟩ := hreach.exists_isPath
  refine ⟨p,hpPath.support_nodup,?_⟩
  intro x hx
  exact (mem_originalBlock C.root x).mpr
    (DiskCovering.N27.Lower.Classification.RootBlockPaths.walk_support_in_block C.nonownerSkeleton C.root p
      hpPath.support_nodup hvB x hx)

/-- Each original edge with both ends in the central block has at least
one genuine block face.  The two deletion paths make a nonowner cycle
whose coefficient on this edge is one, forcing an actual incident face. -/
theorem blockEdge_has_blockFace {v a : Fin C.siteCount}
    (hv : v ∈ C.block) (ha : a ∈ C.block)
    (hva : (actualLinkSkeleton C.centers).Adj v a) :
    ∃ f : C.Face, f ∈ C.blockFaces ∧ v ∈ f.val ∧ a ∈ f.val := by
  have hpair : ({v,a} : Finset (Fin C.siteCount)) ⊆ C.block := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with h | h
    · exact h.symm ▸ hv
    · exact h.symm ▸ ha
  have hpos : 0 < (C.block \ {v,a}).card := by
    rw [Finset.card_sdiff_of_subset hpair]
    have h := C.block_card_ge_nine
    simp only [Finset.card_pair hva.1]
    omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp hpos
  have hwB := (Finset.mem_sdiff.mp hw).1
  have hwne : w ≠ v ∧ w ≠ a := by simpa using (Finset.mem_sdiff.mp hw).2
  let vi : InteriorVertex C.centers := ⟨v,C.block_subset_nonowners hv⟩
  let ai : InteriorVertex C.centers := ⟨a,C.block_subset_nonowners ha⟩
  let wi : InteriorVertex C.centers := ⟨w,C.block_subset_nonowners hwB⟩
  have hav := C.block_pair_avoids vi wi ai hv hwB
    (fun h => hva.1 (congrArg Subtype.val h).symm)
    (fun h => hwne.2 (congrArg Subtype.val h).symm)
  have hvw := C.block_pair_avoids wi ai vi hwB ha
    (fun h => hwne.1 (congrArg Subtype.val h).symm)
    (fun h => hva.1 (congrArg Subtype.val h))
  obtain ⟨q₁,hb₁,ho₁,havoidA⟩ := C.avoidingPathChain ai vi wi hav.2.2
  obtain ⟨q₂,hb₂,ho₂,havoidV⟩ := C.avoidingPathChain vi wi ai hvw.2.2
  let e := C.actualPairEdge v a hva
  let cycle := q₁ + q₂ + C.edgeIndicator e
  have hclosed : C.edgeBoundary cycle = 0 := by
    dsimp [cycle]
    rw [map_add,map_add,hb₁,hb₂,C.edgeIndicator_boundary]
    change (C.vertexIndicator v + C.vertexIndicator w) +
      (C.vertexIndicator w + C.vertexIndicator a) +
      (C.vertexIndicator v + C.vertexIndicator a) = 0
    calc
      (C.vertexIndicator v + C.vertexIndicator w) +
          (C.vertexIndicator w + C.vertexIndicator a) +
          (C.vertexIndicator v + C.vertexIndicator a) =
        (C.vertexIndicator v + C.vertexIndicator v) +
          (C.vertexIndicator w + C.vertexIndicator w) +
          (C.vertexIndicator a + C.vertexIndicator a) := by abel
      _ = 0 := by simp only [C.vertexIndicator_add_self,add_zero]
  have howner : ∀ (q : ActualEdge C.centers) (o : Fin C.siteCount),
      o ∈ C.owners → o ∈ q.val → cycle q = 0 := by
    intro q o ho hoq
    change (q₁ q + q₂ q) + C.edgeIndicator e q = 0
    simp only [ho₁ q o ho hoq,ho₂ q o ho hoq,
      show C.edgeIndicator e q = 0 from
        C.pairIndicator_owner_zero vi.property ai.property hva q o ho hoq,zero_add]
  let F := C.fillNonownerChain cycle hclosed howner
  have he : F.chain e = 1 := by
    change (q₁ e + q₂ e) + C.edgeIndicator e e = 1
    rw [havoidA e (Sym2.mem_iff.mpr (Or.inr rfl)),
      havoidV e (Sym2.mem_iff.mpr (Or.inl rfl))]
    simp [edgeIndicator]
  have hnonempty : (F.faces.filter (fun f => e.val ∈ f.linkTriangle.edges)).Nonempty := by
    by_contra hn
    have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    have hp := F.edge_parity e
    rw [hz,Finset.card_empty,Nat.cast_zero,he] at hp
    exact zero_ne_one hp
  obtain ⟨f,hf⟩ := hnonempty
  have hfFill := (Finset.mem_filter.mp hf).1
  have hfe := (Finset.mem_filter.mp hf).2
  have hlabels := (f.linkTriangle_edge v a).mp hfe
  refine ⟨f,(C.mem_blockFaces f).mpr ?_,hlabels.2.1,hlabels.2.2⟩
  intro x hx
  by_cases hxv : x = v
  · simpa only [hxv] using hv
  by_cases hxa : x = a
  · simpa only [hxa] using ha
  exact C.block_closed_under_two_neighbors hv ha hva.1 (F.faces_nonowners hfFill hx)
    (C.face_adjacency f hx hlabels.2.1 hxv)
    (C.face_adjacency f hx hlabels.2.2 hxa)

theorem fullBlock_origin_face_exists :
    ∃ f : C.Face, f ∈ C.blockFaces ∧ C.originLabel ∈ f.val := by
  have hrootI : C.originLabel ∉ unitBoundaryCells C.centers :=
    DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp C.root.property
  obtain ⟨j,hj⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors_nonempty
    C.prepared.private_points C.originLabel hrootI
  obtain ⟨f,hrootf,_⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face
    C.prepared.normalizedCover hrootI hj
  refine ⟨f,(C.mem_blockFaces f).mpr ?_,hrootf⟩
  intro i hi
  by_cases hir : i = C.originLabel
  · simpa only [hir] using C.originLabel_mem_block
  · exact C.cutData.deep_neighbors C.originLabel C.originLabel_mem_block
      (Finset.mem_sdiff.mp C.originLabel_deep).2 i
      (C.face_adjacency f hrootf hi (Ne.symm hir))

theorem block_vertex_has_face (v : Fin C.siteCount) (hv : v ∈ C.block) :
    ∃ f : C.Face, f ∈ C.blockFaces ∧ v ∈ f.val := by
  let vi : InteriorVertex C.centers := ⟨v,C.block_subset_nonowners hv⟩
  obtain ⟨p,_hp,hinside⟩ := C.block_walk_to_root vi hv
  by_cases he : vi = C.root
  · have hval : v = C.originLabel := congrArg Subtype.val he
    simpa only [hval] using C.fullBlock_origin_face_exists
  · have first {w : InteriorVertex C.centers} (q : C.nonownerSkeleton.Walk vi w)
        (hne : vi ≠ w) : ∃ x ∈ q.support, C.nonownerSkeleton.Adj vi x := by
      cases q with
      | nil => exact False.elim (hne rfl)
      | @cons _ x _ hvx q =>
          exact ⟨x, SimpleGraph.Walk.support_subset_support_cons q hvx q.start_mem_support, hvx⟩
    obtain ⟨x,hx,hvx⟩ := first p he
    obtain ⟨f,hf,hvf,_⟩ := C.blockEdge_has_blockFace hv (hinside x hx) hvx
    exact ⟨f,hf,hvf⟩

/-- A face path can be transported along any actual block-vertex path,
using the complete original block links at every shared vertex. -/
theorem blockFaces_reachable_along_walk {v w : InteriorVertex C.centers}
    (p : C.nonownerSkeleton.Walk v w) :
    (∀ x ∈ p.support, x.val ∈ C.block) →
    ∀ (f g : ↥C.blockFaces), v.val ∈ f.val.val → w.val ∈ g.val.val →
      C.blockFaceGraph.Reachable f g := by
  induction p with
  | nil =>
      intro _ f g hf hg
      exact C.blockFaces_reachable_of_shared_vertex f g hf hg
  | @cons v x w hvx p ih =>
      intro hinside f g hf hg
      have hvB : v.val ∈ C.block := hinside v (by simp)
      have hxB : x.val ∈ C.block := hinside x (by simp)
      obtain ⟨h,hh,hvh,hxh⟩ := C.blockEdge_has_blockFace hvB hxB hvx
      let H : ↥C.blockFaces := ⟨h,hh⟩
      have hstart := C.blockFaces_reachable_of_shared_vertex f H hf hvh
      have htail : ∀ y ∈ p.support, y.val ∈ C.block := by
        intro y hy
        exact hinside y (by simp only [SimpleGraph.Walk.support_cons,List.mem_cons]; exact Or.inr hy)
      exact hstart.trans (ih htail H g hxh hg)

theorem blockFaceGraph_connected : C.blockFaceGraph.Connected := by
  obtain ⟨f,hf,hrootf⟩ := C.fullBlock_origin_face_exists
  let anchor : ↥C.blockFaces := ⟨f,hf⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨anchor,?_⟩
  intro g
  let v := g.val.labels 0
  have hvg : v ∈ g.val.val := g.val.labels_mem 0
  have hvB := (C.mem_blockFaces g.val).mp g.property hvg
  let vi : InteriorVertex C.centers := ⟨v,C.block_subset_nonowners hvB⟩
  obtain ⟨p,_hp,hinside⟩ := C.block_walk_to_root vi hvB
  exact (C.blockFaces_reachable_along_walk p hinside g anchor hvg hrootf).symm



end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end
