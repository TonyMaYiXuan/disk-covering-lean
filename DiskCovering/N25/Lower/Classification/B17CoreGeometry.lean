module

public import DiskCovering.N25.Lower.Classification.B17CoreModel
public import DiskCovering.Geometry.CentralPatch.CentralPatchLink
public import DiskCovering.Geometry.Rod.InducedTriangleIncidence

@[expose] public section

/-!
The actual B17 central block is labeled by its seven original shell sites
and its one original deep site.  Every adjacency and every triangle count
is transported through this injective labeling.  The only input beyond
Prepared25 is the actual central-boundary data, whose construction is a
separate geometric theorem; no proposed core-membership premise appears.
-/

namespace DiskCovering.N25.Lower.Classification.B17CoreActual

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N25.Lower.Classification.B17CoreCatalog
open scoped Classical
noncomputable section

theorem central_eq_interior {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count=17) : C.centralBlock=interiorSites C.center := by
  apply Finset.eq_of_subset_of_card_le C.centralCutData.interior
  rw [(C.b17_layer_counts hB).2.1]
  exact C.central_block_eight

theorem central_shell_eq {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count=17) : C.centralShell=shellSites C.center := by
  change C.centralBlock∩shellSites C.center=shellSites C.center
  rw [central_eq_interior C hB]
  exact Finset.inter_eq_right.mpr (Finset.filter_subset _ _)

theorem central_shell_card {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count=17) : C.centralShell.card=7 := by
  rw [central_shell_eq C hB]
  exact (C.b17_layer_counts hB).2.2.1

theorem deep_singleton {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count=17) : deepSites C.center={C.originSite.val} := by
  obtain ⟨z,hz⟩:=Finset.card_eq_one.mp (C.b17_layer_counts hB).2.2.2
  have hmem:=C.originSite_deep
  rw [hz,Finset.mem_singleton] at hmem
  simpa only [←hmem] using hz

theorem boundary_size {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (hB : C.boundary.count=17) : D.size=7 := by
  have hh:=D.size_eq_shell_card
  change D.size=C.centralShell.card at hh
  rw [central_shell_card C hB] at hh
  exact hh

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
  (hB : C.boundary.count=17)

def shellLabel (v : Shell) : Fin C.m :=
  D.vertex (Fin.cast (boundary_size C D hB).symm v)

theorem shellLabel_mem (v : Shell) : shellLabel C D hB v∈C.centralShell :=
  D.vertex_mem _

theorem shellLabel_injective : Function.Injective (shellLabel C D hB) := by
  intro v w hvw
  apply Fin.ext
  have hh:=congrArg Fin.val (D.vertex.injective hvw)
  exact hh

def labelRaw (v : Vertex) : Fin C.m :=
  if hv:v.val<7 then shellLabel C D hB ⟨v.val,hv⟩ else C.originSite.val

@[simp] theorem labelRaw_shell (v : Shell) :
    labelRaw C D hB (shellVertex v)=shellLabel C D hB v := by
  simp [labelRaw,shellVertex,v.isLt]

@[simp] theorem labelRaw_hub : labelRaw C D hB 7=C.originSite.val := by
  simp [labelRaw]

theorem labelRaw_injective : Function.Injective (labelRaw C D hB) := by
  intro a b hab
  by_cases ha:a.val<7
  · by_cases hb:b.val<7
    · have hh:=(shellLabel_injective C D hB)
        (show shellLabel C D hB ⟨a.val,ha⟩=shellLabel C D hB ⟨b.val,hb⟩ from
          by simpa only [labelRaw,dite_eq_left ha,dite_eq_left hb] using hab)
      have hv := congrArg (fun v : Shell => v.val) hh
      exact Fin.ext hv
    · have he : shellLabel C D hB ⟨a.val,ha⟩=C.originSite.val := by
        simpa only [labelRaw,dite_eq_left ha,dite_eq_right hb] using hab
      have hs:=(Finset.mem_inter.mp (shellLabel_mem C D hB ⟨a.val,ha⟩)).2
      rw [he] at hs
      exact False.elim ((Finset.mem_sdiff.mp C.originSite_deep).2 hs)
  · by_cases hb:b.val<7
    · have he : C.originSite.val=shellLabel C D hB ⟨b.val,hb⟩ := by
        simpa only [labelRaw,dite_eq_right ha,dite_eq_left hb] using hab
      have hs:=(Finset.mem_inter.mp (shellLabel_mem C D hB ⟨b.val,hb⟩)).2
      rw [←he] at hs
      exact False.elim ((Finset.mem_sdiff.mp C.originSite_deep).2 hs)
    · apply Fin.ext
      have ha8:=a.isLt
      have hb8:=b.isLt
      omega

def label : Vertex ↪ Fin C.m := ⟨labelRaw C D hB,labelRaw_injective C D hB⟩

theorem label_shell (v : Shell) : label C D hB (shellVertex v)=shellLabel C D hB v :=
  labelRaw_shell C D hB v

theorem label_hub : label C D hB 7=C.originSite.val := labelRaw_hub C D hB

theorem shellLabel_image : Finset.univ.image (shellLabel C D hB)=C.centralShell := by
  ext j
  constructor
  · rintro hj
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hj
    exact shellLabel_mem C D hB v
  · intro hj
    have hj' : j∈C.centralBlock∩shellSites C.center:=hj
    rw [←D.vertex_image] at hj'
    obtain ⟨i,hi,hij⟩:=Finset.mem_image.mp hj'
    refine Finset.mem_image.mpr ⟨Fin.cast (boundary_size C D hB) i,Finset.mem_univ _,?_⟩
    simpa [shellLabel] using hij

theorem label_mem (v : Vertex) : label C D hB v∈C.centralBlock := by
  by_cases hv:v.val<7
  · change labelRaw C D hB v∈C.centralBlock
    rw [labelRaw,dite_eq_left hv]
    exact (Finset.mem_inter.mp
      (shellLabel_mem C D hB ⟨v.val,hv⟩)).1
  · change labelRaw C D hB v∈C.centralBlock
    rw [labelRaw,dite_eq_right hv]
    exact C.central_origin_mem

theorem label_image : Finset.univ.image (label C D hB)=C.centralBlock := by
  ext j
  constructor
  · rintro hj
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hj
    exact label_mem C D hB v
  · intro hj
    by_cases hs:j∈shellSites C.center
    · have hm : j∈C.centralShell:=Finset.mem_inter.mpr ⟨hj,hs⟩
      rw [←shellLabel_image C D hB] at hm
      obtain ⟨v,hv,hvj⟩:=Finset.mem_image.mp hm
      exact Finset.mem_image.mpr ⟨shellVertex v,Finset.mem_univ _,
        (label_shell C D hB v).trans hvj⟩
    · have hd : j∈deepSites C.center :=
        Finset.mem_sdiff.mpr ⟨C.centralCutData.interior hj,hs⟩
      rw [deep_singleton C hB,Finset.mem_singleton] at hd
      exact Finset.mem_image.mpr ⟨7,Finset.mem_univ _,(label_hub C D hB).trans hd.symm⟩

def graph (a b : Vertex) : Prop :=
  VoronoiAdjacent C.center (label C D hB a) (label C D hB b)

theorem graph_symm (a b : Vertex) (hab : graph C D hB a b) : graph C D hB b a := by
  obtain ⟨hne,w,ha,hb⟩:=hab
  exact ⟨hne.symm,w,hb,ha⟩

theorem graph_loop (a : Vertex) : ¬graph C D hB a a := fun h=>h.1 rfl

theorem shellLabel_cast (i : Fin D.size) :
    shellLabel C D hB (Fin.cast (boundary_size C D hB) i)=D.vertex i := by
  simp [shellLabel]

theorem shellLabel_rotate (v : Shell) :
    shellLabel C D hB (finRotate 7 v)=
      D.vertex (finRotate D.size (Fin.cast (boundary_size C D hB).symm v)) := by
  apply congrArg D.vertex
  apply Fin.ext
  simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,boundary_size C D hB]

theorem consecutive_graph (v : Shell) :
    graph C D hB (shellVertex v) (shellVertex (finRotate 7 v)) := by
  let i:=Fin.cast (boundary_size C D hB).symm v
  obtain ⟨d,hd,ha,hb,hne,_,_,_⟩:=directed_edge_owners C.normalizedCover
    (D.insideFace i) (D.inside_edge i)
  change VoronoiAdjacent C.center _ _
  rw [label_shell,label_shell,shellLabel_rotate]
  refine ⟨hne,(D.insideFace i).witness,?_,?_⟩
  · exact (D.insideFace i).witness_mem C.normalizedCover.no_three_collinear _ ha
  · exact (D.insideFace i).witness_mem C.normalizedCover.no_three_collinear _ hb

theorem graph_rim (a b : Vertex) (hab : rimEdge a b) : graph C D hB a b := by
  obtain ⟨ha,hb,hstep⟩:=hab
  let va : Shell:=⟨a.val,ha⟩
  let vb : Shell:=⟨b.val,hb⟩
  have ha' : shellVertex va=a:=Fin.ext rfl
  have hb' : shellVertex vb=b:=Fin.ext rfl
  rcases hstep with hab | hba
  · have he : finRotate 7 va=vb := by
      apply Fin.ext
      simpa only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,va,vb] using hab
    simpa only [he,ha',hb'] using consecutive_graph C D hB va
  · have he : finRotate 7 vb=va := by
      apply Fin.ext
      simpa only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,va,vb] using hba
    exact graph_symm C D hB b a
      (by simpa only [he,ha',hb'] using consecutive_graph C D hB vb)

theorem graph_shell_degree (v : Shell) :
    (Finset.univ.filter (fun w : Shell=>
      graph C D hB (shellVertex v) (shellVertex w))).card≤3 := by
  let T : Finset Shell:=Finset.univ.filter (fun w=>
    graph C D hB (shellVertex v) (shellVertex w))
  have himage : T.image (shellLabel C D hB)=
      C.centralShell.filter (VoronoiAdjacent C.center (shellLabel C D hB v)) := by
    ext j
    constructor
    · intro hj
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hj
      have hg:=(Finset.mem_filter.mp hw).2
      apply Finset.mem_filter.mpr
      refine ⟨shellLabel_mem C D hB w,?_⟩
      simpa only [graph,label_shell] using hg
    · intro hj
      have hh:=Finset.mem_filter.mp hj
      have hmem:=hh.1
      rw [←shellLabel_image C D hB] at hmem
      obtain ⟨w,hw,hwj⟩:=Finset.mem_image.mp hmem
      apply Finset.mem_image.mpr
      refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hwj⟩
      simpa only [graph,label_shell,hwj] using hh.2
  have hq:=C.block_shell_neighbor_quota C.centralCutData (shellLabel_mem C D hB v)
  change (C.centralShell.filter
    (VoronoiAdjacent C.center (shellLabel C D hB v))).card+4≤C.centralShell.card at hq
  rw [central_shell_card C hB,←himage,
    Finset.card_image_of_injective _ (shellLabel_injective C D hB)] at hq
  change T.card≤3
  omega

theorem origin_neighbors_shell (hB : C.boundary.count=17) {j : Fin C.m}
    (hj : VoronoiAdjacent C.center C.originSite.val j) : j∈C.centralShell := by
  have hI:=DiskCovering.Geometry.CentralPatch.CentralRootBlock.deep_neighbor_interior C.originSite.property
    (Finset.mem_sdiff.mp C.originSite_deep).2 hj
  have hs : j∈shellSites C.center := by
    by_contra hnot
    have hz : j∈deepSites C.center:=Finset.mem_sdiff.mpr ⟨hI,hnot⟩
    rw [deep_singleton C hB,Finset.mem_singleton] at hz
    exact hj.1 hz.symm
  rw [central_shell_eq C hB]
  exact hs

theorem graph_hub_degree : 4≤(pullNeighbors (graph C D hB)).card := by
  let N:=pullNeighbors (graph C D hB)
  have himage : N.image (shellLabel C D hB)=
      DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.center C.originSite.val := by
    ext j
    constructor
    · intro hj
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hj
      have hh:=(Finset.mem_filter.mp hv).2
      apply DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr
      simpa only [graph,label_hub,label_shell] using hh
    · intro hj
      have hadj:=DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hj
      have hs:=origin_neighbors_shell C hB hadj
      rw [←shellLabel_image C D hB] at hs
      obtain ⟨v,hv,hvj⟩:=Finset.mem_image.mp hs
      apply Finset.mem_image.mpr
      refine ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hvj⟩
      simpa only [graph,label_hub,label_shell,hvj] using hadj
  have hq:=DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four
    C.normalizedCover C.private_points C.originSite.val
    (mem_interiorSites.mp C.originSite.property)
  rw [←himage,Finset.card_image_of_injective _ (shellLabel_injective C D hB)] at hq
  exact hq

def boundaryIndex (i : Fin D.size) : Vertex :=
  shellVertex (Fin.cast (boundary_size C D hB) i)

theorem label_boundaryIndex (i : Fin D.size) :
    label C D hB (boundaryIndex C D hB i)=D.vertex i := by
  rw [boundaryIndex,label_shell,shellLabel_cast]

theorem pullback_rim (a b : Vertex) :
    ((label C D hB a,label C D hB b)∈rim C.center C.centralBlock ∨
     (label C D hB b,label C D hB a)∈rim C.center C.centralBlock) ↔ rimEdge a b := by
  rw [DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.Data.rim_pair_iff_cycle D]
  have idx (v : Vertex) (i : Fin D.size) (hv : label C D hB v=D.vertex i) :
      v=boundaryIndex C D hB i :=
    (label C D hB).injective (hv.trans (label_boundaryIndex C D hB i).symm)
  constructor
  · rintro ⟨i,(⟨ha,hb⟩ | ⟨hb,ha⟩)⟩
    · rw [idx a i ha,idx b (finRotate D.size i) hb]
      unfold rimEdge boundaryIndex shellVertex
      simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      have hi:=i.isLt
      have hn:=boundary_size C D hB
      refine ⟨by omega,?_,Or.inl ?_⟩
      · have hh:=(finRotate D.size i).isLt
        simpa only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hn] using hh
      · simp only [hn]
    · rw [idx b i hb,idx a (finRotate D.size i) ha]
      unfold rimEdge boundaryIndex shellVertex
      simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      have hi:=i.isLt
      have hn:=boundary_size C D hB
      refine ⟨?_,by omega,Or.inr ?_⟩
      · have hh:=(finRotate D.size i).isLt
        simpa only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hn] using hh
      · simp only [hn]
  · intro hab
    obtain ⟨ha,hb,hstep⟩:=hab
    have make (a b : Vertex) (ha:a.val<7) (hb:b.val<7)
        (hstep:(a.val+1)%7=b.val) :
        ∃ i : Fin D.size,label C D hB a=D.vertex i ∧
          label C D hB b=D.vertex (finRotate D.size i) := by
      let i:=Fin.cast (boundary_size C D hB).symm (⟨a.val,ha⟩ : Shell)
      have hai : a=boundaryIndex C D hB i := by apply Fin.ext; rfl
      have hbi : b=boundaryIndex C D hB (finRotate D.size i) := by
        apply Fin.ext
        simp only [boundaryIndex,shellVertex,Fin.val_mk,Fin.val_cast,
          DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,i,boundary_size C D hB]
        exact hstep.symm
      exact ⟨i,by rw [hai,label_boundaryIndex],by rw [hbi,label_boundaryIndex]⟩
    rcases hstep with hab | hba
    · obtain ⟨i,hai,hbi⟩:=make a b ha hb hab
      exact ⟨i,Or.inl ⟨hai,hbi⟩⟩
    · obtain ⟨i,hbi,hai⟩:=make b a hb ha hba
      exact ⟨i,Or.inr ⟨hbi,hai⟩⟩

theorem graph_face_incidence (a b : Vertex) (hab : graph C D hB a b) :
    (Finset.univ.filter (fun v : Vertex=>graph C D hB a v ∧ graph C D hB b v)).card=
      if rimEdge a b then 1 else 2 := by
  have hcount:=DiskCovering.Geometry.Rod.InducedTriangleIncidence.common_neighbors_card
    C.normalizedCover C.private_points C.centralBlock (label C D hB)
    (label_image C D hB) hab
  change _=(pairFaces C.center C.centralBlock (label C D hB a) (label C D hB b)).card
    at hcount
  change (Finset.univ.filter (fun v : Vertex =>
    VoronoiAdjacent C.center (label C D hB a) (label C D hB v) ∧
    VoronoiAdjacent C.center (label C D hB b) (label C D hB v))).card = _
  rw [hcount]
  have hne : (pairFaces C.center C.centralBlock (label C D hB a)
      (label C D hB b)).Nonempty := by
    obtain ⟨f,hfa,hfb,hfQ⟩:=DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_edge_has_face
      C.normalizedCover C.originSite (Finset.mem_sdiff.mp C.originSite_deep).2
      C.deep_in_centralBlock (by
        have hc := C.central_block_eight
        change 8 ≤ (originalBlock C.originSite).card at hc
        omega)
      (label_mem C D hB a) (label_mem C D hB b) hab
    exact ⟨f,mem_pairFaces.mpr ⟨hfQ,hfa,hfb⟩⟩
  rw [DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pair_card C.normalizedCover hab.1 hne]
  have hcycle := pullback_rim C D hB a b
  by_cases hr : rimEdge a b
  · rw [ite_eq_left hr, ite_eq_left (hcycle.mpr hr)]
  · rw [ite_eq_right hr, ite_eq_right (fun hh => hr (hcycle.mp hh))]

/-- The returned dihedral map preserves the complete physical adjacency,
including every hub edge and every shell diagonal. -/
theorem actual_role_adjacency {k : Fin 3} {shift : Shell} {reverse : Bool}
    (hM : pullChords (graph C D hB)=(roleChords k).image (turnChord shift reverse))
    (hN : pullNeighbors (graph C D hB)=(roleNeighbors k).image (turnVertex shift reverse))
    (a b : Vertex) :
    Adj (roleChords k) (roleNeighbors k) a b ↔
      VoronoiAdjacent C.center (label C D hB (turnFull shift reverse a))
        (label C D hB (turnFull shift reverse b)) := by
  have hp:=pull_adjacency (graph C D hB) (graph_symm C D hB)
    (graph_loop C D hB) (graph_rim C D hB)
    (turnFull shift reverse a) (turnFull shift reverse b)
  rw [hM,hN,role_adjacency_transport] at hp
  exact hp


end
end DiskCovering.N25.Lower.Classification.B17CoreActual
