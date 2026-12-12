module

public import DiskCovering.N25.Lower.Classification.B16CoreChecks
public import DiskCovering.N25.Lower.Classification.B16Layers
public import DiskCovering.N25.Lower.Classification.CentralEuler
public import DiskCovering.Geometry.CentralPatch.CentralPatchLink
public import DiskCovering.Geometry.Rod.InducedTriangleIncidence

@[expose] public section

/-!
Actual B16 core labels: the original ordered eight shell sites and the
original deep site covering the origin. All adjacency and all original
faces are transported through this single injective labeling. The finite
classification consumes true incidences and the proved E_Q = 16 count.
-/

namespace DiskCovering.N25.Lower.Classification.B16CoreActual

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N25.Lower.Classification.B16CoreModel
open scoped Classical
noncomputable section

theorem central_eq_interior {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count=16) : C.centralBlock=interiorSites C.center :=
  C.b16_central_eq_interior hB

theorem central_shell_eq {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count=16) : C.centralShell=shellSites C.center :=
  C.b16_central_shell_eq hB

theorem central_shell_card {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count=16) : C.centralShell.card=8 :=
  C.b16_central_shell_card hB

theorem deep_singleton {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count=16) : deepSites C.center={C.originSite.val} :=
  C.b16_deep_singleton hB

theorem boundary_size {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (hB : C.boundary.count=16) : D.size=8 := by
  have hh:=D.size_eq_shell_card
  change D.size=C.centralShell.card at hh
  rw [central_shell_card C hB] at hh
  exact hh

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
  (hB : C.boundary.count=16)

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
  if hv:v.val<8 then shellLabel C D hB ⟨v.val,hv⟩ else C.originSite.val

@[simp] theorem labelRaw_shell (v : Shell) :
    labelRaw C D hB (shellVertex v)=shellLabel C D hB v := by
  simp [labelRaw,shellVertex,v.isLt]

@[simp] theorem labelRaw_hub : labelRaw C D hB 8=C.originSite.val := by
  simp [labelRaw]

theorem labelRaw_injective : Function.Injective (labelRaw C D hB) := by
  intro a b hab
  by_cases ha:a.val<8
  · by_cases hb:b.val<8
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
  · by_cases hb:b.val<8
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

theorem label_hub : label C D hB 8=C.originSite.val := labelRaw_hub C D hB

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
  by_cases hv:v.val<8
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
      exact Finset.mem_image.mpr ⟨8,Finset.mem_univ _,(label_hub C D hB).trans hd.symm⟩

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
    shellLabel C D hB (finRotate 8 v)=
      D.vertex (finRotate D.size (Fin.cast (boundary_size C D hB).symm v)) := by
  apply congrArg D.vertex
  apply Fin.ext
  simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,boundary_size C D hB]

theorem consecutive_graph (v : Shell) :
    graph C D hB (shellVertex v) (shellVertex (finRotate 8 v)) := by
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
  · have he : finRotate 8 va=vb := by
      apply Fin.ext
      simpa only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,va,vb] using hab
    simpa only [he,ha',hb'] using consecutive_graph C D hB va
  · have he : finRotate 8 vb=va := by
      apply Fin.ext
      simpa only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,va,vb] using hba
    exact graph_symm C D hB b a
      (by simpa only [he,ha',hb'] using consecutive_graph C D hB vb)

theorem graph_shell_degree (v : Shell) :
    (Finset.univ.filter (fun w : Shell=>
      graph C D hB (shellVertex v) (shellVertex w))).card≤4 := by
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
  change T.card≤4
  omega

include hB in
theorem origin_neighbors_shell {j : Fin C.m}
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

theorem graph_hub_degree : 4≤(pullHub (graph C D hB)).card := by
  let N:=pullHub (graph C D hB)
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
    have make (a b : Vertex) (ha:a.val<8) (hb:b.val<8)
        (hstep:(a.val+1)%8=b.val) :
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

/-- The actual S chords and actual deep-site neighbors. -/
def chords : Finset Edge := pullChords (graph C D hB)
def neighbors : Finset Nat := pullNeighbors (graph C D hB)

theorem chords_subset : chords C D hB⊆chordPool := pullChords_subset _
theorem neighbors_subset : neighbors C D hB⊆Finset.range 8 := pullNeighbors_subset _

theorem actual_adjacency (a b : Vertex) :
    Adj (chords C D hB) (neighbors C D hB) a b ↔ graph C D hB a b :=
  pull_adjacency _ (graph_symm C D hB) (graph_loop C D hB) (graph_rim C D hB) a b

theorem neighbors_card_lower : 4≤(neighbors C D hB).card := by
  rw [neighbors,pullNeighbors_card]
  exact graph_hub_degree C D hB

theorem actual_shell_degree : ShellDegree (chords C D hB) :=
  pull_shell_degree _ (graph_symm C D hB) (graph_loop C D hB)
    (graph_rim C D hB) (graph_shell_degree C D hB)

theorem actual_graph_incidences : GraphIncidences (chords C D hB) (neighbors C D hB) :=
  pull_graph_incidences _ (graph_symm C D hB) (graph_loop C D hB)
    (graph_rim C D hB) (graph_face_incidence C D hB)

/-- All set transport uses the same original injective site labeling. -/
def transport (s : Finset Nat) : Finset (Fin C.m) :=
  (localVertices s).image (label C D hB)

def pullSet (f : Finset (Fin C.m)) : Finset Nat :=
  (Finset.univ.filter (fun v : Vertex => label C D hB v∈f)).image Fin.val

theorem mem_transport (v : Vertex) (s : Finset Nat) :
    label C D hB v∈transport C D hB s ↔ v.val∈s := by
  constructor
  · intro hh
    obtain ⟨w,hw,hwv⟩ := Finset.mem_image.mp hh
    have he : w=v := (label C D hB).injective hwv
    exact (mem_localVertices v s).mp (he ▸ hw)
  · intro hv
    exact Finset.mem_image.mpr ⟨v,(mem_localVertices v s).mpr hv,rfl⟩

theorem mem_pullSet (v : Vertex) (f : Finset (Fin C.m)) :
    v.val∈pullSet C D hB f ↔ label C D hB v∈f := by
  constructor
  · intro hh
    obtain ⟨w,hw,hwv⟩ := Finset.mem_image.mp hh
    have he : w=v := Fin.ext hwv
    simpa only [he] using (Finset.mem_filter.mp hw).2
  · intro hv
    exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩

theorem pullSet_subset (f : Finset (Fin C.m)) :
    pullSet C D hB f⊆Finset.range 9 := by
  intro i hi
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_range.mpr v.isLt

theorem transport_subset (s : Finset Nat) : transport C D hB s⊆C.centralBlock := by
  intro i hi
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
  exact label_mem C D hB v

theorem transport_pullSet {f : Finset (Fin C.m)} (hf : f⊆C.centralBlock) :
    transport C D hB (pullSet C D hB f)=f := by
  ext i
  constructor
  · intro hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
    exact (mem_pullSet C D hB v f).mp ((mem_localVertices v _).mp hv)
  · intro hi
    have hQ := hf hi
    rw [←label_image C D hB] at hQ
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hQ
    exact (mem_transport C D hB v _).mpr ((mem_pullSet C D hB v f).mpr hi)

theorem pullSet_transport {s : Finset Nat} (hs : s⊆Finset.range 9) :
    pullSet C D hB (transport C D hB s)=s := by
  ext i
  constructor
  · intro hi
    have hi9 := Finset.mem_range.mp (pullSet_subset C D hB _ hi)
    let v : Vertex := ⟨i,hi9⟩
    exact (mem_transport C D hB v s).mp ((mem_pullSet C D hB v _).mp hi)
  · intro hi
    let v : Vertex := ⟨i,Finset.mem_range.mp (hs hi)⟩
    exact (mem_pullSet C D hB v _).mpr ((mem_transport C D hB v s).mpr hi)

theorem transport_injective {s t : Finset Nat}
    (hs : s⊆Finset.range 9) (ht : t⊆Finset.range 9)
    (he : transport C D hB s=transport C D hB t) : s=t := by
  have hh := congrArg (pullSet C D hB) he
  simpa only [pullSet_transport C D hB hs,pullSet_transport C D hB ht] using hh

theorem transport_card {s : Finset Nat} (hs : s⊆Finset.range 9) :
    (transport C D hB s).card=s.card := by
  rw [transport,Finset.card_image_of_injective _ (label C D hB).injective]
  exact localVertices_card hs

theorem transport_pair (a b : Vertex) :
    transport C D hB {a.val,b.val}={label C D hB a,label C D hB b} := by
  simp only [transport,localVertices_pair,Finset.image_insert,Finset.image_singleton]

theorem transport_triple (a b c : Vertex) :
    transport C D hB {a.val,b.val,c.val}=
      {label C D hB a,label C D hB b,label C D hB c} := by
  simp only [transport,localVertices_triple,Finset.image_insert,Finset.image_singleton]

def edgeImage (e : Edge) : Finset (Fin C.m) := transport C D hB {e.1,e.2}

theorem edgeImage_sorted (a b : Vertex) :
    edgeImage C D hB (sortedEdge a.val b.val)=
      {label C D hB a,label C D hB b} := by
  rw [edgeImage,sortedEdge_pair,transport_pair]

theorem edgeImage_injective : Set.InjOn (edgeImage C D hB)
    (edges (chords C D hB) (neighbors C D hB)) := by
  intro e he f hf hef
  have heB := edges_bounds (chords_subset C D hB) (neighbors_subset C D hB) he
  have hfB := edges_bounds (chords_subset C D hB) (neighbors_subset C D hB) hf
  apply edge_pair_injective (edgePool_mem heB) (edgePool_mem hfB)
  exact transport_injective C D hB
    (by intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega))
    (by intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)) hef

/-- The finite sixteen-edge input is exactly the restriction of the
original Voronoi edge set to the original central block. -/
theorem actual_edges :
    (edges (chords C D hB) (neighbors C D hB)).image (edgeImage C D hB)=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges C.center C.centralBlock := by
  ext f
  constructor
  · intro hf
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
    have heB := edges_bounds (chords_subset C D hB) (neighbors_subset C D hB) he
    let a : Vertex := ⟨e.1,by omega⟩
    let b : Vertex := ⟨e.2,heB.2⟩
    have heq : sortedEdge a.val b.val=e := by
      ext <;> simp only [sortedEdge,a,b,min_eq_left heB.1.le,max_eq_right heB.1.le]
    have hab : graph C D hB a b := (actual_adjacency C D hB a b).mp
      (show sortedEdge a.val b.val∈edges (chords C D hB) (neighbors C D hB)
        from by simpa only [heq] using he)
    have hpair : edgeImage C D hB e={label C D hB a,label C D hB b} := by
      rw [←heq,edgeImage_sorted]
    rw [hpair]
    apply Finset.mem_filter.mpr
    refine ⟨(pair_mem_voronoiEdges_iff C.center _ _).mpr hab,?_⟩
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> exact label_mem C D hB _
  · intro hf
    have hff := Finset.mem_filter.mp hf
    have hc := ((mem_voronoiEdges_iff C.center f).mp hff.1).1
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
    have haQ := hff.2 (by simp : a∈({a,b} : Finset (Fin C.m)))
    have hbQ := hff.2 (by simp : b∈({a,b} : Finset (Fin C.m)))
    rw [←label_image C D hB] at haQ hbQ
    obtain ⟨u,hu,hua⟩ := Finset.mem_image.mp haQ
    obtain ⟨v,hv,hvb⟩ := Finset.mem_image.mp hbQ
    have hreal : graph C D hB u v := by
      change VoronoiAdjacent C.center _ _
      rw [hua,hvb]
      exact (pair_mem_voronoiEdges_iff C.center a b).mp hff.1
    refine Finset.mem_image.mpr ⟨sortedEdge u.val v.val,
      (actual_adjacency C D hB u v).mpr hreal,?_⟩
    rw [edgeImage_sorted,hua,hvb]

theorem chord_neighbor_count : (chords C D hB).card+(neighbors C D hB).card=8 := by
  have he := C.b16_central_edges_card hB
  rw [←actual_edges C D hB,Finset.card_image_of_injOn (edgeImage_injective C D hB),
    edges_card (chords_subset C D hB) (neighbors_subset C D hB)] at he
  omega

/-- This table is extracted from ALL original Q faces, before consulting
the finite catalog. -/
def actualFaces : Finset (Finset Nat) :=
  (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets C.center C.centralBlock).image (pullSet C D hB)

theorem actual_face_subset {s : Finset Nat} (hs : s∈actualFaces C D hB) :
    s⊆Finset.range 9 := by
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
  exact pullSet_subset C D hB f

theorem actual_face_transport {s : Finset Nat} (hs : s∈actualFaces C D hB) :
    transport C D hB s∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets C.center C.centralBlock := by
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
  rwa [transport_pullSet C D hB (Finset.mem_filter.mp hf).2]

theorem actual_face_card {s : Finset Nat} (hs : s∈actualFaces C D hB) : s.card=3 := by
  have hc := DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_card_three (actual_face_transport C D hB hs)
  rwa [transport_card C D hB (actual_face_subset C D hB hs)] at hc

theorem actual_face_adjacency {s : Finset Nat} (hs : s∈actualFaces C D hB)
    (a b : Vertex) (ha : a.val∈s) (hb : b.val∈s) (hne : a≠b) :
    graph C D hB a b := by
  have hf := (Finset.mem_filter.mp (actual_face_transport C D hB hs)).1
  obtain ⟨p,hp⟩ := ((mem_voronoiFaces_iff C.center _).mp hf).2
  refine ⟨(label C D hB).injective.ne hne,p,?_,?_⟩
  · exact hp _ ((mem_transport C D hB a s).mpr ha)
  · exact hp _ ((mem_transport C D hB b s).mpr hb)

theorem actualFaces_eq_cliques :
    actualFaces C D hB=cliqueFaces (chords C D hB) (neighbors C D hB) := by
  ext s
  constructor
  · intro hs
    obtain ⟨t,ht,hts⟩ := triangle_complete (actual_face_subset C D hB hs)
      (actual_face_card C D hB hs)
    have htB := triangle_bounds ht
    let a : Vertex := ⟨t.1,by omega⟩
    let b : Vertex := ⟨t.2.1,by omega⟩
    let c : Vertex := ⟨t.2.2,htB.2.2⟩
    have ha : a.val∈s := by rw [←hts]; simp [a,DiskCovering.N25.Lower.Classification.B16CoreModel.faceVertices]
    have hb : b.val∈s := by rw [←hts]; simp [b,DiskCovering.N25.Lower.Classification.B16CoreModel.faceVertices]
    have hc : c.val∈s := by rw [←hts]; simp [c,DiskCovering.N25.Lower.Classification.B16CoreModel.faceVertices]
    have hab := (actual_adjacency C D hB a b).mpr
      (actual_face_adjacency C D hB hs a b ha hb (by
        intro hh; have := congrArg Fin.val hh; change t.1=t.2.1 at this; omega))
    have hac := (actual_adjacency C D hB a c).mpr
      (actual_face_adjacency C D hB hs a c ha hc (by
        intro hh; have := congrArg Fin.val hh; change t.1=t.2.2 at this; omega))
    have hbc := (actual_adjacency C D hB b c).mpr
      (actual_face_adjacency C D hB hs b c hb hc (by
        intro hh; have := congrArg Fin.val hh; change t.2.1=t.2.2 at this; omega))
    have hedges : (t.1,t.2.1)∈edges (chords C D hB) (neighbors C D hB) ∧
        (t.1,t.2.2)∈edges (chords C D hB) (neighbors C D hB) ∧
        (t.2.1,t.2.2)∈edges (chords C D hB) (neighbors C D hB) := by
      simpa only [Adj,sortedEdge,a,b,c,Fin.val_mk,
        min_eq_left htB.1.le,max_eq_right htB.1.le,
        min_eq_left htB.2.1.le,max_eq_right htB.2.1.le,
        min_eq_left (lt_trans htB.1 htB.2.1).le,
        max_eq_right (lt_trans htB.1 htB.2.1).le] using And.intro hab (And.intro hac hbc)
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,hedges⟩,hts⟩
  · intro hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    have htt := Finset.mem_filter.mp ht
    have htB := triangle_bounds htt.1
    let a : Vertex := ⟨t.1,by omega⟩
    let b : Vertex := ⟨t.2.1,by omega⟩
    let c : Vertex := ⟨t.2.2,htB.2.2⟩
    have hab : graph C D hB a b := (actual_adjacency C D hB a b).mp (by
      simpa only [Adj,sortedEdge,a,b,Fin.val_mk,
        min_eq_left htB.1.le,max_eq_right htB.1.le] using htt.2.1)
    have hbc : graph C D hB b c := (actual_adjacency C D hB b c).mp (by
      simpa only [Adj,sortedEdge,b,c,Fin.val_mk,
        min_eq_left htB.2.1.le,max_eq_right htB.2.1.le] using htt.2.2.2)
    have hac : graph C D hB a c := (actual_adjacency C D hB a c).mp (by
      simpa only [Adj,sortedEdge,a,c,Fin.val_mk,
        min_eq_left (lt_trans htB.1 htB.2.1).le,
        max_eq_right (lt_trans htB.1 htB.2.1).le] using htt.2.2.1)
    have hf : transport C D hB (DiskCovering.N25.Lower.Classification.B16CoreModel.faceVertices t)∈
        DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets C.center C.centralBlock := by
      apply Finset.mem_filter.mpr
      refine ⟨?_,transport_subset C D hB _⟩
      change transport C D hB {a.val,b.val,c.val}∈voronoiFaces C.center
      rw [transport_triple]
      exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
        C.normalizedCover C.private_points hab hbc (graph_symm C D hB a c hac)
    refine Finset.mem_image.mpr ⟨transport C D hB (DiskCovering.N25.Lower.Classification.B16CoreModel.faceVertices t),hf,?_⟩
    exact pullSet_transport C D hB (triangle_vertices_subset htt.1)

/-- Every actual face is present, and every listed face is actual, with
the same original three sites. -/
theorem actual_faces_transport :
    (actualFaces C D hB).image (transport C D hB)=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets C.center C.centralBlock := by
  ext f
  constructor
  · intro hf
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hf
    exact actual_face_transport C D hB hs
  · intro hf
    exact Finset.mem_image.mpr ⟨pullSet C D hB f,
      Finset.mem_image.mpr ⟨f,hf,rfl⟩,
      transport_pullSet C D hB (Finset.mem_filter.mp hf).2⟩

theorem actual_faces_card : (actualFaces C D hB).card=8 := by
  have hinj : Set.InjOn (transport C D hB) (actualFaces C D hB) := by
    intro s hs t ht he
    exact transport_injective C D hB (actual_face_subset C D hB hs)
      (actual_face_subset C D hB ht) he
  have hh := C.b16_central_faces_card hB
  rwa [←actual_faces_transport C D hB,Finset.card_image_of_injOn hinj] at hh

/-- Every prepared B16 cover enters the checked 22-core population.
The equality refers to the complete actual face set and one common D8
relabeling. It carries no symmetry or fixed-contact-graph premise. -/
theorem actual_core : ∃ i : Fin DiskCovering.N25.Lower.Classification.B16CoreData.actual.size,
    SameCore (catalogFaces DiskCovering.N25.Lower.Classification.B16CoreData.actual i) (actualFaces C D hB) := by
  rw [actualFaces_eq_cliques]
  exact DiskCovering.N25.Lower.Classification.B16CoreChecks.complete (chords_subset C D hB) (neighbors_subset C D hB)
    (chord_neighbor_count C D hB) (neighbors_card_lower C D hB)
    (actual_shell_degree C D hB) (actual_graph_incidences C D hB)

theorem actual_wheel (hK : (neighbors C D hB).card=8) :
    chords C D hB=∅ ∧ neighbors C D hB=Finset.range 8 :=
  wheel_of_degree_eight (neighbors_subset C D hB) (chord_neighbor_count C D hB) hK

theorem actual_wheel_adjacency (hK : (neighbors C D hB).card=8) (a b : Vertex) :
    graph C D hB a b ↔ rimEdge a b ∨ (a=8 ∧ b.val<8) ∨ (b=8 ∧ a.val<8) := by
  have hw := actual_wheel C D hB hK
  rw [←actual_adjacency C D hB a b,hw.1,hw.2]
  have hh : ∀ a b : Vertex,Adj ∅ (Finset.range 8) a b ↔
      rimEdge a b ∨ (a=8 ∧ b.val<8) ∨ (b=8 ∧ a.val<8) := by decide +kernel
  exact hh a b


end
end DiskCovering.N25.Lower.Classification.B16CoreActual
