module

public import DiskCovering.N25.Lower.Classification.GeneralCentralCoreBasic
public import DiskCovering.N25.Lower.Classification.CentralEuler
public import DiskCovering.Geometry.CentralPatch.CentralPatchLink
public import DiskCovering.Geometry.Rod.InducedTriangleIncidence

@[expose] public section

/-!
One original-label transport for every central shell/deep count.  The deep
labels enumerate ALL actual deep sites, which already lie in the central
block.  The shell labels are the unchanged ordered central boundary.  No
claim that the central block contains every interior site is needed: its
actual complement is left untouched throughout.
-/
namespace DiskCovering.N25.Lower.Classification.GeneralCentralCoreActual

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N25.Lower.Classification.GeneralCentralCore
open scoped Classical
noncomputable section

structure Parameters {ρ : ℝ} (C : Prepared25 ρ) (k d : Nat) : Prop where
  shell : C.centralShell.card=k
  deep : (deepSites C.center).card=d

theorem central_shell_card {ρ : ℝ} {k d : Nat}
    (C : Prepared25 ρ) (P : Parameters C k d) : C.centralShell.card=k := P.shell

theorem central_card {ρ : ℝ} {k d : Nat}
    (C : Prepared25 ρ) (P : Parameters C k d) : C.centralBlock.card=k+d := by
  have h := C.central_layers_card
  rw [P.shell,P.deep] at h
  omega

theorem boundary_size {ρ : ℝ} {k d : Nat} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (P : Parameters C k d) : D.size=k := by
  have h := D.size_eq_shell_card
  change D.size=C.centralShell.card at h
  exact h.trans P.shell

theorem central_edges_card {ρ : ℝ} {k d : Nat} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (P : Parameters C k d) :
    (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges C.center C.centralBlock).card+k+3=3*(k+d) := by
  simpa only [boundary_size C D P,central_card C P] using C.central_edge_count D

theorem central_faces_card {ρ : ℝ} {k d : Nat} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (P : Parameters C k d) :
    (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets C.center C.centralBlock).card+k+2=2*(k+d) := by
  simpa only [boundary_size C D P,central_card C P] using C.central_face_count D

variable {ρ : ℝ} {k d : Nat} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (P : Parameters C k d)

def shellLabel (v : (Fin k)) : Fin C.m :=
  D.vertex (Fin.cast (boundary_size C D P).symm v)

theorem shellLabel_mem (v : (Fin k)) : shellLabel C D P v∈C.centralShell := D.vertex_mem _
theorem shellLabel_injective : Function.Injective (shellLabel C D P) := by
  intro v w hvw
  exact Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (D.vertex.injective hvw))

def deepEquiv : Fin d ≃ {z // z∈deepSites C.center} :=
  (Finset.equivFinOfCardEq P.deep).symm

def deepLabel (z : Fin d) : Fin C.m := (deepEquiv C P z).val

theorem deepLabel_mem (z : Fin d) : deepLabel C P z∈deepSites C.center :=
  (deepEquiv C P z).property

theorem deepLabel_injective : Function.Injective (deepLabel C P) := by
  intro a b hab
  exact (deepEquiv C P).injective (Subtype.ext hab)

theorem deepLabel_surjective {z : Fin C.m} (hz : z∈deepSites C.center) :
    ∃ i : Fin d,deepLabel C P i=z := by
  refine ⟨(deepEquiv C P).symm ⟨z,hz⟩,?_⟩
  exact congrArg Subtype.val ((deepEquiv C P).apply_symm_apply ⟨z,hz⟩)

def originIndex : Fin d :=
  (deepEquiv C P).symm ⟨C.originSite.val,C.originSite_deep⟩

theorem originIndex_label : deepLabel C P (originIndex C P)=C.originSite.val :=
  congrArg Subtype.val ((deepEquiv C P).apply_symm_apply ⟨C.originSite.val,C.originSite_deep⟩)

def labelRaw (v : (Fin (k+d))) : Fin C.m :=
  if hv:v.val<k then shellLabel C D P ⟨v.val,hv⟩
  else deepLabel C P ⟨v.val-k,by have := v.isLt; omega⟩

@[simp] theorem labelRaw_shell (v : (Fin k)) :
    labelRaw C D P (shellVertex v)=shellLabel C D P v := by
  simp [labelRaw,shellVertex,v.isLt]

@[simp] theorem labelRaw_deep (z : Fin d) :
    labelRaw C D P (deepVertex z)=deepLabel C P z := by
  simp [labelRaw,deepVertex]

theorem labelRaw_injective : Function.Injective (labelRaw C D P) := by
  intro a b hab
  by_cases ha:a.val<k
  · by_cases hb:b.val<k
    · have hh:=(shellLabel_injective C D P)
        (show shellLabel C D P ⟨a.val,ha⟩=shellLabel C D P ⟨b.val,hb⟩ from
          by simpa only [labelRaw,dite_eq_left ha,dite_eq_left hb] using hab)
      have hh' := congrArg Fin.val hh
      exact Fin.ext hh'
    · have he : shellLabel C D P ⟨a.val,ha⟩=
          deepLabel C P ⟨b.val-k,by have := b.isLt; omega⟩ := by
        simpa only [labelRaw,dite_eq_left ha,dite_eq_right hb] using hab
      have hs:=(Finset.mem_inter.mp (shellLabel_mem C D P ⟨a.val,ha⟩)).2
      rw [he] at hs
      exact False.elim ((Finset.mem_sdiff.mp (deepLabel_mem C P _)).2 hs)
  · by_cases hb:b.val<k
    · have he : deepLabel C P ⟨a.val-k,by have := a.isLt; omega⟩=
          shellLabel C D P ⟨b.val,hb⟩ := by
        simpa only [labelRaw,dite_eq_right ha,dite_eq_left hb] using hab
      have hs:=(Finset.mem_inter.mp (shellLabel_mem C D P ⟨b.val,hb⟩)).2
      rw [←he] at hs
      exact False.elim ((Finset.mem_sdiff.mp (deepLabel_mem C P _)).2 hs)
    · have hh:=(deepLabel_injective C P)
        (show deepLabel C P ⟨a.val-k,by have := a.isLt; omega⟩=
          deepLabel C P ⟨b.val-k,by have := b.isLt; omega⟩ from
          by simpa only [labelRaw,dite_eq_right ha,dite_eq_right hb] using hab)
      apply Fin.ext
      have hh':=congrArg Fin.val hh
      change (a.val-k : Nat)=b.val-k at hh'
      omega

def label : (Fin (k+d)) ↪ Fin C.m := ⟨labelRaw C D P,labelRaw_injective C D P⟩
theorem label_shell (v : (Fin k)) : label C D P (shellVertex v)=shellLabel C D P v :=
  labelRaw_shell C D P v
theorem label_deep (z : Fin d) : label C D P (deepVertex z)=deepLabel C P z :=
  labelRaw_deep C D P z

theorem shellLabel_image : Finset.univ.image (shellLabel C D P)=C.centralShell := by
  ext j
  constructor
  · rintro hj
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hj
    exact shellLabel_mem C D P v
  · intro hj
    have hj' : j∈C.centralBlock∩shellSites C.center:=hj
    rw [←D.vertex_image] at hj'
    obtain ⟨i,hi,hij⟩:=Finset.mem_image.mp hj'
    refine Finset.mem_image.mpr ⟨Fin.cast (boundary_size C D P) i,Finset.mem_univ _,?_⟩
    simpa [shellLabel] using hij

theorem label_mem (v : (Fin (k+d))) : label C D P v∈C.centralBlock := by
  by_cases hv:v.val<k
  · change labelRaw C D P v∈C.centralBlock
    rw [labelRaw,dite_eq_left hv]
    exact (Finset.mem_inter.mp (shellLabel_mem C D P ⟨v.val,hv⟩)).1
  · change labelRaw C D P v∈C.centralBlock
    rw [labelRaw,dite_eq_right hv]
    exact C.deep_in_centralBlock (deepLabel_mem C P _)

theorem label_image : Finset.univ.image (label C D P)=C.centralBlock := by
  ext j
  constructor
  · rintro hj
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hj
    exact label_mem C D P v
  · intro hj
    by_cases hs:j∈shellSites C.center
    · have hm:j∈C.centralShell:=Finset.mem_inter.mpr ⟨hj,hs⟩
      rw [←shellLabel_image C D P] at hm
      obtain ⟨v,hv,hvj⟩:=Finset.mem_image.mp hm
      exact Finset.mem_image.mpr ⟨shellVertex v,Finset.mem_univ _,
        (label_shell C D P v).trans hvj⟩
    · have hd:j∈deepSites C.center:=Finset.mem_sdiff.mpr ⟨C.centralCutData.interior hj,hs⟩
      obtain ⟨z,hz⟩:=deepLabel_surjective C P hd
      exact Finset.mem_image.mpr ⟨deepVertex z,Finset.mem_univ _,(label_deep C D P z).trans hz⟩

def graph (a b : (Fin (k+d))) : Prop :=
  VoronoiAdjacent C.center (label C D P a) (label C D P b)

theorem graph_symm (a b : (Fin (k+d))) (hab : graph C D P a b) : graph C D P b a := by
  obtain ⟨hne,w,ha,hb⟩:=hab
  exact ⟨hne.symm,w,hb,ha⟩

theorem graph_loop (a : (Fin (k+d))) : ¬graph C D P a a := fun h=>h.1 rfl

theorem shellLabel_cast (i : Fin D.size) :
    shellLabel C D P (Fin.cast (boundary_size C D P) i)=D.vertex i := by
  simp [shellLabel]

theorem shellLabel_rotate (v : (Fin k)) :
    shellLabel C D P (finRotate k v)=
      D.vertex (finRotate D.size (Fin.cast (boundary_size C D P).symm v)) := by
  apply congrArg D.vertex
  apply Fin.ext
  simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,boundary_size C D P]

theorem consecutive_graph (v : (Fin k)) :
    graph C D P (shellVertex v) (shellVertex (finRotate k v)) := by
  let i:=Fin.cast (boundary_size C D P).symm v
  obtain ⟨d,hd,ha,hb,hne,_,_,_⟩:=directed_edge_owners C.normalizedCover
    (D.insideFace i) (D.inside_edge i)
  change VoronoiAdjacent C.center _ _
  rw [label_shell,label_shell,shellLabel_rotate]
  refine ⟨hne,(D.insideFace i).witness,?_,?_⟩
  · exact (D.insideFace i).witness_mem C.normalizedCover.no_three_collinear _ ha
  · exact (D.insideFace i).witness_mem C.normalizedCover.no_three_collinear _ hb

theorem graph_rim (a b : (Fin (k+d))) (hab : rimEdge k a b) : graph C D P a b := by
  obtain ⟨ha,hb,hstep⟩:=hab
  let va : (Fin k):=⟨a.val,ha⟩
  let vb : (Fin k):=⟨b.val,hb⟩
  have ha' : shellVertex va=a:=Fin.ext rfl
  have hb' : shellVertex vb=b:=Fin.ext rfl
  rcases hstep with hab | hba
  · have he : finRotate k va=vb := by
      apply Fin.ext
      simpa only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,va,vb] using hab
    simpa only [he,ha',hb'] using consecutive_graph C D P va
  · have he : finRotate k vb=va := by
      apply Fin.ext
      simpa only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,va,vb] using hba
    exact graph_symm C D P b a
      (by simpa only [he,ha',hb'] using consecutive_graph C D P vb)

theorem graph_shell_degree (v : (Fin k)) :
    (Finset.univ.filter (fun w : (Fin k)=>
      graph C D P (shellVertex v) (shellVertex w))).card+4≤k := by
  let T : Finset (Fin k):=Finset.univ.filter (fun w=>
    graph C D P (shellVertex v) (shellVertex w))
  have himage : T.image (shellLabel C D P)=
      C.centralShell.filter (VoronoiAdjacent C.center (shellLabel C D P v)) := by
    ext j
    constructor
    · intro hj
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hj
      have hg:=(Finset.mem_filter.mp hw).2
      apply Finset.mem_filter.mpr
      refine ⟨shellLabel_mem C D P w,?_⟩
      simpa only [graph,label_shell] using hg
    · intro hj
      have hh:=Finset.mem_filter.mp hj
      have hmem:=hh.1
      rw [←shellLabel_image C D P] at hmem
      obtain ⟨w,hw,hwj⟩:=Finset.mem_image.mp hmem
      apply Finset.mem_image.mpr
      refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hwj⟩
      simpa only [graph,label_shell,hwj] using hh.2
  have hq:=C.block_shell_neighbor_quota C.centralCutData (shellLabel_mem C D P v)
  change (C.centralShell.filter
    (VoronoiAdjacent C.center (shellLabel C D P v))).card+4≤C.centralShell.card at hq
  rw [central_shell_card C P,←himage,
    Finset.card_image_of_injective _ (shellLabel_injective C D P)] at hq
  change T.card+4≤k
  omega

theorem deep_neighbors_central (z : Fin d) {j : Fin C.m}
    (hj : VoronoiAdjacent C.center (deepLabel C P z) j) : j∈C.centralBlock :=
  C.centralCutData.deep_neighbors (deepLabel C P z)
    (C.deep_in_centralBlock (deepLabel_mem C P z))
    (Finset.mem_sdiff.mp (deepLabel_mem C P z)).2 j hj

theorem graph_deep_degree (z : Fin d) :
    4≤(Finset.univ.filter (fun v : (Fin (k+d))=>graph C D P (deepVertex z) v)).card := by
  let N:=Finset.univ.filter (fun v : (Fin (k+d))=>graph C D P (deepVertex z) v)
  have he : N.image (label C D P)=
      DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.center (deepLabel C P z) := by
    ext j
    constructor
    · intro hj
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hj
      apply DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr
      simpa only [graph,label_deep] using (Finset.mem_filter.mp hv).2
    · intro hj
      have hadj:=DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hj
      have hQ:=deep_neighbors_central C P z hadj
      rw [←label_image C D P] at hQ
      obtain ⟨v,hv,hvj⟩:=Finset.mem_image.mp hQ
      apply Finset.mem_image.mpr
      refine ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hvj⟩
      simpa only [graph,label_deep,hvj] using hadj
  have hq:=DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four
    C.normalizedCover C.private_points (deepLabel C P z)
    (mem_interiorSites.mp (Finset.mem_sdiff.mp (deepLabel_mem C P z)).1)
  rw [←he,Finset.card_image_of_injective _ (label C D P).injective] at hq
  exact hq

def boundaryIndex (i : Fin D.size) : (Fin (k+d)) :=
  shellVertex (Fin.cast (boundary_size C D P) i)

theorem label_boundaryIndex (i : Fin D.size) :
    label C D P (boundaryIndex C D P i)=D.vertex i := by
  rw [boundaryIndex,label_shell,shellLabel_cast]

theorem pullback_rim (a b : (Fin (k+d))) :
    ((label C D P a,label C D P b)∈rim C.center C.centralBlock ∨
     (label C D P b,label C D P a)∈rim C.center C.centralBlock) ↔ rimEdge k a b := by
  rw [D.rim_pair_iff_cycle]
  have idx (v : (Fin (k+d))) (i : Fin D.size) (hv : label C D P v=D.vertex i) :
      v=boundaryIndex C D P i :=
    (label C D P).injective (hv.trans (label_boundaryIndex C D P i).symm)
  constructor
  · rintro ⟨i,(⟨ha,hb⟩ | ⟨hb,ha⟩)⟩
    · rw [idx a i ha,idx b (finRotate D.size i) hb]
      unfold rimEdge boundaryIndex shellVertex
      simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      have hi:=i.isLt
      have hn:=boundary_size C D P
      refine ⟨by omega,?_,Or.inl ?_⟩
      · have hh:=(finRotate D.size i).isLt
        simpa only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hn] using hh
      · exact congrArg ((i.val+1)%·) hn.symm
    · rw [idx b i hb,idx a (finRotate D.size i) ha]
      unfold rimEdge boundaryIndex shellVertex
      simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      have hi:=i.isLt
      have hn:=boundary_size C D P
      refine ⟨?_,by omega,Or.inr ?_⟩
      · have hh:=(finRotate D.size i).isLt
        simpa only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hn] using hh
      · exact congrArg ((i.val+1)%·) hn.symm
  · intro hab
    obtain ⟨ha,hb,hstep⟩:=hab
    have make (a b : (Fin (k+d))) (ha:a.val<k) (hb:b.val<k)
        (hstep:(a.val+1)%k=b.val) :
        ∃ i : Fin D.size,label C D P a=D.vertex i ∧
          label C D P b=D.vertex (finRotate D.size i) := by
      let i:=Fin.cast (boundary_size C D P).symm (⟨a.val,ha⟩ : (Fin k))
      have hai : a=boundaryIndex C D P i := by apply Fin.ext; rfl
      have hbi : b=boundaryIndex C D P (finRotate D.size i) := by
        apply Fin.ext
        simp only [boundaryIndex,shellVertex,Fin.val_mk,Fin.val_cast,
          DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,i,boundary_size C D P]
        exact hstep.symm
      exact ⟨i,by rw [hai,label_boundaryIndex],by rw [hbi,label_boundaryIndex]⟩
    rcases hstep with hab | hba
    · obtain ⟨i,hai,hbi⟩:=make a b ha hb hab
      exact ⟨i,Or.inl ⟨hai,hbi⟩⟩
    · obtain ⟨i,hbi,hai⟩:=make b a hb ha hba
      exact ⟨i,Or.inr ⟨hbi,hai⟩⟩

theorem graph_face_incidence (a b : (Fin (k+d))) (hab : graph C D P a b) :
    (Finset.univ.filter (fun v : (Fin (k+d))=>graph C D P a v ∧ graph C D P b v)).card=
      if rimEdge k a b then 1 else 2 := by
  have hcount:=DiskCovering.Geometry.Rod.InducedTriangleIncidence.common_neighbors_card
    C.normalizedCover C.private_points C.centralBlock (label C D P)
    (label_image C D P) hab
  change (Finset.univ.filter (fun v : (Fin (k+d))=>graph C D P a v ∧ graph C D P b v)).card=
      (pairFaces C.center C.centralBlock (label C D P a) (label C D P b)).card
    at hcount
  rw [hcount]
  have hne : (pairFaces C.center C.centralBlock (label C D P a)
      (label C D P b)).Nonempty := by
    obtain ⟨f,hfa,hfb,hfQ⟩:=DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_edge_has_face
      C.normalizedCover C.originSite (Finset.mem_sdiff.mp C.originSite_deep).2
      C.deep_in_centralBlock
      (by have h8 := C.central_block_eight
          change 8≤(originalBlock C.originSite).card at h8
          omega)
      (label_mem C D P a) (label_mem C D P b) hab
    exact ⟨f,mem_pairFaces.mpr ⟨hfQ,hfa,hfb⟩⟩
  rw [DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.pair_card C.normalizedCover hab.1 hne]
  simp only [pullback_rim C D P a b]

/-- All set transport uses the same original injective site labeling. -/
def transport (s : Finset Nat) : Finset (Fin C.m) :=
  (localVertices s).image (label C D P)

def pullSet (f : Finset (Fin C.m)) : Finset Nat :=
  (Finset.univ.filter (fun v : (Fin (k+d)) => label C D P v∈f)).image Fin.val

theorem mem_transport (v : (Fin (k+d))) (s : Finset Nat) :
    label C D P v∈transport C D P s ↔ v.val∈s := by
  constructor
  · intro hh
    obtain ⟨w,hw,hwv⟩ := Finset.mem_image.mp hh
    have he : w=v := (label C D P).injective hwv
    exact (mem_localVertices v s).mp (he ▸ hw)
  · intro hv
    exact Finset.mem_image.mpr ⟨v,(mem_localVertices v s).mpr hv,rfl⟩

theorem mem_pullSet (v : (Fin (k+d))) (f : Finset (Fin C.m)) :
    v.val∈pullSet C D P f ↔ label C D P v∈f := by
  constructor
  · intro hh
    obtain ⟨w,hw,hwv⟩ := Finset.mem_image.mp hh
    have he : w=v := Fin.ext hwv
    simpa only [he] using (Finset.mem_filter.mp hw).2
  · intro hv
    exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩

theorem pullSet_subset (f : Finset (Fin C.m)) :
    pullSet C D P f⊆Finset.range (k+d) := by
  intro i hi
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_range.mpr v.isLt

theorem transport_subset (s : Finset Nat) : transport C D P s⊆C.centralBlock := by
  intro i hi
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
  exact label_mem C D P v

theorem transport_pullSet {f : Finset (Fin C.m)} (hf : f⊆C.centralBlock) :
    transport C D P (pullSet C D P f)=f := by
  ext i
  constructor
  · intro hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
    exact (mem_pullSet C D P v f).mp ((mem_localVertices v _).mp hv)
  · intro hi
    have hQ := hf hi
    rw [←label_image C D P] at hQ
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hQ
    exact (mem_transport C D P v _).mpr ((mem_pullSet C D P v f).mpr hi)

theorem pullSet_transport {s : Finset Nat} (hs : s⊆Finset.range (k+d)) :
    pullSet C D P (transport C D P s)=s := by
  ext i
  constructor
  · intro hi
    have hin := Finset.mem_range.mp (pullSet_subset C D P _ hi)
    let v : (Fin (k+d)) := ⟨i,hin⟩
    exact (mem_transport C D P v s).mp ((mem_pullSet C D P v _).mp hi)
  · intro hi
    let v : (Fin (k+d)) := ⟨i,Finset.mem_range.mp (hs hi)⟩
    exact (mem_pullSet C D P v _).mpr ((mem_transport C D P v s).mpr hi)

theorem transport_injective {s t : Finset Nat}
    (hs : s⊆Finset.range (k+d)) (ht : t⊆Finset.range (k+d))
    (he : transport C D P s=transport C D P t) : s=t := by
  have hh := congrArg (pullSet C D P) he
  simpa only [pullSet_transport C D P hs,pullSet_transport C D P ht] using hh

theorem transport_card {s : Finset Nat} (hs : s⊆Finset.range (k+d)) :
    (transport C D P s).card=s.card := by
  rw [transport,Finset.card_image_of_injective _ (label C D P).injective]
  exact localVertices_card hs

theorem transport_pair (a b : (Fin (k+d))) :
    transport C D P {a.val,b.val}={label C D P a,label C D P b} := by
  simp only [transport,localVertices_pair,Finset.image_insert,Finset.image_singleton]

theorem transport_triple (a b c : (Fin (k+d))) :
    transport C D P {a.val,b.val,c.val}=
      {label C D P a,label C D P b,label C D P c} := by
  simp only [transport,localVertices_triple,Finset.image_insert,Finset.image_singleton]


/-- This table is extracted from ALL original Q faces, before consulting
the finite catalog. -/
def actualFaces : Finset (Finset Nat) :=
  (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets C.center C.centralBlock).image (pullSet C D P)

theorem actual_face_subset {s : Finset Nat} (hs : s∈actualFaces C D P) :
    s⊆Finset.range (k+d) := by
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
  exact pullSet_subset C D P f

theorem actual_face_transport {s : Finset Nat} (hs : s∈actualFaces C D P) :
    transport C D P s∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets C.center C.centralBlock := by
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
  rwa [transport_pullSet C D P (Finset.mem_filter.mp hf).2]

theorem actual_face_card {s : Finset Nat} (hs : s∈actualFaces C D P) : s.card=3 := by
  have hc := DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_card_three (actual_face_transport C D P hs)
  rwa [transport_card C D P (actual_face_subset C D P hs)] at hc

theorem actual_face_adjacency {s : Finset Nat} (hs : s∈actualFaces C D P)
    (a b : (Fin (k+d))) (ha : a.val∈s) (hb : b.val∈s) (hne : a≠b) :
    graph C D P a b := by
  have hf := (Finset.mem_filter.mp (actual_face_transport C D P hs)).1
  obtain ⟨p,hp⟩ := ((mem_voronoiFaces_iff C.center _).mp hf).2
  refine ⟨(label C D P).injective.ne hne,p,?_,?_⟩
  · exact hp _ ((mem_transport C D P a s).mpr ha)
  · exact hp _ ((mem_transport C D P b s).mpr hb)

/-- Every actual face is present, and every listed face is actual, with
the same original three sites. -/
theorem actual_faces_transport :
    (actualFaces C D P).image (transport C D P)=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets C.center C.centralBlock := by
  ext f
  constructor
  · intro hf
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hf
    exact actual_face_transport C D P hs
  · intro hf
    exact Finset.mem_image.mpr ⟨pullSet C D P f,
      Finset.mem_image.mpr ⟨f,hf,rfl⟩,
      transport_pullSet C D P (Finset.mem_filter.mp hf).2⟩


theorem actual_faces_count : (actualFaces C D P).card+k+2=2*(k+d) := by
  have hinj : Set.InjOn (transport C D P) (actualFaces C D P) := by
    intro s hs t ht he
    exact transport_injective C D P (actual_face_subset C D P hs)
      (actual_face_subset C D P ht) he
  have h := central_faces_card C D P
  rwa [←actual_faces_transport C D P,Finset.card_image_of_injOn hinj] at h

/-- A three-clique of original central labels is an actual original face. -/
theorem actual_triangle (a b c : Fin (k+d))
    (hab : graph C D P a b) (hbc : graph C D P b c) (hca : graph C D P c a) :
    ({a.val,b.val,c.val} : Finset Nat)∈actualFaces C D P := by
  have hf : transport C D P {a.val,b.val,c.val}∈
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets C.center C.centralBlock := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,transport_subset C D P _⟩
    rw [transport_triple]
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
      C.normalizedCover C.private_points hab hbc hca
  refine Finset.mem_image.mpr ⟨transport C D P {a.val,b.val,c.val},hf,?_⟩
  apply pullSet_transport C D P
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)


end
end DiskCovering.N25.Lower.Classification.GeneralCentralCoreActual
