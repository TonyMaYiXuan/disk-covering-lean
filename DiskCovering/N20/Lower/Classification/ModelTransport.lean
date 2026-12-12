module

public import DiskCovering.N20.Lower.Classification.OrderedMatching
public import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage
public import DiskCovering.N20.Lower.Classification.SupportedCycle.ActualBoundary
public import DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState
public import DiskCovering.N20.Lower.Classification.TriangleRegion

@[expose] public section

/-!
Physical adaptation of the complete generated model to the literal row
format.  Every row face selects one actual COMMON witness; centers and
anchors are unchanged.  The independent irredundancy adapter derives the
Nat-labelled degree and three-clique tests from the original prepared
cover and a complete, explicitly identified face-set relabelling.
-/

namespace DiskCovering.N20.Lower.Classification.NormalForms
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Residual.Forest DiskCovering.N20.Lower.Classification.LiteralTransport DiskCovering.N20.Lower.Classification.CoreEnumeration DiskCovering.N20.Lower.Classification.SupportedCycle
open DiskCovering.N20.Lower.Classification.NormalForms.WindowGeometry
noncomputable section

def networkFace {B F : ℕ} (G : Network 20 B F) (f : Fin F) : Face :=
  Finset.univ.image (fun j : Fin 3 => (G.face f j).val)

theorem rowFace_eq {n : ℕ} (row : RawRecord) (h : row.ValidAt n) (f : Fin (37-n)) :
    networkFace (networkAt n row h) f=
      let t := row.faces.getD f.val (0,0,0)
      triangle t.1 t.2.1 t.2.2 := by
  let t := row.faces.getD f.val (0,0,0)
  change networkFace (networkAt n row h) f=triangle t.1 t.2.1 t.2.2
  ext v
  constructor
  · intro hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    fin_cases j <;> simp [networkAt,labelAt,triangle,t]
  · intro hv
    simp only [triangle,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,rfl⟩

theorem rowFace_mem {n : ℕ} (row : RawRecord) (h : row.ValidAt n) (f : Fin (37-n)) :
    networkFace (networkAt n row h) f ∈ rowsComplex row.faces := by
  have hf : f.val<row.faces.size := by rw [h.2.1]; exact f.isLt
  rw [rowFace_eq]
  refine Finset.mem_image.mpr ⟨⟨f.val,hf⟩, Finset.mem_univ _, ?_⟩
  simp [Array.getD, hf]

theorem row_face_source {n F : ℕ} (row : RawRecord) (h : row.ValidAt n)
    (G : Network 20 (n+1) F) (hrows : rowsComplex row.faces ⊆ networkFaces G)
    (f : Fin (37-n)) : ∃ g : Fin F,networkFace G g=networkFace (networkAt n row h) f := by
  obtain ⟨g,_,hg⟩ := Finset.mem_image.mp (hrows (rowFace_mem row h f))
  exact ⟨g,hg⟩

/-- The same source witness is used for all three row-face rods. -/
def realization_of_rows {n F : ℕ} (row : RawRecord) (h : row.ValidAt n)
    (G : Network 20 (n+1) F) {r : ℝ} (x : Realization G r)
    (howner : ∀ i,(G.owner i).val=i.val)
    (hrows : rowsComplex row.faces ⊆ networkFaces G) :
    Realization (networkAt n row h) r where
  center := x.center
  anchor := x.anchor
  witness := fun f => x.witness (Classical.choose (row_face_source row h G hrows f))
  unit_anchor := x.unit_anchor
  left_rod := by
    intro i
    have ho : (networkAt n row h).owner i=G.owner i := Fin.ext (howner i).symm
    rw [ho]
    exact x.left_rod i
  right_rod := by
    intro i
    have ho : (networkAt n row h).owner (finRotate (n+1) i)=G.owner (finRotate (n+1) i) :=
      Fin.ext (howner (finRotate (n+1) i)).symm
    rw [ho]
    exact x.right_rod i
  face_rod := by
    intro f j
    let g := Classical.choose (row_face_source row h G hrows f)
    have hg : networkFace G g=networkFace (networkAt n row h) f :=
      Classical.choose_spec (row_face_source row h G hrows f)
    have hm : ((networkAt n row h).face f j).val ∈ networkFace G g := by
      rw [hg]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hm
    have he : (networkAt n row h).face f j=G.face g k := Fin.ext hk.symm
    change sqDist (x.witness g) (x.center ((networkAt n row h).face f j)) ≤ r^2
    rw [he]
    exact x.face_rod g k

def orderedRealization_of_rows {n F : ℕ} (row : RawRecord) (h : row.ValidAt n)
    (G : Network 20 (n+1) F) {r : ℝ} (x : OrderedRealization G r)
    (howner : ∀ i,(G.owner i).val=i.val)
    (hrows : rowsComplex row.faces ⊆ networkFaces G) :
    OrderedRealization (networkAt n row h) r where
  realization := realization_of_rows row h G x.realization howner hrows
  angles := x.angles
  ordered := x.ordered
  anchors := x.anchors

def modelRow_orderedRealization {branch : Fin 5} {p : Parameter} {n F : ℕ}
    (hB : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary=n+1)
    (hrow : rowsComplex (modelRow branch p).faces=
      model (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p)
    (hs : (modelRow branch p).ValidAt n)
    (G : Network 20 (n+1) F) {r : ℝ} (x : OrderedRealization G r)
    (howner : ∀ i,(G.owner i).val=i.val)
    (hfaces : model (n+1) (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p ⊆ networkFaces G) :
    OrderedRealization (networkAt n (modelRow branch p) hs) r :=
  orderedRealization_of_rows (modelRow branch p) hs G x howner (by
    rw [hrow,hB]
    exact hfaces)

theorem mem_coreNeighbors {F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex} {v w : ℕ} :
    w ∈ coreNeighbors F v ↔ w≠v ∧ ∃ f ∈ F,v ∈ f ∧ w ∈ f := by
  simp only [coreNeighbors,Finset.mem_erase,Finset.mem_biUnion,Finset.mem_filter]
  constructor
  · rintro ⟨hne,f,⟨hf,hv⟩,hw⟩
    exact ⟨hne,f,hf,hv,hw⟩
  · rintro ⟨hne,f,hf,hv,hw⟩
    exact ⟨hne,f,⟨hf,hv⟩,hw⟩

namespace ActualModel
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {R : ℝ} (D : Data R) (labels : Fin D.prepared.m ≃ Fin 20)

def label (v : Fin D.prepared.m) : ℕ := (labels v).val

theorem label_injective : Function.Injective (label D labels) := by
  intro v w h
  exact labels.injective (Fin.ext h)

def faces : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex :=
  Finset.univ.image (fun f : ActualFace D.prepared.center => f.val.image (label D labels))

theorem faces_vertex_bound {f : Face} (hf : f ∈ faces D labels) {a : ℕ} (ha : a ∈ f) : a<20 := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
  exact (labels v).isLt

theorem neighbor_bound {a b : ℕ} (hb : b ∈ coreNeighbors (faces D labels) a) : b<20 := by
  obtain ⟨_,f,hf,_,hb⟩ := mem_coreNeighbors.mp hb
  exact faces_vertex_bound D labels hf hb

theorem neighbors_eq (hRU : R ≤ radiusUpper) (v : Fin D.prepared.m) :
    coreNeighbors (faces D labels) (label D labels v)=
      (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.prepared.center v).image (label D labels) := by
  classical
  have hl := label_injective D labels
  ext a
  constructor
  · intro ha
    obtain ⟨hne,f,hf,hv,ha⟩ := mem_coreNeighbors.mp ha
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨v',hv',hvv⟩ := Finset.mem_image.mp hv
    have he : v'=v := hl hvv
    subst v'
    obtain ⟨w,hw,hwa⟩ := Finset.mem_image.mp ha
    have hvw : v≠w := by
      intro heq
      exact hne (hwa.symm.trans (congrArg (label D labels) heq).symm)
    have hadj : VoronoiAdjacent D.prepared.center v w :=
      ⟨hvw,g.witness,g.witness_mem D.prepared.general_position.no_three v hv',
        g.witness_mem D.prepared.general_position.no_three w hw⟩
    refine Finset.mem_image.mpr ⟨w,?_,hwa⟩
    simpa [Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors] using hadj
  · intro ha
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ha
    have hadj : VoronoiAdjacent D.prepared.center v w := by
      simpa [Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors] using hw
    let M := D.boundaryModel hRU
    obtain ⟨f,hvf,hwf⟩ := M.actualLink_edge_has_face D.prepared.general_position.no_three
      D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three v w hadj
    rw [f.linkTriangle_vertices] at hvf hwf
    apply mem_coreNeighbors.mpr
    refine ⟨hl.ne hadj.1.symm,f.val.image (label D labels),
      Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩,?_,?_⟩
    · exact Finset.mem_image.mpr ⟨v,hvf,rfl⟩
    · exact Finset.mem_image.mpr ⟨w,hwf,rfl⟩

theorem adjacent_of_neighbors (hRU : R ≤ radiusUpper) (v w : Fin D.prepared.m)
    (h : label D labels w ∈ coreNeighbors (faces D labels) (label D labels v)) :
    VoronoiAdjacent D.prepared.center v w := by
  rw [neighbors_eq D labels hRU v] at h
  obtain ⟨w',hw',he⟩ := Finset.mem_image.mp h
  have hw : w'=w := label_injective D labels he
  subst w'
  simpa [Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors] using hw'

theorem irredundant (hRU : R ≤ radiusUpper) (B : ℕ)
    (hboundary : ∀ v,v ∈ unitBoundaryCells D.prepared.center ↔ label D labels v<B) :
    Irredundant B (faces D labels) := by
  classical
  constructor
  · intro a ha hBa
    let v := labels.symm ⟨a,ha⟩
    have hv : label D labels v=a := by simp [v,label]
    have hinner : v ∉ unitBoundaryCells D.prepared.center := by
      intro h
      have hlt := (hboundary v).1 h
      rw [hv] at hlt
      omega
    rw [← hv,neighbors_eq D labels hRU v,
      Finset.card_image_of_injective _ (label_injective D labels)]
    exact D.inner_degree hinner
  · intro a ha b hb hab c hc hbc
    have hb20 := neighbor_bound D labels hb
    have hc20 := neighbor_bound D labels (Finset.mem_inter.mp hc).1
    let x := labels.symm ⟨a,ha⟩
    let y := labels.symm ⟨b,hb20⟩
    let z := labels.symm ⟨c,hc20⟩
    have hx : label D labels x=a := by simp [x,label]
    have hy : label D labels y=b := by simp [y,label]
    have hz : label D labels z=c := by simp [z,label]
    have hxy : VoronoiAdjacent D.prepared.center x y := by
      apply adjacent_of_neighbors D labels hRU
      simpa only [hx,hy] using hb
    have hyz : VoronoiAdjacent D.prepared.center y z := by
      apply adjacent_of_neighbors D labels hRU
      simpa only [hy,hz] using (Finset.mem_inter.mp hc).2
    have hxz : VoronoiAdjacent D.prepared.center x z := by
      apply adjacent_of_neighbors D labels hRU
      simpa only [hx,hz] using (Finset.mem_inter.mp hc).1
    have hzx : VoronoiAdjacent D.prepared.center z x := by
      obtain ⟨hne,q,hqx,hqz⟩ := hxz
      exact ⟨hne.symm,q,hqz,hqx⟩
    obtain ⟨f,hf⟩ := DiskCovering.N20.Lower.Classification.IrredundantTriangles.actual_three_clique_face D hRU x y z hxy hyz hzx
    apply Finset.mem_image.mpr
    refine ⟨f,Finset.mem_univ _,?_⟩
    simp [hf,hx,hy,hz,triangle]

/-- Exact full-face equality, not a subset or canonical key, transfers the
two original irredundancy tests to the generated Nat model. -/
theorem irredundant_of_faces_eq (hRU : R ≤ radiusUpper) (B : ℕ) (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex)
    (hboundary : ∀ v,v ∈ unitBoundaryCells D.prepared.center ↔ label D labels v<B)
    (hF : F=faces D labels) : Irredundant B F := by
  rw [hF]
  exact irredundant D labels hRU B hboundary

theorem pair_count_relabel (v w : Fin D.prepared.m) :
    ((faces D labels).filter (fun f => label D labels v ∈ f ∧ label D labels w ∈ f)).card=
      (Finset.univ.filter (fun f : ActualFace D.prepared.center => v ∈ f.val ∧ w ∈ f.val)).card := by
  classical
  have hl := label_injective D labels
  have hmem (f : ActualFace D.prepared.center) (v : Fin D.prepared.m) :
      label D labels v ∈ f.val.image (label D labels) ↔ v ∈ f.val := by
    constructor
    · intro h
      obtain ⟨u,hu,huv⟩ := Finset.mem_image.mp h
      exact hl huv ▸ hu
    · intro h
      exact Finset.mem_image.mpr ⟨v,h,rfl⟩
  have he : (faces D labels).filter (fun f => label D labels v ∈ f ∧ label D labels w ∈ f)=
      (Finset.univ.filter (fun f : ActualFace D.prepared.center => v ∈ f.val ∧ w ∈ f.val)).image
        (fun f => f.val.image (label D labels)) := by
    ext t
    constructor
    · intro ht
      obtain ⟨ht,hv,hw⟩ := Finset.mem_filter.mp ht
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(hmem f v).1 hv,(hmem f w).1 hw⟩,rfl⟩
    · intro ht
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨_,hv,hw⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩,
        (hmem f v).2 hv,(hmem f w).2 hw⟩
  rw [he,Finset.card_image_of_injective _ (SupportedCycle.OrientedState.faceImage_injective (label D labels) hl)]

private theorem actual_pair_count_le_two (hRU : R ≤ radiusUpper)
    (v w : Fin D.prepared.m) (hvw : v≠w) :
    (Finset.univ.filter (fun f : ActualFace D.prepared.center => v ∈ f.val ∧ w ∈ f.val)).card ≤ 2 := by
  classical
  by_cases hex : ∃ f : ActualFace D.prepared.center,v ∈ f.val ∧ w ∈ f.val
  · obtain ⟨f,hvf,hwf⟩ := hex
    let M := D.boundaryModel hRU
    have hadj : (Geometry.UnitDiskVoronoi.actualLinkSkeleton D.prepared.center).Adj v w :=
      ⟨hvw,f.witness,f.witness_mem D.prepared.general_position.no_three v hvf,
        f.witness_mem D.prepared.general_position.no_three w hwf⟩
    have hc := M.actualLink_pair_incidence D.prepared.general_position.no_three
      D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three v w hadj
    have he : Finset.univ.filter (fun f : ActualFace D.prepared.center => v ∈ f.val ∧ w ∈ f.val)=
        Finset.univ.filter (fun f : ActualFace D.prepared.center => s(v,w) ∈ f.linkTriangle.edges) := by
      ext f
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h => (f.linkTriangle_edge v w).mpr ⟨hvw,h⟩,
        fun h => ((f.linkTriangle_edge v w).mp h).2⟩
    rw [he,hc]
    split_ifs <;> omega
  · have he : Finset.univ.filter (fun f : ActualFace D.prepared.center => v ∈ f.val ∧ w ∈ f.val)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      exact hex ⟨f,(Finset.mem_filter.mp hf).2⟩
    rw [he]
    exact Nat.zero_le 2

/-- Global Nat-label incidence, including labels outside the physical
range.  Outside labels occur in no actual face. -/
theorem pair_count_le_two (hRU : R ≤ radiusUpper) (a b : ℕ) (hab : a≠b) :
    ((faces D labels).filter (fun f => a ∈ f ∧ b ∈ f)).card ≤ 2 := by
  classical
  by_cases ha : a<20
  · by_cases hb : b<20
    · let v := labels.symm ⟨a,ha⟩
      let w := labels.symm ⟨b,hb⟩
      have hv : label D labels v=a := by simp [label,v]
      have hw : label D labels w=b := by simp [label,w]
      have hvw : v≠w := by
        intro he
        exact hab (hv.symm.trans ((congrArg (label D labels) he).trans hw))
      rw [← hv,← hw,pair_count_relabel]
      exact actual_pair_count_le_two D hRU v w hvw
    · have he : (faces D labels).filter (fun f => a ∈ f ∧ b ∈ f)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro f hf
        obtain ⟨hf,_,hb'⟩ := Finset.mem_filter.mp hf
        exact hb (faces_vertex_bound D labels hf hb')
      simp [he]
  · have he : (faces D labels).filter (fun f => a ∈ f ∧ b ∈ f)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨hf,ha',_⟩ := Finset.mem_filter.mp hf
      exact ha (faces_vertex_bound D labels hf ha')
    simp [he]

theorem boundary_pair_count_eq_one (hRU : R ≤ radiusUpper) (p : Fin D.cycle.count) :
    ((faces D labels).filter (fun f => label D labels (D.cycle.owner p) ∈ f ∧
      label D labels (D.cycle.owner (D.cycle.next p)) ∈ f)).card=1 := by
  classical
  rw [pair_count_relabel]
  let M := D.boundaryModel hRU
  let v := D.cycle.owner p
  let w := D.cycle.owner (D.cycle.next p)
  have hadj := M.boundary_step_edge p
  have hvw : v≠w := hadj.1
  have he : Finset.univ.filter (fun f : ActualFace D.prepared.center => v ∈ f.val ∧ w ∈ f.val)=
      Finset.univ.filter (fun f : ActualFace D.prepared.center => s(v,w) ∈ f.linkTriangle.edges) := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => (f.linkTriangle_edge v w).mpr ⟨hvw,h⟩,
      fun h => ((f.linkTriangle_edge v w).mp h).2⟩
  change (Finset.univ.filter (fun f : ActualFace D.prepared.center => v ∈ f.val ∧ w ∈ f.val)).card=1
  rw [he,M.actualLink_pair_incidence D.prepared.general_position.no_three
    D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three v w hadj]
  have hb : ({v,w} : Finset (Fin D.prepared.m)) ∈ M.boundaryEdges :=
    Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
  simp [hb]

end ActualModel
end
end DiskCovering.N20.Lower.Classification.NormalForms
