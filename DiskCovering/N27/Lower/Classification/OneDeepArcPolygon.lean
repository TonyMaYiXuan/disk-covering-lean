module

public import DiskCovering.N27.Lower.Classification.OneDeepCentralActual
public import DiskCovering.N27.Lower.Classification.OneDeepArcCoordinates

@[expose] public section

/-! Transport an actual F₂ filling of an empty shell arc to the complete
finite Catalan generator.  Each polygon label is a position in the same
original shell cycle; its triangle set is the entire selected actual face
family, not a supplied triangulation. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepArcPolygon
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry
open DiskCovering.N27.Lower.Classification.OneDeepPolygon
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

abbrev Index := DiskCovering.N27.Lower.Classification.ShellChordFilling.Index C.actualBoundary

def height (length : Index C) : Vertex :=
  DiskCovering.N27.Lower.Classification.OneDeepArcCoordinates.height (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary) length

def positions (length : Index C) : Finset Vertex := interval 0 (height C length)

def label (start : Index C) (j : Vertex) : Fin C.siteCount :=
  DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start j.val

theorem mem_positions (length : Index C) (j : Vertex) :
    j∈positions C length ↔ j.val≤length.val := by
  simp only [positions, interval, Finset.mem_Icc, Fin.zero_le, true_and]
  rfl

theorem label_injective_on (start length : Index C) :
    Set.InjOn (label C start) (positions C length) := by
  intro i hi j hj hij
  have hi' := (mem_positions C length i).mp hi
  have hj' := (mem_positions C length j).mp hj
  let i' : Index C := ⟨i.val,by have := length.isLt; omega⟩
  let j' : Index C := ⟨j.val,by have := length.isLt; omega⟩
  have hpoint : DiskCovering.N27.Lower.Classification.ShellArcData.point start i'.val=DiskCovering.N27.Lower.Classification.ShellArcData.point start j'.val :=
    C.actualBoundary.vertex.injective hij
  have he := DiskCovering.N27.Lower.Classification.ShellArcData.point_injective
    (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary) start hpoint
  have hval : i'.val = j'.val := congrArg Fin.val he
  exact Fin.ext hval

theorem positions_image (start length : Index C) :
    (positions C length).image (label C start)=
      (DiskCovering.N27.Lower.Classification.ShellArcData.vertices start length.val).image C.actualBoundary.vertex := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨DiskCovering.N27.Lower.Classification.ShellArcData.point start i.val,
      Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr (by
        have := (mem_positions C length i).mp hi; omega),rfl⟩,rfl⟩
  · intro hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    have hj' : j≤length.val := by have := Finset.mem_range.mp hj; omega
    let i : Vertex := ⟨j,by
      have hlen := length.isLt
      have hn := DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary
      omega⟩
    exact Finset.mem_image.mpr ⟨i,(mem_positions C length i).mpr hj',rfl⟩

def normalizedFace (start length : Index C) (f : C.Face) : Triangle :=
  (positions C length).filter (fun i => label C start i∈f.val)

@[simp] theorem mem_normalizedFace (start length : Index C) (f : C.Face) (i : Vertex) :
    i∈normalizedFace C start length f ↔
      i∈positions C length ∧ label C start i∈f.val := by
  simp only [normalizedFace,Finset.mem_filter]

theorem normalizedFace_subset (start length : Index C) (f : C.Face) :
    normalizedFace C start length f⊆positions C length := Finset.filter_subset _ _

theorem normalizedFace_image (start length : Index C) (f : C.Face)
    (hf : f.val⊆(positions C length).image (label C start)) :
    (normalizedFace C start length f).image (label C start)=f.val := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact ((mem_normalizedFace C start length f i).mp hi).2
  · intro hv
    obtain ⟨i,hi,hiv⟩ := Finset.mem_image.mp (hf hv)
    exact Finset.mem_image.mpr ⟨i,
      (mem_normalizedFace C start length f i).mpr ⟨hi,by simpa only [hiv] using hv⟩,hiv⟩

theorem normalizedFace_card (start length : Index C) (f : C.Face)
    (hf : f.val⊆(positions C length).image (label C start)) :
    (normalizedFace C start length f).card=3 := by
  have hinj : Set.InjOn (label C start) (normalizedFace C start length f) := by
    intro i hi j hj he
    exact label_injective_on C start length
      (normalizedFace_subset C start length f hi)
      (normalizedFace_subset C start length f hj) he
  calc
    _ = ((normalizedFace C start length f).image (label C start)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ = f.val.card := congrArg Finset.card (normalizedFace_image C start length f hf)
    _ = 3 := f.card

theorem normalizedFace_injective_on (start length : Index C) (F : Finset C.Face)
    (hsupport : ∀ f∈F, f.val⊆(positions C length).image (label C start)) :
    Set.InjOn (normalizedFace C start length) F := by
  intro f hf g hg hfg
  apply Subtype.ext
  rw [← normalizedFace_image C start length f (hsupport f hf),
    ← normalizedFace_image C start length g (hsupport g hg),hfg]

def faces (start length : Index C)
    (chord : VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start 0)
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start length.val)) :
    Finset Triangle :=
  (DiskCovering.N27.Lower.Classification.OneDeepCentralActual.fillingFaces C
    (DiskCovering.N27.Lower.Classification.ShellChordFilling.filling C C.actualBoundary C.all_deep_in_block start length.val chord)).image
    (normalizedFace C start length)

theorem faces_metadata (start length : Index C)
    (chord : VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start 0)
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start length.val))
    (hsupport : ∀ f∈DiskCovering.N27.Lower.Classification.OneDeepCentralActual.fillingFaces C
        (DiskCovering.N27.Lower.Classification.ShellChordFilling.filling C C.actualBoundary C.all_deep_in_block start length.val chord),
      f.val⊆(positions C length).image (label C start)) :
    ∀ f∈faces C start length chord,
      f∈allTriangles ∧ f⊆interval 0 (height C length) := by
  intro f hf
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
  exact ⟨(mem_allTriangles _).mpr
    (normalizedFace_card C start length g (hsupport g hg)),
      normalizedFace_subset C start length g⟩

theorem actual_edge (start length : Index C) (f : C.Face) (e : Edge)
    (he : e∈edges (normalizedFace C start length f)) :
    VoronoiAdjacent C.centers (label C start e.1) (label C start e.2) := by
  have h := (Finset.mem_filter.mp he).2
  have hi := (mem_normalizedFace C start length f e.1).mp h.2.1
  have hj := (mem_normalizedFace C start length f e.2).mp h.2.2
  exact C.face_adjacency f hi.2 hj.2
    (fun hij => (ne_of_lt h.1) (label_injective_on C start length hi.1 hj.1 hij))

private theorem linear_crossing_false (start : Index C)
    (a v b w : Index C) (hav : a.val < v.val) (hvb : v.val < b.val) (hbw : b.val < w.val)
    (hab : VoronoiAdjacent C.centers (C.actualBoundary.vertex (DiskCovering.N27.Lower.Classification.ShellArcData.point start a.val))
      (C.actualBoundary.vertex (DiskCovering.N27.Lower.Classification.ShellArcData.point start b.val)))
    (hvw : VoronoiAdjacent C.centers (C.actualBoundary.vertex (DiskCovering.N27.Lower.Classification.ShellArcData.point start v.val))
      (C.actualBoundary.vertex (DiskCovering.N27.Lower.Classification.ShellArcData.point start w.val))) : False := by
  have hn := DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary
  have hn3 := C.actualBoundary.size_ge_three
  let pa := DiskCovering.N27.Lower.Classification.ShellArcData.point start a.val
  let pb := DiskCovering.N27.Lower.Classification.ShellArcData.point start b.val
  let pv := DiskCovering.N27.Lower.Classification.ShellArcData.point start v.val
  let pw := DiskCovering.N27.Lower.Classification.ShellArcData.point start w.val
  let len := DiskCovering.N27.Lower.Classification.ShellArcData.endpoint pa pb
  have hend : DiskCovering.N27.Lower.Classification.ShellArcData.point pa len.val = pb :=
    DiskCovering.N27.Lower.Classification.ShellArcData.endpoint_point hn hn3 pa pb
  have chord : VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary pa 0)
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary pa len.val) := by
    simpa only [DiskCovering.N27.Lower.Classification.ShellChordFilling.site, DiskCovering.N27.Lower.Classification.ShellArcData.point_zero, hend] using hab
  have hpv : DiskCovering.N27.Lower.Classification.ShellArcData.position pa pv = v.val - a.val :=
    DiskCovering.N27.Lower.Classification.ShellArcData.position_relative hn start a v (Nat.le_of_lt hav)
  have hpb : DiskCovering.N27.Lower.Classification.ShellArcData.position pa pb = b.val - a.val :=
    DiskCovering.N27.Lower.Classification.ShellArcData.position_relative hn start a b (Nat.le_of_lt (lt_trans hav hvb))
  have hpw : DiskCovering.N27.Lower.Classification.ShellArcData.position pa pw = w.val - a.val :=
    DiskCovering.N27.Lower.Classification.ShellArcData.position_relative hn start a w (Nat.le_of_lt (lt_trans (lt_trans hav hvb) hbw))
  have hvbetween : DiskCovering.N27.Lower.Classification.ShellArcData.between pa len.val pv := by
    have hlt1 : 0 < DiskCovering.N27.Lower.Classification.ShellArcData.position pa pv := by
      rw [hpv]
      omega
    have hlt2 : DiskCovering.N27.Lower.Classification.ShellArcData.position pa pv < len.val := by
      change DiskCovering.N27.Lower.Classification.ShellArcData.position pa pv < DiskCovering.N27.Lower.Classification.ShellArcData.position pa pb
      rw [hpv, hpb]
      omega
    exact ⟨hlt1, hlt2⟩
  have hwbetween : ¬DiskCovering.N27.Lower.Classification.ShellArcData.between pa len.val pw := by
    intro h
    have hlt : DiskCovering.N27.Lower.Classification.ShellArcData.position pa pw < len.val := h.2
    change DiskCovering.N27.Lower.Classification.ShellArcData.position pa pw < DiskCovering.N27.Lower.Classification.ShellArcData.position pa pb at hlt
    rw [hpw, hpb] at hlt
    omega
  have hw0 : pw ≠ pa := by
    intro he
    have he' : w.val = a.val := congrArg Fin.val (DiskCovering.N27.Lower.Classification.ShellArcData.point_injective hn start he)
    omega
  have hwl : pw ≠ DiskCovering.N27.Lower.Classification.ShellArcData.point pa len.val := by
    rw [hend]
    intro he
    have he' : w.val = b.val := congrArg Fin.val (DiskCovering.N27.Lower.Classification.ShellArcData.point_injective hn start he)
    omega
  exact DiskCovering.N27.Lower.Classification.ShellChordFilling.no_interleaving_chord C C.actualBoundary C.all_deep_in_block
    pa len pv pw chord hvbetween hwbetween hw0 hwl hvw

theorem noncrossing (start length : Index C) (F : Finset C.Face) :
    Noncrossing (F.image (normalizedFace C start length)) := by
  intro f hf g hg e he d hd hcross
  obtain ⟨f',hf',rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨g',hg',rfl⟩ := Finset.mem_image.mp hg
  have he' := (Finset.mem_filter.mp he).2
  have hd' := (Finset.mem_filter.mp hd).2
  have hei := (mem_positions C length e.1).mp
    ((mem_normalizedFace C start length f' e.1).mp he'.2.1).1
  have hej := (mem_positions C length e.2).mp
    ((mem_normalizedFace C start length f' e.2).mp he'.2.2).1
  have hdi := (mem_positions C length d.1).mp
    ((mem_normalizedFace C start length g' d.1).mp hd'.2.1).1
  have hdj := (mem_positions C length d.2).mp
    ((mem_normalizedFace C start length g' d.2).mp hd'.2.2).1
  let ei : Index C := ⟨e.1.val,by have := length.isLt; omega⟩
  let ej : Index C := ⟨e.2.val,by have := length.isLt; omega⟩
  let di : Index C := ⟨d.1.val,by have := length.isLt; omega⟩
  let dj : Index C := ⟨d.2.val,by have := length.isLt; omega⟩
  have heAdj := actual_edge C start length f' e he
  have hdAdj := actual_edge C start length g' d hd
  rcases hcross with hcross | hcross
  · exact linear_crossing_false C start ei di ej dj
      hcross.1 hcross.2.1 hcross.2.2 heAdj hdAdj
  · exact linear_crossing_false C start di ei dj ej
      hcross.1 hcross.2.1 hcross.2.2 hdAdj heAdj

theorem edge_membership (start length : Index C) (e : Edge)
    (he : InsideEdge 0 (height C length) e) (f : C.Face) :
    e∈edges (normalizedFace C start length f) ↔
      s(label C start e.1,label C start e.2)∈f.linkTriangle.edges := by
  have hne : label C start e.1≠label C start e.2 :=
    fun h => (ne_of_lt he.1) (label_injective_on C start length he.2.1 he.2.2 h)
  have hp1 : e.1 ∈ positions C length := he.2.1
  have hp2 : e.2 ∈ positions C length := he.2.2
  simp only [edges,Finset.mem_filter,Finset.mem_univ,true_and,
    mem_normalizedFace,ActualFaceGeometry.Face.linkTriangle_edge,he.1,hp1,hp2]
  exact ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩

theorem boundary_at_actual_edge (start length : Index C)
    (chord : VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start 0)
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start length.val))
    (hsupport : ∀ f∈DiskCovering.N27.Lower.Classification.OneDeepCentralActual.fillingFaces C
        (DiskCovering.N27.Lower.Classification.ShellChordFilling.filling C C.actualBoundary C.all_deep_in_block start length.val chord),
      f.val⊆(positions C length).image (label C start))
    (e : Edge) (he : InsideEdge 0 (height C length) e)
    (hadj : VoronoiAdjacent C.centers (label C start e.1) (label C start e.2)) :
    boundary (faces C start length chord) e=polygonBoundary 0 (height C length) e := by
  let F := DiskCovering.N27.Lower.Classification.ShellChordFilling.filling C C.actualBoundary C.all_deep_in_block start length.val chord
  let a : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge C.centers := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent hadj
  have hinj := normalizedFace_injective_on C start length
    (DiskCovering.N27.Lower.Classification.OneDeepCentralActual.fillingFaces C F) hsupport
  have htouch (f : C.Face) :
      s(label C start e.1,label C start e.2)∈f.linkTriangle.edges ↔
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch f a := by
    rw [f.linkTriangle_edge]
    simp [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch,a,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent,hadj.1,
      Finset.insert_subset_iff,Finset.singleton_subset_iff]
  have hcard :
      ((faces C start length chord).filter (fun f => e∈edges f)).card=
        ((DiskCovering.N27.Lower.Classification.OneDeepCentralActual.fillingFaces C F).filter
          (fun f => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch f a)).card := by
    change (((DiskCovering.N27.Lower.Classification.OneDeepCentralActual.fillingFaces C F).image (normalizedFace C start length)).filter
      (fun f => e∈edges f)).card=_
    rw [Finset.filter_image,Finset.card_image_of_injOn
      (fun f hf g hg hfg => hinj (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hg).1 hfg)]
    congr 1
    ext f
    simp only [Finset.mem_filter,edge_membership C start length e he,htouch]
  have hsum : boundary (faces C start length chord) e=
      (((faces C start length chord).filter (fun f => e∈edges f)).card : ZMod 2) := by
    simp only [boundary,triangleBoundary,← Finset.sum_filter,Finset.sum_const,
      nsmul_eq_mul,mul_one]
  rw [hsum,hcard,DiskCovering.N27.Lower.Classification.OneDeepCentralActual.fillingFaces_edge_parity C F a]
  change DiskCovering.N27.Lower.Classification.ShellChordFilling.closedChain C C.actualBoundary start length.val chord a=_
  rw [DiskCovering.N27.Lower.Classification.ShellChordFilling.closed_eval C C.actualBoundary start length.val chord
    (DiskCovering.N27.Lower.Classification.ShellArcData.point start e.1.val) (DiskCovering.N27.Lower.Classification.ShellArcData.point start e.2.val) a
    (by simp [a,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent,label,DiskCovering.N27.Lower.Classification.ShellChordFilling.site])]
  exact DiskCovering.N27.Lower.Classification.OneDeepArcCoordinates.coefficient_identity
    (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
    C.actualBoundary.size_ge_three start length e.1 e.2
    ((mem_positions C length e.1).mp he.2.1)
    ((mem_positions C length e.2).mp he.2.2) he.1

theorem boundary_without_actual_edge (start length : Index C)
    (chord : VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start 0)
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start length.val))
    (e : Edge)
    (hadj : ¬VoronoiAdjacent C.centers (label C start e.1) (label C start e.2)) :
    boundary (faces C start length chord) e=polygonBoundary 0 (height C length) e := by
  have hzero : boundary (faces C start length chord) e=0 := by
    apply Finset.sum_eq_zero
    intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    have hn : e∉edges (normalizedFace C start length g) :=
      fun he => hadj (actual_edge C start length g e he)
    simp only [triangleBoundary,hn,ite_false]
  rw [hzero]
  symm
  by_contra hn
  rcases DiskCovering.N27.Lower.Classification.OneDeepArcCoordinates.boundary_edge_cases (height C length) e hn with hstep | hend
  · apply hadj
    have ha := DiskCovering.N27.Lower.Classification.ShellChordFilling.step_adjacent C C.actualBoundary start e.1.val
    simpa only [label,hstep] using ha
  · apply hadj
    simpa only [label,hend.1,hend.2,height,DiskCovering.N27.Lower.Classification.OneDeepArcCoordinates.height,Fin.val_zero] using chord

/-- Exact finite semantics of the complete actual filling. -/
theorem valid (start length : Index C)
    (chord : VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start 0)
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start length.val))
    (hsupport : ∀ f∈DiskCovering.N27.Lower.Classification.OneDeepCentralActual.fillingFaces C
        (DiskCovering.N27.Lower.Classification.ShellChordFilling.filling C C.actualBoundary C.all_deep_in_block start length.val chord),
      f.val⊆(positions C length).image (label C start)) :
    Valid 0 (height C length) (faces C start length chord) := by
  refine ⟨faces_metadata C start length chord hsupport,
    noncrossing C start length (DiskCovering.N27.Lower.Classification.OneDeepCentralActual.fillingFaces C
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.filling C C.actualBoundary C.all_deep_in_block start length.val chord)),?_⟩
  intro e
  by_cases he : InsideEdge 0 (height C length) e
  · by_cases hadj : VoronoiAdjacent C.centers (label C start e.1) (label C start e.2)
    · exact boundary_at_actual_edge C start length chord hsupport e he hadj
    · exact boundary_without_actual_edge C start length chord e hadj
  · rw [boundary_zero_outside (fun f hf =>
      (faces_metadata C start length chord hsupport f hf).2) he,
      boundary_decided.1 0 (height C length) e he]

theorem triangulations_actual (start length : Index C)
    (chord : VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start 0)
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start length.val))
    (hsupport : ∀ f∈DiskCovering.N27.Lower.Classification.OneDeepCentralActual.fillingFaces C
        (DiskCovering.N27.Lower.Classification.ShellChordFilling.filling C C.actualBoundary C.all_deep_in_block start length.val chord),
      f.val⊆(positions C length).image (label C start)) :
    faces C start length chord∈triangulations 12 0 (height C length) := by
  apply triangulations_complete
  · have := (height C length).isLt
    omega
  · exact valid C start length chord hsupport

/-- The unique actual deep label discharges the whole polygon-support
premise.  The output retains every original face on an empty neighbor arc. -/
theorem empty_arc_triangulations (hdeep : C.blockDeep.card=1)
    (a b : Index C)
    (hempty : DiskCovering.N27.Lower.Classification.OneDeepCentralData.openArc (DiskCovering.N27.Lower.Classification.OneDeepCentralActual.neighborIndices C) a b=∅)
    (chord : VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary a 0)
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary a (DiskCovering.N27.Lower.Classification.ShellArcData.position a b))) :
    faces C a (DiskCovering.N27.Lower.Classification.ShellArcData.endpoint a b) chord∈
      triangulations 12 0 (height C (DiskCovering.N27.Lower.Classification.ShellArcData.endpoint a b)) := by
  apply triangulations_actual C a (DiskCovering.N27.Lower.Classification.ShellArcData.endpoint a b) chord
  intro f hf
  rw [positions_image C a (DiskCovering.N27.Lower.Classification.ShellArcData.endpoint a b)]
  exact DiskCovering.N27.Lower.Classification.OneDeepCentralActual.empty_arc_faces_supported C hdeep a b hempty chord f hf



end
end DiskCovering.N27.Lower.Classification.OneDeepArcPolygon
