module

public import DiskCovering.N27.Lower.Classification.Bundle04
public import DiskCovering.N27.Lower.Classification.ShellChordFilling
public import DiskCovering.N27.Lower.Classification.OneDeepCentralData
public import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.N27.Lower.Classification.Bundle06

@[expose] public section

/-! The unique deep site's complete actual star has the order induced
by the full autonomous shell.  The proof uses actual F₂ chord fillings:
the same deep face fan cannot simultaneously have coefficients zero and
one.  It applies with or without outside attachments. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepCentralActual
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.N27.Lower.Classification.ShellArcData DiskCovering.N27.Lower.Classification.OneDeepCentralData
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

abbrev Index := DiskCovering.N27.Lower.Classification.ShellChordFilling.Index C.actualBoundary
abbrev vertex : Index C → Fin C.siteCount := C.actualBoundary.vertex

theorem origin_ne_shell (a : Index C) : C.originLabel ≠ vertex C a := by
  intro h
  have hs := (Finset.mem_inter.mp (C.actualBoundary.vertex_mem a)).2
  exact (Finset.mem_sdiff.mp C.originLabel_deep).2 (by simpa only [vertex, h] using hs)

def fillingFaces {chain : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge C.centers → ZMod 2}
    (F : DiskCovering.N27.Lower.Classification.ShellChordFilling.Filling C chain) : Finset C.Face :=
  Finset.univ.filter (fun f => F.coeff f = 1)

theorem fillingFaces_subset_block {chain : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge C.centers → ZMod 2}
    (F : DiskCovering.N27.Lower.Classification.ShellChordFilling.Filling C chain) {f : C.Face}
    (hf : f ∈ fillingFaces C F) : f.val ⊆ C.block := by
  by_contra h
  exact one_ne_zero (((Finset.mem_filter.mp hf).2).symm.trans (F.outside_zero f h))

theorem fillingFaces_mem_blockFaces {chain : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge C.centers → ZMod 2}
    (F : DiskCovering.N27.Lower.Classification.ShellChordFilling.Filling C chain) {f : C.Face}
    (hf : f ∈ fillingFaces C F) : f ∈ C.blockFaces :=
  (C.mem_blockFaces f).mpr (fillingFaces_subset_block C F hf)

theorem fillingFaces_edge_parity {chain : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge C.centers → ZMod 2}
    (F : DiskCovering.N27.Lower.Classification.ShellChordFilling.Filling C chain) (e : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge C.centers) :
    (((fillingFaces C F).filter (fun f => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch f e)).card : ZMod 2) =
      chain e := by
  rw [← F.edge_equation (C := C) e, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.edgeCoefficient_eq_filter]
  have hcoeff (f : C.Face) : F.coeff f = 0 ∨ F.coeff f = 1 := by
    have hall : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact hall (F.coeff f)
  have hval (f : C.Face) : F.coeff f = if f ∈ fillingFaces C F then 1 else 0 := by
    rcases hcoeff f with hz | hone
    · simp [fillingFaces, hz]
    · simp [fillingFaces, hone]
  simp_rw [hval]
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hs : (fillingFaces C F).filter (fun f => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch f e) =
      (Finset.univ.filter (fun f : C.Face => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch f e)).filter
        (fun f => f ∈ fillingFaces C F) := by
    ext f
    simp [and_comm]
  exact congrArg (fun s : Finset C.Face => (s.card : ZMod 2)) hs

def neighborIndices : Finset (Index C) :=
  Finset.univ.filter (fun a => VoronoiAdjacent C.centers C.originLabel (vertex C a))

@[simp] theorem mem_neighborIndices (a : Index C) :
    a ∈ neighborIndices C ↔ VoronoiAdjacent C.centers C.originLabel (vertex C a) := by
  simp only [neighborIndices, Finset.mem_filter, Finset.mem_univ, true_and]

theorem neighborIndices_image (hdeep : C.blockDeep.card=1) :
    (neighborIndices C).image (vertex C)=C.deepNeighbors := by
  ext j
  constructor
  · rintro hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    exact (C.mem_deepNeighbors _).mpr ((mem_neighborIndices C a).mp ha)
  · intro hj
    have hs := C.oneDeep_neighbor_mem_shell hdeep hj
    rw [← C.actualBoundary_vertex_image] at hs
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hs
    refine Finset.mem_image.mpr ⟨a, ?_, ha⟩
    apply (mem_neighborIndices C a).mpr
    dsimp only [vertex]
    rw [ha]
    exact (C.mem_deepNeighbors j).mp hj

theorem neighborIndices_card (hdeep : C.blockDeep.card=1) :
    (neighborIndices C).card=C.deepNeighbors.card := by
  rw [← neighborIndices_image C hdeep,
    Finset.card_image_of_injective _ C.actualBoundary.vertex.injective]

theorem neighborIndices_ge_four (hdeep : C.blockDeep.card=1) :
    4 ≤ (neighborIndices C).card := by
  rw [neighborIndices_card C hdeep]
  exact C.deepNeighbors_card_ge_four

/-- This separation statement already holds for the original deep root
even if other deep sites are present. -/
theorem no_neighbors_both_sides (start length v w : Index C)
    (chord : VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start 0)
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary start length.val))
    (hv : between start length.val v) (hw : ¬between start length.val w)
    (hw0 : w≠start) (hwl : w≠point start length.val)
    (hvN : v∈neighborIndices C) (hwN : w∈neighborIndices C) : False :=
  DiskCovering.N27.Lower.Classification.ShellChordFilling.no_deep_neighbors_both_sides C C.actualBoundary C.all_deep_in_block
    start length v w chord C.originLabel_mem_blockDeep hv hw hw0 hwl
    ((mem_neighborIndices C v).mp hvN) ((mem_neighborIndices C w).mp hwN)

theorem actual_shell_edge_no_split {a b : Index C}
    (hab : VoronoiAdjacent C.centers (vertex C a) (vertex C b)) :
    NoSplit (neighborIndices C) a b := by
  let length := endpoint a b
  have hend : point a length.val=b := endpoint_point
    (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
    C.actualBoundary.size_ge_three a b
  have chord : VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary a 0)
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary a length.val) := by
    simpa only [DiskCovering.N27.Lower.Classification.ShellChordFilling.site, point_zero, hend] using hab
  by_cases hleft : openArc (neighborIndices C) a b=∅
  · exact Or.inl hleft
  right
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr hleft
  have hv' := Finset.mem_filter.mp hv
  have hw' := Finset.mem_filter.mp hw
  have hreverse := between_reverse (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
    C.actualBoundary.size_ge_three a b w hw'.2
  apply no_neighbors_both_sides C a length v w chord hv'.2 hreverse.2.2
    hreverse.1 ?_ hv'.1 hw'.1
  simpa only [hend] using hreverse.2.1

theorem actual_star_edge_induced {a b : Index C}
    (ha : a∈neighborIndices C) (hb : b∈neighborIndices C)
    (hab : VoronoiAdjacent C.centers (vertex C a) (vertex C b)) :
    InducedAdjacent (neighborIndices C) a b :=
  ⟨ha,hb,fun h => hab.1 (congrArg (vertex C) h),actual_shell_edge_no_split C hab⟩

def starNeighbors (a : Index C) : Finset (Index C) :=
  (neighborIndices C).filter (fun b => VoronoiAdjacent C.centers (vertex C a) (vertex C b))

def liftNeighbor (a : Index C) (ha : a∈neighborIndices C) : Neighbor C.centers C.originLabel :=
  ⟨vertex C a, (mem_neighborIndices C a).mp ha⟩

theorem starNeighbors_image (hdeep : C.blockDeep.card=1) (a : Index C)
    (ha : a∈neighborIndices C) :
    ((activeLink C.centers C.originLabel).neighborFinset (liftNeighbor C a ha)).image Subtype.val=
      (starNeighbors C a).image (vertex C) := by
  ext j
  constructor
  · intro hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    have hadj := ((activeLink C.centers C.originLabel).mem_neighborFinset _ _).mp hx
    obtain ⟨hne,f,hX,hA,hxF⟩ := (activeLink_adj_iff (liftNeighbor C a ha) x).mp hadj
    have hxN : x.val∈C.deepNeighbors := (C.mem_deepNeighbors x.val).mpr x.property
    rw [← neighborIndices_image C hdeep] at hxN
    obtain ⟨b,hb,hbx⟩ := Finset.mem_image.mp hxN
    refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩, hbx⟩
    rw [hbx]
    exact C.face_adjacency f hA hxF (fun h => hne (Subtype.ext h))
  · intro hj
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
    have hb' := Finset.mem_filter.mp hb
    let x := liftNeighbor C b hb'.1
    refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
    apply ((activeLink C.centers C.originLabel).mem_neighborFinset _ _).mpr
    apply (activeLink_adj_iff (liftNeighbor C a ha) x).mpr
    obtain ⟨f,hf⟩ := C.clique_has_actual_face ((mem_neighborIndices C a).mp ha)
      hb'.2 (voronoiDualGraph_symmetric C.centers ((mem_neighborIndices C b).mp hb'.1))
    refine ⟨?_,f,?_,?_,?_⟩
    · intro h
      exact hb'.2.1 (congrArg Subtype.val h)
    · rw [hf]; simp
    · rw [hf]; simp [liftNeighbor]
    · rw [hf]; simp [x,liftNeighbor]

theorem starNeighbors_card (hdeep : C.blockDeep.card=1) (a : Index C)
    (ha : a∈neighborIndices C) : (starNeighbors C a).card=2 := by
  calc
    _ = ((starNeighbors C a).image (vertex C)).card :=
      (Finset.card_image_of_injective _ C.actualBoundary.vertex.injective).symm
    _ = (((activeLink C.centers C.originLabel).neighborFinset (liftNeighbor C a ha)).image
        Subtype.val).card := congrArg Finset.card (starNeighbors_image C hdeep a ha).symm
    _ = (activeLink C.centers C.originLabel).degree (liftNeighbor C a ha) := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        SimpleGraph.card_neighborFinset_eq_degree]
    _ = 2 := activeLink_degree_two C.prepared.normalizedCover C.originLabel_nonowner _

theorem starNeighbors_eq_induced (hdeep : C.blockDeep.card=1) (a : Index C)
    (ha : a∈neighborIndices C) :
    starNeighbors C a=inducedNeighbors (neighborIndices C) a := by
  have hsub : starNeighbors C a⊆inducedNeighbors (neighborIndices C) a := by
    intro b hb
    have hb' := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hb'.1, actual_star_edge_induced C ha hb'.1 hb'.2⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [starNeighbors_card C hdeep a ha,
    induced_degree_two (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
      (neighborIndices C) (by have h := neighborIndices_ge_four C hdeep; omega) a ha]

/-- All consecutive pairs in the shell-induced neighbor circle are
actual star faces, and all actual star faces arise in this way. -/
theorem induced_pair_actual_face (hdeep : C.blockDeep.card=1) {a b : Index C}
    (hab : InducedAdjacent (neighborIndices C) a b) :
    ∃ f : C.Face, f.val={C.originLabel,vertex C a,vertex C b} := by
  have hb : b∈inducedNeighbors (neighborIndices C) a := Finset.mem_filter.mpr ⟨hab.2.1,hab⟩
  rw [← starNeighbors_eq_induced C hdeep a hab.1] at hb
  have hedge := (Finset.mem_filter.mp hb).2
  exact C.clique_has_actual_face ((mem_neighborIndices C a).mp hab.1) hedge
    (voronoiDualGraph_symmetric C.centers ((mem_neighborIndices C b).mp hab.2.1))

theorem star_faces_exact (hdeep : C.blockDeep.card=1) :
    (Finset.univ.filter (fun f : C.Face => C.originLabel∈f.val)).image Subtype.val=
      (Finset.univ.filter (fun ab : Index C × Index C =>
        InducedAdjacent (neighborIndices C) ab.1 ab.2)).image
          (fun ab => ({C.originLabel,vertex C ab.1,vertex C ab.2} : Finset (Fin C.siteCount))) := by
  ext A
  constructor
  · intro hA
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hA
    have hX := (Finset.mem_filter.mp hf).2
    obtain ⟨v,hvf,hvX,_⟩ := face_exists_third_label f C.originLabel C.originLabel
    obtain ⟨w,hwf,hwX,hwv⟩ := face_exists_third_label f C.originLabel v
    have hvN : v∈C.deepNeighbors := (C.mem_deepNeighbors v).mpr
      (C.face_adjacency f hX hvf hvX.symm)
    have hwN : w∈C.deepNeighbors := (C.mem_deepNeighbors w).mpr
      (C.face_adjacency f hX hwf hwX.symm)
    rw [← neighborIndices_image C hdeep] at hvN hwN
    obtain ⟨a,ha,hav⟩ := Finset.mem_image.mp hvN
    obtain ⟨b,hb,hbw⟩ := Finset.mem_image.mp hwN
    have hab : VoronoiAdjacent C.centers (vertex C a) (vertex C b) := by
      rw [hav,hbw]
      exact C.face_adjacency f hvf hwf hwv.symm
    refine Finset.mem_image.mpr ⟨(a,b),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,actual_star_edge_induced C ha hb hab⟩,?_⟩
    rw [hav,hbw]
    exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members f hvX.symm hwX.symm hwv.symm hX hvf hwf).symm
  · intro hA
    obtain ⟨ab,hab,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨f,hf⟩ := induced_pair_actual_face C hdeep (Finset.mem_filter.mp hab).2
    refine Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hf⟩
    rw [hf]
    simp

theorem neighbor_outside_empty_arc (hdeep : C.blockDeep.card=1)
    (a b : Index C) (hempty : openArc (neighborIndices C) a b=∅) :
    ∃ w∈neighborIndices C, w≠a ∧ w≠b ∧ ¬between a (position a b) w := by
  have hnsub : ¬neighborIndices C⊆({a,b} : Finset (Index C)) := by
    intro hs
    have hc := Finset.card_le_card hs
    have hp : ({a,b} : Finset (Index C)).card≤2 := Finset.card_le_two
    have hfour := neighborIndices_ge_four C hdeep
    omega
  obtain ⟨w,hw,hwout⟩ := Finset.not_subset.mp hnsub
  have hne : w≠a ∧ w≠b := by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using hwout
  refine ⟨w,hw,hne.1,hne.2,?_⟩
  intro hbetween
  have hm : w∈openArc (neighborIndices C) a b := Finset.mem_filter.mpr ⟨hw,hbetween⟩
  rw [hempty] at hm
  exact Finset.notMem_empty w hm

theorem empty_arc_deep_face_zero (_hdeep : C.blockDeep.card=1)
    (a b : Index C) (hempty : openArc (neighborIndices C) a b=∅)
    (chord : VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary a 0)
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary a (position a b)))
    (f : ↥C.blockFaces) (hXf : C.originLabel∈f.val.val) :
    (DiskCovering.N27.Lower.Classification.ShellChordFilling.filling C C.actualBoundary C.all_deep_in_block a
      (position a b) chord).coeff f.val=0 := by
  let F := DiskCovering.N27.Lower.Classification.ShellChordFilling.filling C C.actualBoundary C.all_deep_in_block a
    (position a b) chord
  obtain ⟨w,hw,hw0,hwb,hwbetween⟩ := neighbor_outside_empty_arc C _hdeep a b hempty
  obtain ⟨g,hXg,hwg,hgB⟩ := DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_edge_has_face C.prepared.normalizedCover
    C.root (Finset.mem_sdiff.mp C.originLabel_deep).2 C.all_deep_in_block C.block_card_ge_three
    C.originLabel_mem_block (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_mem_block C C.actualBoundary w)
    ((mem_neighborIndices C w).mp hw)
  have hconst := F.coeff_constant_block_vertex (C := C) C.all_deep_in_block
    C.originLabel C.originLabel_mem_block
    (by
      intro x hadj hn
      apply DiskCovering.N27.Lower.Classification.ShellChordFilling.closedChain_zero_of_avoids C C.actualBoundary a (position a b) chord
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent hadj) C.originLabel
      · intro j _
        exact origin_ne_shell C (point a j)
      · simp [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent])
    f.val g ((C.mem_blockFaces f.val).mp f.property) hgB hXf hXg
  have hend : point a (endpoint a b).val = b := endpoint_point
    (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
    C.actualBoundary.size_ge_three a b
  have hzero := DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_face_coefficient C C.actualBoundary C.all_deep_in_block
    a (endpoint a b) w chord hw0 (by simpa only [hend] using hwb) g hgB hwg
  have hwb' : ¬between a (endpoint a b).val w := by simpa only [endpoint] using hwbetween
  rw [ite_eq_right hwb'] at hzero
  simpa only [endpoint] using hconst.trans hzero

/-- Between consecutive true deep neighbors, the exact chord filling
contains only the shell vertices on that empty-neighbor arc.  In
particular it contains no deep label and no outside attachment. -/
theorem empty_arc_faces_supported (hdeep : C.blockDeep.card=1)
    (a b : Index C) (hempty : openArc (neighborIndices C) a b=∅)
    (chord : VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary a 0)
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary a (position a b))) :
    ∀ f∈fillingFaces C (DiskCovering.N27.Lower.Classification.ShellChordFilling.filling C C.actualBoundary C.all_deep_in_block
        a (position a b) chord),
      f.val⊆(vertices a (position a b)).image (vertex C) := by
  intro f hf v hv
  let F := DiskCovering.N27.Lower.Classification.ShellChordFilling.filling C C.actualBoundary C.all_deep_in_block a
    (position a b) chord
  have hfB := fillingFaces_subset_block C F hf
  have hfBlock := fillingFaces_mem_blockFaces C F hf
  have hone : F.coeff f=1 := (Finset.mem_filter.mp hf).2
  rcases C.oneDeep_block_member hdeep (hfB hv) with hs | hX
  · rw [← C.actualBoundary_vertex_image] at hs
    obtain ⟨j,hj,hjv⟩ := Finset.mem_image.mp hs
    refine Finset.mem_image.mpr ⟨j,?_,hjv⟩
    by_contra hjout
    have hn : ¬(j=a ∨ j=point a (endpoint a b).val ∨
        between a (endpoint a b).val j) := by
      intro h
      exact hjout ((mem_vertices_iff (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
        C.actualBoundary.size_ge_three a (endpoint a b) j).mpr h)
    have hj0 : j≠a := fun h => hn (Or.inl h)
    have hjl : j≠point a (endpoint a b).val := fun h => hn (Or.inr (Or.inl h))
    have hjbetween : ¬between a (endpoint a b).val j := fun h => hn (Or.inr (Or.inr h))
    have hzero := DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_face_coefficient C C.actualBoundary C.all_deep_in_block
      a (endpoint a b) j chord hj0 hjl f hfB (by simpa only [hjv] using hv)
    rw [ite_eq_right hjbetween] at hzero
    exact one_ne_zero (hone.symm.trans hzero)
  · have hzero := empty_arc_deep_face_zero C hdeep a b hempty chord ⟨f,hfBlock⟩ (hX ▸ hv)
    exact False.elim (one_ne_zero (hone.symm.trans hzero))




end
end DiskCovering.N27.Lower.Classification.OneDeepCentralActual
