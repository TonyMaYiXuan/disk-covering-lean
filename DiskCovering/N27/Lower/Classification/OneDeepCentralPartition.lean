module

public import DiskCovering.N27.Lower.Classification.OneDeepArcPolygon

@[expose] public section

/-! Every original central face belongs either to the unique deep star
or to the actual filling of an interval between consecutive deep
neighbors.  Together with `empty_arc_triangulations`, this is the full
central grammar, including all shell-only faces and all closing arcs. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepCentralPartition
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.N27.Lower.Classification.OneDeepCentralData
open DiskCovering.N27.Lower.Classification.OneDeepCentralActual DiskCovering.N27.Lower.Classification.ShellArcData
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

abbrev Index := DiskCovering.N27.Lower.Classification.ShellChordFilling.Index C.actualBoundary

theorem deep_face_in_block (hdeep : C.blockDeep.card=1) (f : C.Face)
    (hX : C.originLabel∈f.val) : f∈C.blockFaces := by
  apply (C.mem_blockFaces f).mpr
  intro v hv
  by_cases he : v=C.originLabel
  · simpa only [he] using C.originLabel_mem_block
  · have hn : v∈C.deepNeighbors := (C.mem_deepNeighbors v).mpr
      (C.face_adjacency f hX hv (Ne.symm he))
    exact Finset.inter_subset_left (C.oneDeep_neighbor_mem_shell hdeep hn)

theorem block_face_without_deep_shell (hdeep : C.blockDeep.card=1)
    (f : C.Face) (hf : f∈C.blockFaces) (hX : C.originLabel∉f.val) :
    f.val⊆C.interfaceShell := by
  intro v hv
  rcases C.oneDeep_block_member hdeep ((C.mem_blockFaces f).mp hf hv) with hs | he
  · exact hs
  · exact False.elim (hX (he ▸ hv))

theorem shell_face_indices (f : C.Face) (hf : f.val⊆C.interfaceShell) :
    ∃ a b c : Index C,a≠b ∧ a≠c ∧ b≠c ∧
      f.val={vertex C a,vertex C b,vertex C c} := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<f.val.card by rw [f.card]; decide)
  obtain ⟨y,hy,hyx,_⟩ := face_exists_third_label f x x
  obtain ⟨z,hz,hzx,hzy⟩ := face_exists_third_label f x y
  have hxS := hf hx
  have hyS := hf hy
  have hzS := hf hz
  rw [← C.actualBoundary_vertex_image] at hxS hyS hzS
  obtain ⟨a,ha,hax⟩ := Finset.mem_image.mp hxS
  obtain ⟨b,hb,hby⟩ := Finset.mem_image.mp hyS
  obtain ⟨c,hc,hcz⟩ := Finset.mem_image.mp hzS
  have hab : a≠b := by intro he; apply hyx; rw [←hax,←hby,he]
  have hac : a≠c := by intro he; apply hzx; rw [←hax,←hcz,he]
  have hbc : b≠c := by intro he; apply hzy; rw [←hby,←hcz,he]
  refine ⟨a,b,c,hab,hac,hbc,?_⟩
  rw [show vertex C a=x from hax,show vertex C b=y from hby,show vertex C c=z from hcz]
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members f hyx.symm hzx.symm hzy.symm hx hy hz

theorem shell_face_in_gap (hdeep : C.blockDeep.card=1)
    (f : C.Face) (hf : f.val⊆C.interfaceShell) :
    ∃ ab∈gaps (neighborIndices C),
      f.val⊆(vertices ab.1 (position ab.1 ab.2)).image (vertex C) := by
  obtain ⟨a,b,c,hab,hac,hbc,hfval⟩ := shell_face_indices C f hf
  have ha : vertex C a∈f.val := by rw [hfval]; simp
  have hb : vertex C b∈f.val := by rw [hfval]; simp
  have hc : vertex C c∈f.val := by rw [hfval]; simp
  have habS := actual_shell_edge_no_split C
    (C.face_adjacency f ha hb (fun he => hab (C.actualBoundary.vertex.injective he)))
  have hbcS := actual_shell_edge_no_split C
    (C.face_adjacency f hb hc (fun he => hbc (C.actualBoundary.vertex.injective he)))
  have hcaS := actual_shell_edge_no_split C
    (C.face_adjacency f hc ha (fun he => hac (C.actualBoundary.vertex.injective he).symm))
  obtain ⟨ab,habGap,hsub⟩ := triangle_in_gap
    (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
    (neighborIndices C) (neighborIndices_ge_four C hdeep) a b c hab hac hbc habS hbcS hcaS
  refine ⟨ab,habGap,?_⟩
  rw [hfval]
  have himage : ({vertex C a,vertex C b,vertex C c} : Finset (Fin C.siteCount))=
      ({a,b,c} : Finset (Index C)).image (vertex C) := by simp
  rw [himage]
  exact Finset.image_subset_image hsub

theorem gapChord (hdeep : C.blockDeep.card=1)
    (ab : ↥(gaps (neighborIndices C))) :
    VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary ab.val.1 0)
      (DiskCovering.N27.Lower.Classification.ShellChordFilling.site C.actualBoundary ab.val.1 (position ab.val.1 ab.val.2)) := by
  have h := gap_induced ab.property
  obtain ⟨f,hf⟩ := induced_pair_actual_face C hdeep h
  have hadj : VoronoiAdjacent C.centers (vertex C ab.val.1) (vertex C ab.val.2) :=
    C.face_adjacency f (by rw [hf]; simp) (by rw [hf]; simp)
      (fun he => h.2.2.1 (C.actualBoundary.vertex.injective he))
  simpa only [DiskCovering.N27.Lower.Classification.ShellChordFilling.site,point_zero,
    point_position (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
      C.actualBoundary.size_ge_three] using hadj

def gapFilling (hdeep : C.blockDeep.card=1)
    (ab : ↥(gaps (neighborIndices C))) :
    DiskCovering.N27.Lower.Classification.ShellChordFilling.Filling C (DiskCovering.N27.Lower.Classification.ShellChordFilling.closedChain C C.actualBoundary ab.val.1
      (position ab.val.1 ab.val.2) (gapChord C hdeep ab)) :=
  DiskCovering.N27.Lower.Classification.ShellChordFilling.filling C C.actualBoundary C.all_deep_in_block ab.val.1
    (position ab.val.1 ab.val.2) (gapChord C hdeep ab)

theorem face_mem_gapFilling (hdeep : C.blockDeep.card=1)
    (ab : ↥(gaps (neighborIndices C))) (f : C.Face) (hf : f∈C.blockFaces)
    (hsub : f.val⊆(vertices ab.val.1 (position ab.val.1 ab.val.2)).image (vertex C)) :
    f∈fillingFaces C (gapFilling C hdeep ab) := by
  have hnot : ¬f.val⊆({vertex C ab.val.1,vertex C ab.val.2} : Finset (Fin C.siteCount)) := by
    intro hsmall
    have hcard := Finset.card_le_card hsmall
    have htwo : ({vertex C ab.val.1,vertex C ab.val.2} : Finset (Fin C.siteCount)).card ≤ 2 :=
      Finset.card_le_two
    rw [f.card] at hcard
    omega
  obtain ⟨v,hvf,hvend⟩ := Finset.not_subset.mp hnot
  have hvne : v≠vertex C ab.val.1 ∧ v≠vertex C ab.val.2 := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using hvend
  obtain ⟨j,hj,hjv⟩ := Finset.mem_image.mp (hsub hvf)
  have hj0 : j≠ab.val.1 := by intro he; exact hvne.1 (hjv.symm.trans (congrArg (vertex C) he))
  have hj1 : j≠ab.val.2 := by intro he; exact hvne.2 (hjv.symm.trans (congrArg (vertex C) he))
  let length := endpoint ab.val.1 ab.val.2
  have hend : point ab.val.1 length.val=ab.val.2 := endpoint_point
    (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary) C.actualBoundary.size_ge_three
    ab.val.1 ab.val.2
  have hjl : j≠point ab.val.1 length.val := by simpa only [hend] using hj1
  have hjbetween : between ab.val.1 length.val j := by
    have he := (mem_vertices_iff (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
      C.actualBoundary.size_ge_three ab.val.1 length j).mp hj
    exact (he.resolve_left hj0).resolve_left hjl
  have hcoeff := DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_face_coefficient C C.actualBoundary C.all_deep_in_block
    ab.val.1 length j (gapChord C hdeep ab) hj0 hjl f ((C.mem_blockFaces f).mp hf)
    (by simpa only [hjv] using hvf)
  rw [ite_eq_left hjbetween] at hcoeff
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcoeff⟩

def starFaces : Finset C.Face := Finset.univ.filter (fun f => C.originLabel∈f.val)

def patchFaces (hdeep : C.blockDeep.card=1) : Finset C.Face :=
  Finset.univ.biUnion (fun ab : ↥(gaps (neighborIndices C)) =>
    fillingFaces C (gapFilling C hdeep ab))

/-- Complete equality on the original physical face labels. -/
theorem blockFaces_partition (hdeep : C.blockDeep.card=1) :
    C.blockFaces=starFaces C∪patchFaces C hdeep := by
  ext f
  constructor
  · intro hf
    by_cases hX : C.originLabel∈f.val
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hX⟩))
    · obtain ⟨ab,hab,hsub⟩ := shell_face_in_gap C hdeep f
        (block_face_without_deep_shell C hdeep f hf hX)
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨⟨ab,hab⟩,Finset.mem_univ _,face_mem_gapFilling C hdeep ⟨ab,hab⟩ f hf hsub⟩))
  · intro hf
    rcases Finset.mem_union.mp hf with hstar | hpatch
    · exact deep_face_in_block C hdeep f (Finset.mem_filter.mp hstar).2
    · obtain ⟨ab,hab,hf⟩ := Finset.mem_biUnion.mp hpatch
      exact fillingFaces_mem_blockFaces C (gapFilling C hdeep ab) hf

theorem star_patch_disjoint (hdeep : C.blockDeep.card=1) :
    Disjoint (starFaces C) (patchFaces C hdeep) := by
  apply Finset.disjoint_left.mpr
  intro f hf hg
  obtain ⟨ab,hab,hfg⟩ := Finset.mem_biUnion.mp hg
  have hfB := fillingFaces_mem_blockFaces C (gapFilling C hdeep ab) hfg
  have hzero := empty_arc_deep_face_zero C hdeep ab.val.1 ab.val.2
    (gap_empty ab.property) (gapChord C hdeep ab) ⟨f,hfB⟩ (Finset.mem_filter.mp hf).2
  have hone := (Finset.mem_filter.mp hfg).2
  exact zero_ne_one (hzero.symm.trans hone)

theorem gap_triangulations (hdeep : C.blockDeep.card=1)
    (ab : ↥(gaps (neighborIndices C))) :
    DiskCovering.N27.Lower.Classification.OneDeepArcPolygon.faces C ab.val.1 (endpoint ab.val.1 ab.val.2) (gapChord C hdeep ab)∈
      DiskCovering.N27.Lower.Classification.OneDeepPolygon.triangulations 12 0
        (DiskCovering.N27.Lower.Classification.OneDeepArcPolygon.height C (endpoint ab.val.1 ab.val.2)) :=
  DiskCovering.N27.Lower.Classification.OneDeepArcPolygon.empty_arc_triangulations C hdeep ab.val.1 ab.val.2
    (gap_empty ab.property) (gapChord C hdeep ab)



end
end DiskCovering.N27.Lower.Classification.OneDeepCentralPartition
