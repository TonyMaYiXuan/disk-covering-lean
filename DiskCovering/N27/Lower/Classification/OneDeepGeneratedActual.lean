module

public import DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator
public import DiskCovering.N27.Lower.Classification.OneDeepCentralPartition

@[expose] public section

/-! Actual membership in the complete one-deep central generator.  One
injective center map is used for the star, every polygon and every actual
face.  The finite member is constructed from the actual filling choices,
then its membership and its complete face image are proved. -/
namespace DiskCovering.N27.Classification.OneDeepGeneratedActual
open UnitDiskVoronoi OneDeepCentralActual OneDeepCentralData
open OneDeepCentralGenerator OneDeepCentralPartition ShellArcData
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

abbrev size := C.actualBoundary.size

def center : Label (size C) → Fin C.siteCount :=
  Fin.addCases (vertex C) (fun _ : Fin 1 => C.originLabel)

@[simp] theorem center_shell (j : Fin (size C)) : center C (shellLabel j)=vertex C j := by
  simp only [center,shellLabel,Fin.addCases_left]

@[simp] theorem center_deep : center C (deepLabel (size C))=C.originLabel := by
  simp only [center,deepLabel,Fin.addCases_right]

theorem center_injective : Function.Injective (center C) := by
  intro a
  refine Fin.addCases ?_ ?_ a
  · intro i b
    refine Fin.addCases ?_ ?_ b
    · intro j hij
      have h : vertex C i=vertex C j := by simpa only [center,Fin.addCases_left] using hij
      exact congrArg (Fin.castAdd 1) (C.actualBoundary.vertex.injective h)
    · intro j hij
      exact False.elim (origin_ne_shell C i (by
        simpa only [center,Fin.addCases_left,Fin.addCases_right] using hij.symm))
  · intro i b
    refine Fin.addCases ?_ ?_ b
    · intro j hij
      exact False.elim (origin_ne_shell C j (by
        simpa only [center,Fin.addCases_left,Fin.addCases_right] using hij))
    · intro j hij
      exact congrArg (Fin.natAdd (size C)) (Subsingleton.elim i j)

theorem center_image (hdeep : C.blockDeep.card=1) :
    Finset.univ.image (center C)=C.block := by
  ext v
  constructor
  · intro hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    refine Fin.addCases ?_ ?_ a
    · intro j
      simpa only [center,Fin.addCases_left] using
        ShellChordFilling.shell_mem_block C C.actualBoundary j
    · intro j
      simpa only [center,Fin.addCases_right] using C.originLabel_mem_block
  · intro hv
    rcases C.oneDeep_block_member hdeep hv with hs | he
    · rw [← C.actualBoundary_vertex_image] at hs
      obtain ⟨j,hj,hjv⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image.mpr ⟨shellLabel j,Finset.mem_univ _,by rw [center_shell]; exact hjv⟩
    · exact Finset.mem_image.mpr ⟨deepLabel (size C),Finset.mem_univ _,by rw [center_deep]; exact he.symm⟩

def patch (hdeep : C.blockDeep.card=1) (ab : Fin (size C)×Fin (size C)) : Complex (size C) :=
  if hab : ab∈gaps (neighborIndices C) then
    polygonImage ab.1
      (OneDeepArcPolygon.faces C ab.1 (endpoint ab.1 ab.2) (gapChord C hdeep ⟨ab,hab⟩))
  else ∅

def generated (hdeep : C.blockDeep.card=1) : Complex (size C) :=
  star (neighborIndices C)∪(gaps (neighborIndices C)).biUnion (patch C hdeep)

theorem patch_mem (hdeep : C.blockDeep.card=1) (ab : Fin (size C)×Fin (size C))
    (hab : ab∈gaps (neighborIndices C)) :
    patch C hdeep ab∈
      polygonChoices (ShellChordFilling.shell_size_le_twelve C C.actualBoundary) ab.1 ab.2 := by
  rw [patch,dite_eq_left hab]
  exact Finset.mem_image.mpr ⟨_,gap_triangulations C hdeep ⟨ab,hab⟩,rfl⟩

theorem generated_mem (hdeep : C.blockDeep.card=1) (degree : ℕ)
    (hdegree : degree≤C.deepNeighbors.card) :
    generated C hdeep∈
      OneDeepCentralGenerator.all (ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
        degree := by
  apply all_complete
  · rw [neighborIndices_card C hdeep]
    exact hdegree
  · exact patch_mem C hdeep

theorem generated_mem_four (hdeep : C.blockDeep.card=1) :
    generated C hdeep∈
      OneDeepCentralGenerator.all (ShellChordFilling.shell_size_le_twelve C C.actualBoundary) 4 :=
  generated_mem C hdeep 4 C.deepNeighbors_card_ge_four

theorem center_polygonMap (a : Fin (size C)) (i : OneDeepPolygon.Vertex) :
    center C (polygonMap a i)=OneDeepArcPolygon.label C a i := by
  rw [polygonMap,center_shell]
  rfl

theorem patch_image (hdeep : C.blockDeep.card=1)
    (ab : ↥(gaps (neighborIndices C))) :
    (patch C hdeep ab.val).image (fun f => f.image (center C))=
      (fillingFaces C (gapFilling C hdeep ab)).image Subtype.val := by
  rw [patch,dite_eq_left ab.property]
  change ((OneDeepArcPolygon.faces C ab.val.1 (endpoint ab.val.1 ab.val.2)
    (gapChord C hdeep ab)).image (fun f => f.image (polygonMap ab.val.1))).image
      (fun f => f.image (center C))=_
  unfold OneDeepArcPolygon.faces
  simp only [Finset.image_image]
  have hlocal (f : C.Face) (hf : f∈fillingFaces C (gapFilling C hdeep ab)) :
      ((OneDeepArcPolygon.normalizedFace C ab.val.1 (endpoint ab.val.1 ab.val.2) f).image
        (polygonMap ab.val.1)).image (center C)=f.val := by
    rw [Finset.image_image]
    refine Eq.trans (Finset.image_congr (fun i _ => center_polygonMap C ab.val.1 i)) ?_
    apply OneDeepArcPolygon.normalizedFace_image
    rw [OneDeepArcPolygon.positions_image]
    exact empty_arc_faces_supported C hdeep ab.val.1 ab.val.2
      (gap_empty ab.property) (gapChord C hdeep ab) f hf
  ext T
  constructor
  · intro hT
    obtain ⟨f,hf,hfT⟩ := Finset.mem_image.mp hT
    exact Finset.mem_image.mpr ⟨f,hf,(hlocal f hf).symm.trans hfT⟩
  · intro hT
    obtain ⟨f,hf,hfT⟩ := Finset.mem_image.mp hT
    exact Finset.mem_image.mpr ⟨f,hf,(hlocal f hf).trans hfT⟩

theorem star_image (hdeep : C.blockDeep.card=1) :
    (star (neighborIndices C)).image (fun f => f.image (center C))=
      (starFaces C).image Subtype.val := by
  rw [star_induced,Finset.image_image]
  refine Eq.trans ?_ (star_faces_exact C hdeep).symm
  apply Finset.image_congr
  intro ab _
  simp only [Function.comp_apply,Finset.image_insert,Finset.image_singleton,center_deep,center_shell]

/-- All and only the complete original central faces, under the same
injective center map used for every selected finite triangle. -/
theorem generated_image (hdeep : C.blockDeep.card=1) :
    (generated C hdeep).image (fun f => f.image (center C))=
      C.blockFaces.image Subtype.val := by
  rw [blockFaces_partition C hdeep,Finset.image_union,generated,Finset.image_union,star_image C hdeep]
  congr 1
  ext T
  constructor
  · intro hT
    obtain ⟨F,hF,hFT⟩ := Finset.mem_image.mp hT
    obtain ⟨ab,hab,hFab⟩ := Finset.mem_biUnion.mp hF
    have hp : T∈(patch C hdeep ab).image (fun f => f.image (center C)) :=
      Finset.mem_image.mpr ⟨F,hFab,hFT⟩
    rw [patch_image C hdeep ⟨ab,hab⟩] at hp
    obtain ⟨f,hf,hfT⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨f,Finset.mem_biUnion.mpr ⟨⟨ab,hab⟩,Finset.mem_univ _,hf⟩,hfT⟩
  · intro hT
    obtain ⟨f,hf,hfT⟩ := Finset.mem_image.mp hT
    obtain ⟨ab,hab,hfab⟩ := Finset.mem_biUnion.mp hf
    have hp : T∈(fillingFaces C (gapFilling C hdeep ab)).image Subtype.val :=
      Finset.mem_image.mpr ⟨f,hfab,hfT⟩
    rw [←patch_image C hdeep ab] at hp
    obtain ⟨F,hF,hFT⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨F,Finset.mem_biUnion.mpr ⟨ab.val,ab.property,hF⟩,hFT⟩

theorem generated_actual_face (hdeep : C.blockDeep.card=1)
    {f : Face (size C)} (hf : f∈generated C hdeep) :
    ∃ g : C.Face,g∈C.blockFaces ∧ g.val=f.image (center C) := by
  have hi : f.image (center C)∈C.blockFaces.image Subtype.val := by
    rw [← generated_image C hdeep]
    exact Finset.mem_image.mpr ⟨f,hf,rfl⟩
  obtain ⟨g,hg,hgf⟩ := Finset.mem_image.mp hi
  exact ⟨g,hg,hgf⟩

theorem all_actual_faces_generated (hdeep : C.blockDeep.card=1)
    (g : C.Face) (hg : g∈C.blockFaces) :
    ∃ f∈generated C hdeep,g.val=f.image (center C) := by
  have hi : g.val∈(generated C hdeep).image (fun f => f.image (center C)) := by
    rw [generated_image C hdeep]
    exact Finset.mem_image.mpr ⟨g,hg,rfl⟩
  obtain ⟨f,hf,hfg⟩ := Finset.mem_image.mp hi
  exact ⟨f,hf,hfg.symm⟩


end
end DiskCovering.N27.Classification.OneDeepGeneratedActual
