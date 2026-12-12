module

public import DiskCovering.N27.Lower.Classification.Bundle07
public import DiskCovering.N27.Lower.Classification.OneDeepCentralReindex

@[expose] public section

/-! The complete actual one-deep complex in an already selected boundary
diagram's physical coordinates.  Its shell map is the diagram's one map,
the deep label is the original originLabel, and every actual block face
is retained.  All finite central edges are equivalent to actual adjacency. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepDiagram
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator DiskCovering.N27.Lower.Classification.OneDeepCentralReindex

def adjacent {n : ℕ} (T : Complex n) (a c : Label n) : Bool :=
  decide (a≠c) && T.checkAny (fun f => decide (a∈f ∧ c∈f))

def neighbors {n : ℕ} (T : Complex n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => adjacent T (deepLabel n) (shellLabel j)=true)

def incidentOwners {b k : ℕ} (u : Fin k → Fin b) (a : Fin k) : Finset (Fin b) :=
  {u a,u ((finRotate k).symm a)}

open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} {b k : ℕ} {C : ActualCompetitor R} {u : Fin k → Fin b}
variable (D : ActualBoundaryDiagram C u)

def center : Label k → Fin C.siteCount :=
  Fin.addCases D.shell (fun _ : Fin 1 => C.originLabel)

@[simp] theorem center_shell (j : Fin k) : center D (shellLabel j)=D.shell j := by
  simp only [center,shellLabel,Fin.addCases_left]
@[simp] theorem center_deep : center D (deepLabel k)=C.originLabel := by
  simp only [center,deepLabel,Fin.addCases_right]

def shellEquiv : Fin k ≃ Fin C.actualBoundary.size :=
  D.relabel.shell.trans (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C D.shell_count)

private theorem shellEquiv_binding (j : Fin k) :
    C.actualBoundary.vertex (shellEquiv D j)=D.shell j := by
  rw [DiskCovering.N27.Lower.Classification.ActualBoundaryDiagram.shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell]
  rfl

private theorem shellEquiv_steps (j : Fin k) :
    shellEquiv D (finRotate k j)=finRotate C.actualBoundary.size (shellEquiv D j) ∨
      shellEquiv D j=finRotate C.actualBoundary.size (shellEquiv D (finRotate k j)) := by
  rcases D.relabel.shell_edge j with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · left
    simp only [shellEquiv,Equiv.trans_apply,hb,DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv_rotate,← ha]
  · right
    simp only [shellEquiv,Equiv.trans_apply,ha,DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv_rotate,← hb]

private theorem shellEquiv_length (D : ActualBoundaryDiagram C u) : k=C.actualBoundary.size := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (shellEquiv D)

theorem center_transport (i : Label (DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual.size C)) :
    center D (extend (shellEquiv D).symm i)=DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual.center C i := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    change center D (extend (shellEquiv D).symm (shellLabel j)) =
      DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual.center C (shellLabel j)
    rw [extend_shell,center_shell,DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual.center_shell]
    have h := shellEquiv_binding D ((shellEquiv D).symm j)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  · intro j
    have hj : j=(0 : Fin 1) := Subsingleton.elim _ _
    subst j
    change center D (extend (shellEquiv D).symm (deepLabel (DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual.size C))) =
      DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual.center C (deepLabel (DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual.size C))
    rw [extend_deep,center_deep,DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual.center_deep]

theorem center_injective : Function.Injective (center D) := by
  intro a c hac
  obtain ⟨a,rfl⟩ := (extend (shellEquiv D).symm).surjective a
  obtain ⟨c,rfl⟩ := (extend (shellEquiv D).symm).surjective c
  rw [center_transport,center_transport] at hac
  exact congrArg (extend (shellEquiv D).symm) (DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual.center_injective C hac)

theorem center_mem_block (a : Label k) : center D a∈C.block := by
  refine Fin.addCases ?_ ?_ a
  · intro j
    change center D (shellLabel j) ∈ C.block
    rw [center_shell]
    exact (Finset.mem_inter.mp (D.shell_mem j)).1
  · intro j
    simpa only [center,Fin.addCases_right] using C.originLabel_mem_block

def complex (hdeep : C.blockDeep.card=1) : Complex k :=
  transport (shellEquiv D).symm (DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual.generated C hdeep)

theorem complex_mem (hdeep : C.blockDeep.card=1) (hk12 : k≤12)
    (hcheck : DiskCovering.N27.Lower.Classification.OneDeepCentralReindex.check k hk12=true) :
    complex D hdeep∈DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.all hk12 4 :=
  ring_mem_equiv hk12 (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C C.actualBoundary)
    C.actualBoundary.size_ge_three (shellEquiv_length D) hcheck
    (shellEquiv D) (shellEquiv_steps D) (DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual.generated_mem_four C hdeep)

theorem complex_image (hdeep : C.blockDeep.card=1) :
    (complex D hdeep).image (fun f => f.image (center D))=
      C.blockFaces.image Subtype.val := by
  rw [complex,transport,Finset.image_image]
  have h : Finset.image ((fun f => f.image (center D)) ∘
      (fun f : Face (DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual.size C) =>
        f.image (extend (shellEquiv D).symm))) (DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual.generated C hdeep) =
      (DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual.generated C hdeep).image
        (fun f => f.image (DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual.center C)) := by
    apply Finset.image_congr
    intro f _
    simp only [Function.comp_apply,Finset.image_image]
    apply Finset.image_congr
    intro a _
    exact center_transport D a
  rw [h,DiskCovering.N27.Lower.Classification.OneDeepGeneratedActual.generated_image C hdeep]

theorem face_actual (hdeep : C.blockDeep.card=1) {f : Face k} (hf : f∈complex D hdeep) :
    ∃ g : C.Face,g∈C.blockFaces ∧ g.val=f.image (center D) := by
  have hi : f.image (center D)∈C.blockFaces.image Subtype.val := by
    rw [←complex_image D hdeep]
    exact Finset.mem_image.mpr ⟨f,hf,rfl⟩
  obtain ⟨g,hg,hgf⟩ := Finset.mem_image.mp hi
  exact ⟨g,hg,hgf⟩

theorem actual_face (hdeep : C.blockDeep.card=1) (g : C.Face) (hg : g∈C.blockFaces) :
    ∃ f∈complex D hdeep,g.val=f.image (center D) := by
  have hi : g.val∈(complex D hdeep).image (fun f => f.image (center D)) := by
    rw [complex_image D hdeep]
    exact Finset.mem_image.mpr ⟨g,hg,rfl⟩
  obtain ⟨f,hf,hfg⟩ := Finset.mem_image.mp hi
  exact ⟨f,hf,hfg.symm⟩

theorem adjacent_exact (hdeep : C.blockDeep.card=1) (a c : Label k) :
    adjacent (complex D hdeep) a c=true ↔ VoronoiAdjacent C.centers (center D a) (center D c) := by
  simp only [adjacent,Bool.and_eq_true,Finset.checkAny_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hne,f,hf,ha,hc⟩
    obtain ⟨g,hg,hgf⟩ := face_actual D hdeep hf
    apply C.face_adjacency g
    · rw [hgf];exact Finset.mem_image.mpr ⟨a,ha,rfl⟩
    · rw [hgf];exact Finset.mem_image.mpr ⟨c,hc,rfl⟩
    · exact fun h => hne (center_injective D h)
  · intro hadj
    obtain ⟨g,hg,hag,hcg⟩ := C.blockEdge_has_blockFace
      (center_mem_block D a) (center_mem_block D c) hadj
    obtain ⟨f,hf,hgf⟩ := actual_face D hdeep g hg
    refine ⟨fun he => hadj.1 (congrArg (center D) he),f,hf,?_,?_⟩
    · rw [hgf] at hag
      obtain ⟨j,hj,hja⟩ := Finset.mem_image.mp hag
      exact (center_injective D hja) ▸ hj
    · rw [hgf] at hcg
      obtain ⟨j,hj,hjc⟩ := Finset.mem_image.mp hcg
      exact (center_injective D hjc) ▸ hj

theorem neighbors_image (hdeep : C.blockDeep.card=1) :
    (neighbors (complex D hdeep)).image D.shell=C.deepNeighbors := by
  ext v
  constructor
  · intro hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    have hadj := (Finset.mem_filter.mp hj).2
    rw [adjacent_exact,center_deep,center_shell] at hadj
    exact (C.mem_deepNeighbors _).mpr hadj
  · intro hv
    obtain ⟨j,hj⟩ := D.shell_surjective (C.oneDeep_neighbor_mem_shell hdeep hv)
    refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hj⟩
    rw [adjacent_exact,center_deep,center_shell,hj]
    exact (C.mem_deepNeighbors _).mp hv

theorem neighbors_card (hdeep : C.blockDeep.card=1) :
    (neighbors (complex D hdeep)).card=C.deepNeighbors.card := by
  rw [←neighbors_image D hdeep,Finset.card_image_of_injective _ D.shell_injective]

theorem incident_owner_adj (a : Fin k) (o : Fin b) (ho : o∈incidentOwners u a) :
    VoronoiAdjacent C.centers (D.owner o) (D.shell a) := by
  simp only [incidentOwners,Finset.mem_insert,Finset.mem_singleton] at ho
  rcases ho with rfl|rfl
  · exact D.support_left_adj a
  · simpa only [Equiv.apply_symm_apply] using D.support_right_adj ((finRotate k).symm a)

/-- All shell edges used by the complete central generator obey the
same physical owner exclusions as the original finite grammar. -/
theorem shell_edge_no_common_owner (hdeep : C.blockDeep.card=1) (a c : Fin k)
    (hneighbors : ¬(finRotate k a=c ∨ finRotate k c=a))
    (hac : adjacent (complex D hdeep) (shellLabel a) (shellLabel c)=true) :
    Disjoint (incidentOwners u a) (incidentOwners u c) := by
  apply Finset.disjoint_left.mpr
  intro o hoa hoc
  have hadj := (adjacent_exact D hdeep _ _).mp hac
  rw [center_shell,center_shell] at hadj
  exact D.chord_no_common_owner hneighbors hadj o
    (incident_owner_adj D a o hoa) (incident_owner_adj D c o hoc)

theorem shell_edge_owner_span (hdeep : C.blockDeep.card=1) (hb : b≤16)
    (a c : Fin k) (hac : adjacent (complex D hdeep) (shellLabel a) (shellLabel c)=true)
    (o p : Fin b) (ho : o∈incidentOwners u a) (hp : p∈incidentOwners u c) :
    DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan (D.relabel.owner o) (D.relabel.owner p)≤b-10 := by
  have hadj := (adjacent_exact D hdeep _ _).mp hac
  rw [center_shell,center_shell] at hadj
  let path : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk (D.owner o) (D.owner p) :=
    .cons (incident_owner_adj D a o ho)
      (.cons hadj (.cons (voronoiDualGraph_symmetric C.centers (incident_owner_adj D c p hp)) .nil))
  exact D.owner_path_span_three hb path le_rfl



end
end DiskCovering.N27.Lower.Classification.OneDeepDiagram
