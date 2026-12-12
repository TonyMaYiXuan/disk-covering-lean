module

public import DiskCovering.N25.Lower.Classification.GeneralCentralCoreCodeTransport
public import DiskCovering.N25.Lower.Classification.GeneralCentralCoreClosure
public import DiskCovering.N25.Lower.B15.K9.Core.Catalog

@[expose] public section

/-! Original 9-shell/one-deep central labels and complete face transport.
The central block may omit one actual interior site. The graph has nine
rim edges, nine other edges, at least four spokes, shell-induced degree at
most five and the exact common-neighbor count on every original edge. -/

namespace DiskCovering.N25.Lower.B15.K9.Core.NineCore.Actual
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N25.Lower.Classification

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Classical
noncomputable section

structure Parameters {ρ : ℝ} (C : Prepared25 ρ) : Prop where
  shell : C.centralShell.card=9
  deep : (deepSites C.center).card=1
  outside : (interiorSites C.center\C.centralBlock).card≤1

theorem parameters {ρ : ℝ} (C : Prepared25 ρ) (hB : 14≤C.boundary.count)
    (hs : C.centralShell.card=9) (hd : (deepSites C.center).card=1) : Parameters C :=
  ⟨hs,hd,by
    have h := C.central_parameter_sum
    have hm := C.within_budget
    omega⟩

theorem coreParameters {ρ : ℝ} (C : Prepared25 ρ) (P : Parameters C) :
    Classification.GeneralCentralCoreActual.Parameters C 9 1 := ⟨P.shell,P.deep⟩

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : Parameters C)

include P in
theorem boundary_size : D.size=9 :=
  Classification.GeneralCentralCoreActual.boundary_size C D (coreParameters C P)

abbrev shellLabel (v : Shell) : Fin C.m :=
  Classification.GeneralCentralCoreActual.shellLabel C D (coreParameters C P) v
abbrev label : Vertex ↪ Fin C.m :=
  Classification.GeneralCentralCoreActual.label C D (coreParameters C P)
abbrev graph (a b : Vertex) : Prop :=
  Classification.GeneralCentralCoreActual.graph C D (coreParameters C P) a b
abbrev transport (f : Finset Nat) : Finset (Fin C.m) :=
  Classification.GeneralCentralCoreActual.transport C D (coreParameters C P) f
abbrev actualFaces : Finset (Finset Nat) :=
  Classification.GeneralCentralCoreActual.actualFaces C D (coreParameters C P)

theorem shellLabel_mem (v : Shell) : shellLabel C D P v∈C.centralShell :=
  Classification.GeneralCentralCoreActual.shellLabel_mem C D (coreParameters C P) v
theorem shellLabel_injective : Function.Injective (shellLabel C D P) :=
  Classification.GeneralCentralCoreActual.shellLabel_injective C D (coreParameters C P)
theorem shellLabel_image : Finset.univ.image (shellLabel C D P)=C.centralShell :=
  Classification.GeneralCentralCoreActual.shellLabel_image C D (coreParameters C P)
theorem shellLabel_cast (i : Fin D.size) :
    shellLabel C D P (Fin.cast (boundary_size C D P) i)=D.vertex i :=
  Classification.GeneralCentralCoreActual.shellLabel_cast C D (coreParameters C P) i
theorem shellLabel_rotate (v : Shell) :
    shellLabel C D P (finRotate 9 v)=
      D.vertex (finRotate D.size (Fin.cast (boundary_size C D P).symm v)) :=
  Classification.GeneralCentralCoreActual.shellLabel_rotate C D (coreParameters C P) v
theorem label_shell (v : Shell) : label C D P (shellVertex v)=shellLabel C D P v :=
  Classification.GeneralCentralCoreActual.label_shell C D (coreParameters C P) v
theorem label_mem (v : Vertex) : label C D P v∈C.centralBlock :=
  Classification.GeneralCentralCoreActual.label_mem C D (coreParameters C P) v
theorem label_image : Finset.univ.image (label C D P)=C.centralBlock :=
  Classification.GeneralCentralCoreActual.label_image C D (coreParameters C P)

include P in
theorem deep_singleton : deepSites C.center={C.originSite.val} := by
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp P.deep
  have hm := C.originSite_deep
  rw [hz,Finset.mem_singleton] at hm
  simpa only [←hm] using hz

theorem label_hub : label C D P 9=C.originSite.val := by
  have h := Classification.GeneralCentralCoreActual.deepLabel_mem C (coreParameters C P) 0
  rw [deep_singleton C P,Finset.mem_singleton] at h
  exact (Classification.GeneralCentralCoreActual.label_deep C D (coreParameters C P) 0).trans h

theorem graph_symm (a b : Vertex) (h : graph C D P a b) : graph C D P b a :=
  Classification.GeneralCentralCoreActual.graph_symm C D (coreParameters C P) a b h
theorem graph_loop (a : Vertex) : ¬graph C D P a a :=
  Classification.GeneralCentralCoreActual.graph_loop C D (coreParameters C P) a
theorem consecutive_graph (v : Shell) :
    graph C D P (shellVertex v) (shellVertex (finRotate 9 v)) :=
  Classification.GeneralCentralCoreActual.consecutive_graph C D (coreParameters C P) v
theorem graph_rim (a b : Vertex) (h : rimEdge a b) : graph C D P a b :=
  Classification.GeneralCentralCoreActual.graph_rim C D (coreParameters C P) a b h

private theorem nonhub_filter_card (f : Vertex→Bool) (hf : f 9=false) :
    (Finset.univ.filter (fun v : Vertex => f v=true)).card=
      (Finset.univ.filter (fun v : Shell => f (shellVertex v)=true)).card := by
  have himg : Finset.univ.filter (fun v : Vertex => f v=true) =
      (Finset.univ.filter (fun v : Shell => f (shellVertex v)=true)).image shellVertex := by
    ext ⟨v,hv⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro hfv
      have hv9 : v<9 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hv) (fun hne => by
        have hv' : (⟨v,hv⟩ : Vertex)=9 := Fin.ext hne
        rw [hv',hf] at hfv
        cases hfv)
      exact ⟨⟨v,hv9⟩,hfv,Fin.ext rfl⟩
    · rintro ⟨w,hw,hwe⟩
      simpa only [←hwe] using hw
  rw [himg,Finset.card_image_of_injective]
  intro a b h
  exact Fin.ext (by simpa [shellVertex] using congrArg Fin.val h)

theorem graph_hub_degree : 4≤(pullHub (graph C D P)).card := by
  have h := Classification.GeneralCentralCoreActual.graph_deep_degree C D (coreParameters C P) 0
  change 4≤(Finset.univ.filter (fun v : Vertex => graph C D P 9 v)).card at h
  have hf := nonhub_filter_card (fun v => decide (graph C D P 9 v))
    (by simp [graph_loop C D P])
  have he : (Finset.univ.filter (fun v : Vertex => graph C D P 9 v)).card=
      (pullHub (graph C D P)).card := by simpa [pullHub] using hf
  rwa [he] at h

def chords : Finset Edge := pullChords (graph C D P)
def neighbors : Finset Nat := pullNeighbors (graph C D P)

theorem chords_subset : chords C D P⊆chordPool := pullChords_subset _
theorem neighbors_subset : neighbors C D P⊆Finset.range 9 := pullNeighbors_subset _
theorem neighbors_card_lower : 4≤(neighbors C D P).card := by
  rw [neighbors,pullNeighbors_card]
  exact graph_hub_degree C D P

theorem actual_adjacency (a b : Vertex) :
    Adj (chords C D P) (neighbors C D P) a b ↔ graph C D P a b :=
  pull_adjacency _ (graph_symm C D P) (graph_loop C D P) (graph_rim C D P) a b

theorem actual_shell_degree : ShellDegree (chords C D P) := by
  apply pull_shell_degree _ (graph_symm C D P) (graph_loop C D P) (graph_rim C D P)
  intro v
  have h := Classification.GeneralCentralCoreActual.graph_shell_degree C D (coreParameters C P) v
  change (Finset.univ.filter (fun w : Shell =>
    graph C D P (shellVertex v) (shellVertex w))).card+4≤9 at h
  omega

theorem actual_graph_incidences : GraphIncidences (chords C D P) (neighbors C D P) := by
  apply pull_graph_incidences _ (graph_symm C D P) (graph_loop C D P) (graph_rim C D P)
  intro a b hab
  exact Classification.GeneralCentralCoreActual.graph_face_incidence C D (coreParameters C P) a b hab

theorem chord_neighbor_count : (chords C D P).card+(neighbors C D P).card=9 := by
  have h := Classification.GeneralCentralCoreActual.encoded_edges_count C D (coreParameters C P)
    (edges (chords C D P) (neighbors C D P))
    (fun e he => edges_bounds (chords_subset C D P) (neighbors_subset C D P) he)
    (actual_adjacency C D P)
  rw [edges_card (chords_subset C D P) (neighbors_subset C D P)] at h
  omega

theorem actualFaces_eq_cliques :
    actualFaces C D P=cliqueFaces (chords C D P) (neighbors C D P) :=
  Classification.GeneralCentralCoreActual.encoded_faces_transport C D (coreParameters C P)
    (edges (chords C D P) (neighbors C D P)) trianglePool
    (fun _t ht => triangle_bounds ht) (fun _f hf hc => triangle_complete hf hc)
    (actual_adjacency C D P)

/-- The exact physical chord and spoke sets, in one common rim frame, belong
to an exported row. Transforming both sets in the same frame retains the
position of every true triangle in `actualFaces_eq_cliques`. -/
theorem actual_catalog :
    ∃ (k : Fin 97) (a b : Frame),
      (chords C D P).image (DiskCovering.N25.Lower.B15.K9.Core.NineCore.Frame.edge a) = (DiskCovering.N25.Lower.B15.K9.Core.NineCore.graph k).1.image (DiskCovering.N25.Lower.B15.K9.Core.NineCore.Frame.edge b) ∧
      (neighbors C D P).image (DiskCovering.N25.Lower.B15.K9.Core.NineCore.Frame.turn a) = (DiskCovering.N25.Lower.B15.K9.Core.NineCore.graph k).2.image (DiskCovering.N25.Lower.B15.K9.Core.NineCore.Frame.turn b) :=
  catalog (chords_subset C D P) (neighbors_subset C D P) (chord_neighbor_count C D P)
    (neighbors_card_lower C D P) (actual_shell_degree C D P) (actual_graph_incidences C D P)

theorem actual_face_subset {f : Finset Nat} (hf : f∈actualFaces C D P) :
    f⊆Finset.range 10 :=
  Classification.GeneralCentralCoreActual.actual_face_subset C D (coreParameters C P) hf

theorem actual_face_transport {f : Finset Nat} (hf : f∈actualFaces C D P) :
    transport C D P f∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets C.center C.centralBlock :=
  Classification.GeneralCentralCoreActual.actual_face_transport C D (coreParameters C P) hf

theorem actual_face_adjacency {f : Finset Nat} (hf : f∈actualFaces C D P)
    (a b : Vertex) (ha : a.val∈f) (hb : b.val∈f) (hne : a≠b) : graph C D P a b :=
  Classification.GeneralCentralCoreActual.actual_face_adjacency C D (coreParameters C P) hf a b ha hb hne

theorem actual_faces_transport : (actualFaces C D P).image (transport C D P)=
    DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets C.center C.centralBlock :=
  Classification.GeneralCentralCoreActual.actual_faces_transport C D (coreParameters C P)

include P in
/-- Compatibility name for the minimal global face-completeness fact.
There may still be one interior site outside the central block. -/
theorem internal_face_subset
    (f : VoronoiFace C.center) (hf : ∀v∈f.val,v∉unitBoundaryCells C.center) :
    f.val⊆C.centralBlock := C.internal_face_subset_of_outside_le_one P.outside f hf

end
end DiskCovering.N25.Lower.B15.K9.Core.NineCore.Actual
