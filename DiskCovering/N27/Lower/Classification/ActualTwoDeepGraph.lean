module

public import DiskCovering.Exact.Certificate.TwoDeepGraph
public import DiskCovering.N27.Lower.Classification.Bundle01
public import DiskCovering.N27.Lower.Classification.ShellChordFilling
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-! The actual two-deep graph, with no support-order or annulus assumption.
Both eight- and nine-shell parents use this SAME physical construction.
The only input fields below are an already constructed original boundary,
its size, the actual deep count, and one global choice of deep order.
All adjacency, degrees, faces and noncrossing assertions are proved below. -/
namespace DiskCovering.N27.Lower.Classification
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open Exact.Certificate.TwoDeepGraph
open scoped Classical BigOperators
noncomputable section

structure ActualTwoDeepGraph {R : ℝ} (C : ActualCompetitor R) (k : ℕ) where
  boundary : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block
  shell_count : boundary.size = k
  deep_count : C.blockDeep.card = 2
  deepFlip : Bool := false

namespace ActualTwoDeepGraph
variable {R : ℝ} {k : ℕ} {C : ActualCompetitor R}
variable (E : ActualTwoDeepGraph C k)

def shellIndex : Fin k ≃ Fin E.boundary.size := (finCongr E.shell_count).symm

def shell (a : Fin k) : Fin C.siteCount := E.boundary.vertex (E.shellIndex a)

theorem shell_injective : Function.Injective E.shell :=
  E.boundary.vertex.injective.comp E.shellIndex.injective

theorem shell_mem (a : Fin k) : E.shell a ∈ C.interfaceShell := E.boundary.vertex_mem _

theorem shell_surjective {v : Fin C.siteCount} (hv : v ∈ C.interfaceShell) :
    ∃ a : Fin k, E.shell a = v := by
  change v ∈ C.block ∩ DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites C.centers at hv
  rw [← E.boundary.vertex_image] at hv
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
  obtain ⟨a, rfl⟩ := E.shellIndex.surjective j
  exact ⟨a, hj⟩

theorem shellIndex_rotate (a : Fin k) :
    E.shellIndex (_root_.finRotate k a) =
      _root_.finRotate E.boundary.size (E.shellIndex a) := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change (_root_.finRotate k a).val = (a.val + 1) % E.boundary.size
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, E.shell_count]

theorem shell_adj (a : Fin k) :
    VoronoiAdjacent C.centers (E.shell a) (E.shell (_root_.finRotate k a)) := by
  have h := DiskCovering.N27.Lower.Classification.CentralBlockLabels.shell_next_mem_neighbors C E.boundary (E.shellIndex a)
  rw [DiskCovering.N27.Lower.Classification.CentralBlockLabels.mem_blockNeighbors, DiskCovering.N27.Lower.Classification.CentralBlockLabels.site_shell,
    DiskCovering.N27.Lower.Classification.CentralBlockLabels.site_shell] at h
  simpa only [shell, E.shellIndex_rotate] using h

def deepEquiv : Fin 2 ≃ ↥C.blockDeep :=
  (if E.deepFlip then Equiv.swap 0 1 else Equiv.refl _).trans
    ((finCongr E.deep_count.symm).trans C.blockDeep.equivFin.symm)
def deep (d : Fin 2) : Fin C.siteCount := (E.deepEquiv d).val

theorem deep_mem (d : Fin 2) : E.deep d∈C.blockDeep := (E.deepEquiv d).property
theorem deep_injective : Function.Injective E.deep := by
  intro a d had
  exact E.deepEquiv.injective (Subtype.ext had)
theorem deep_surjective {v : Fin C.siteCount} (hv : v∈C.blockDeep) :
    ∃ d : Fin 2,E.deep d=v := by
  obtain ⟨d,hd⟩ := E.deepEquiv.surjective ⟨v,hv⟩
  exact ⟨d,congrArg Subtype.val hd⟩

def shellLabel (a : Fin k) : Fin (k+2) := a.castAdd 2
def deepLabel (d : Fin 2) : Fin (k+2) := Fin.natAdd k d
def site : Fin (k+2) → Fin C.siteCount := Fin.addCases E.shell E.deep

@[simp] theorem site_shell (a : Fin k) : E.site (shellLabel a)=E.shell a := by
  simp only [site,shellLabel,Fin.addCases_left]
@[simp] theorem site_deep (d : Fin 2) : E.site (deepLabel d)=E.deep d := by
  simp only [site,deepLabel,Fin.addCases_right]

theorem shell_ne_deep (a : Fin k) (d : Fin 2) : E.shell a≠E.deep d := by
  intro h
  have hs := (Finset.mem_inter.mp (E.shell_mem a)).2
  exact (Finset.mem_sdiff.mp (E.deep_mem d)).2 (h ▸ hs)

theorem site_injective : Function.Injective E.site := by
  intro a c hac
  have cases_label (v : Fin (k+2)) :
      (∃ a : Fin k,v=a.castAdd 2) ∨ (∃ d : Fin 2,v=Fin.natAdd k d) := by
    refine Fin.addCases ?_ ?_ v
    · intro a; exact Or.inl ⟨a,rfl⟩
    · intro d; exact Or.inr ⟨d,rfl⟩
  rcases cases_label a with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases cases_label c with ⟨c,rfl⟩|⟨c,rfl⟩
  all_goals simp only [site,Fin.addCases_left,Fin.addCases_right] at hac
  · exact congrArg (fun i : Fin k => i.castAdd 2) (E.shell_injective hac)
  · exact False.elim (E.shell_ne_deep a c hac)
  · exact False.elim (E.shell_ne_deep c a hac.symm)
  · exact congrArg (Fin.natAdd k) (E.deep_injective hac)

theorem site_mem_block (a : Fin (k+2)) : E.site a∈C.block := by
  refine Fin.addCases ?_ ?_ a
  · intro j
    simp only [site,Fin.addCases_left]
    exact (Finset.mem_inter.mp (E.shell_mem j)).1
  · intro d
    simpa only [site,Fin.addCases_right] using (Finset.mem_sdiff.mp (E.deep_mem d)).1

theorem site_surjective_block {v : Fin C.siteCount} (hv : v∈C.block) :
    ∃ a : Fin (k+2),E.site a=v := by
  by_cases hs : v∈shellSites C.centers
  · obtain ⟨j,rfl⟩ := E.shell_surjective (Finset.mem_inter.mpr ⟨hv,hs⟩)
    exact ⟨shellLabel j,E.site_shell j⟩
  · obtain ⟨d,rfl⟩ := E.deep_surjective (Finset.mem_sdiff.mpr ⟨hv,hs⟩)
    exact ⟨deepLabel d,E.site_deep d⟩

theorem site_nonowner (a : Fin (k+2)) : E.site a∉C.owners :=
  DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (C.block_subset_nonowners (E.site_mem_block a))

theorem deep_nonowner (d : Fin 2) : E.deep d∉C.owners := by
  simpa only [E.site_deep] using E.site_nonowner (deepLabel d)

theorem no_owner_deep {i : Fin C.siteCount} (hi : i ∈ C.owners) (d : Fin 2) :
    ¬VoronoiAdjacent C.centers i (E.deep d) := by
  intro hadj
  apply (Finset.mem_sdiff.mp (E.deep_mem d)).2
  exact Finset.mem_filter.mpr ⟨C.block_subset_nonowners
    (Finset.mem_sdiff.mp (E.deep_mem d)).1,i,hi,
    voronoiDualGraph_symmetric C.centers hadj⟩

theorem deep_neighbor_block (d : Fin 2) {v : Fin C.siteCount}
    (hv : VoronoiAdjacent C.centers (E.deep d) v) : v∈C.block :=
  C.cutData.deep_neighbors (E.deep d) (Finset.mem_sdiff.mp (E.deep_mem d)).1
    (Finset.mem_sdiff.mp (E.deep_mem d)).2 v hv

def graph : Exact.Certificate.TwoDeepGraph.Data k where
  shell := fun a c => decide (VoronoiAdjacent C.centers (E.shell a) (E.shell c))
  left := fun a => decide (VoronoiAdjacent C.centers (E.deep 0) (E.shell a))
  right := fun a => decide (VoronoiAdjacent C.centers (E.deep 1) (E.shell a))
  joined := decide (VoronoiAdjacent C.centers (E.deep 0) (E.deep 1))

theorem adj_self_false (v : Fin C.siteCount) : ¬VoronoiAdjacent C.centers v v := fun h => h.1 rfl
theorem shell_deep_adj_iff (a : Fin k) (d : Fin 2) :
    VoronoiAdjacent C.centers (E.shell a) (E.deep d) ↔
      VoronoiAdjacent C.centers (E.deep d) (E.shell a) :=
  ⟨fun h => voronoiDualGraph_symmetric C.centers h,
    fun h => voronoiDualGraph_symmetric C.centers h⟩
theorem deep_adj_iff : VoronoiAdjacent C.centers (E.deep 1) (E.deep 0) ↔
    VoronoiAdjacent C.centers (E.deep 0) (E.deep 1) :=
  ⟨fun h => voronoiDualGraph_symmetric C.centers h,
    fun h => voronoiDualGraph_symmetric C.centers h⟩

theorem graph_adj_iff (a c : Fin (k+2)) :
    E.graph.adj a c=true ↔ VoronoiAdjacent C.centers (E.site a) (E.site c) := by
  have label_cases (v : Fin (k+2)) :
      (∃ a : Fin k,v=a.castAdd 2) ∨ (∃ d : Fin 2,v=Fin.natAdd k d) := by
    refine Fin.addCases ?_ ?_ v
    · intro a; exact Or.inl ⟨a,rfl⟩
    · intro d; exact Or.inr ⟨d,rfl⟩
  rcases label_cases a with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases label_cases c with ⟨c,rfl⟩|⟨c,rfl⟩
  · simp only [Exact.Certificate.TwoDeepGraph.Data.adj,site,Fin.addCases_left,graph,decide_eq_true_eq]
  · fin_cases c <;> simp [Exact.Certificate.TwoDeepGraph.Data.adj,site,graph,E.shell_deep_adj_iff]
  · fin_cases a <;> simp [Exact.Certificate.TwoDeepGraph.Data.adj,site,graph]
  · fin_cases a <;> fin_cases c <;>
      simp [Exact.Certificate.TwoDeepGraph.Data.adj,site,graph,adj_self_false,E.deep_adj_iff]

theorem rim_iff (a c : Fin k) :
    ((E.shell a,E.shell c) ∈ DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block ∨
      (E.shell c,E.shell a) ∈ DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block) ↔
    _root_.finRotate k a = c ∨ _root_.finRotate k c = a := by
  rw [DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.Data.rim_pair_iff_cycle E.boundary]
  constructor
  · rintro ⟨j, h | h⟩
    · obtain ⟨a', rfl⟩ := E.shellIndex.surjective j
      have ha : a = a' := E.shell_injective h.1
      have hc : c = _root_.finRotate k a' :=
        E.shell_injective (by simpa only [shell, E.shellIndex_rotate] using h.2)
      exact Or.inl (by rw [ha, hc])
    · obtain ⟨c', rfl⟩ := E.shellIndex.surjective j
      have hc : c = c' := E.shell_injective h.1
      have ha : a = _root_.finRotate k c' :=
        E.shell_injective (by simpa only [shell, E.shellIndex_rotate] using h.2)
      exact Or.inr (by rw [ha, hc])
  · rintro (rfl | rfl)
    · exact ⟨E.shellIndex a, Or.inl ⟨rfl, by simp only [shell, E.shellIndex_rotate]⟩⟩
    · exact ⟨E.shellIndex c, Or.inr ⟨rfl, by simp only [shell, E.shellIndex_rotate]⟩⟩

theorem not_rim_deep (d : Fin 2) (v : Fin C.siteCount) :
    ¬((E.deep d,v) ∈ DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block ∨
      (v,E.deep d) ∈ DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block) := by
  intro h
  obtain ⟨j,hj⟩ := (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.Data.rim_pair_iff_cycle E.boundary _ _).mp h
  have hm : E.deep d ∈ C.interfaceShell := by
    rcases hj with ⟨hd,_⟩ | ⟨_,hd⟩
    · rw [hd]; exact E.boundary.vertex_mem j
    · rw [hd]; exact E.boundary.vertex_mem _
  exact (Finset.mem_sdiff.mp (E.deep_mem d)).2 (Finset.mem_inter.mp hm).2

theorem shell_common_card (a c : Fin k) :
    (DiskCovering.N27.Lower.Classification.CentralEnumeration.common C E.site (shellLabel a) (shellLabel c)).card=
      shellCount E.graph a c := by
  simp only [DiskCovering.N27.Lower.Classification.CentralEnumeration.common,Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [site,shellLabel,Fin.addCases_left,Fin.addCases_right,Fin.sum_univ_two]
  simp [shellCount,thirds,graph,bit,Finset.card_filter,E.shell_deep_adj_iff,Nat.add_assoc,
    -Finset.sum_boole]

theorem left_common_card (a : Fin k) :
    (DiskCovering.N27.Lower.Classification.CentralEnumeration.common C E.site (deepLabel 0) (shellLabel a)).card=
      leftCount E.graph a := by
  simp only [DiskCovering.N27.Lower.Classification.CentralEnumeration.common,Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [site,shellLabel,deepLabel,Fin.addCases_left,Fin.addCases_right,Fin.sum_univ_two]
  simp [leftCount,along,graph,bit,Finset.card_filter,E.shell_deep_adj_iff,
    adj_self_false,and_comm,-Finset.sum_boole]

theorem right_common_card (a : Fin k) :
    (DiskCovering.N27.Lower.Classification.CentralEnumeration.common C E.site (deepLabel 1) (shellLabel a)).card=
      rightCount E.graph a := by
  simp only [DiskCovering.N27.Lower.Classification.CentralEnumeration.common,Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [site,shellLabel,deepLabel,Fin.addCases_left,Fin.addCases_right,Fin.sum_univ_two]
  simp [rightCount,along,graph,bit,Finset.card_filter,E.shell_deep_adj_iff,
    E.deep_adj_iff,adj_self_false,and_comm,-Finset.sum_boole]

theorem joined_common_card :
    (DiskCovering.N27.Lower.Classification.CentralEnumeration.common C E.site (deepLabel 0) (deepLabel 1)).card=
      joinedCount E.graph := by
  simp only [DiskCovering.N27.Lower.Classification.CentralEnumeration.common,Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [site,deepLabel,Fin.addCases_left,Fin.addCases_right,Fin.sum_univ_two]
  simp [joinedCount,graph,Finset.card_filter,adj_self_false,-Finset.sum_boole]

theorem graph_incidence (hdeep : deepSites C.centers ⊆ C.block) : IncidenceValid E.graph := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro a
    simp [graph,adj_self_false]
  · intro a c
    apply Bool.eq_iff_iff.mpr
    simp only [graph,decide_eq_true_eq]
    exact ⟨fun h => voronoiDualGraph_symmetric C.centers h,
      fun h => voronoiDualGraph_symmetric C.centers h⟩
  · intro a c h
    have h := of_decide_eq_true h
    apply decide_eq_true
    rcases h with rfl|rfl
    · exact E.shell_adj a
    · exact voronoiDualGraph_symmetric C.centers (E.shell_adj c)
  · intro a c h
    have hadj : VoronoiAdjacent C.centers (E.shell a) (E.shell c) := of_decide_eq_true h
    have hne : a≠c := fun h => hadj.1 (congrArg E.shell h)
    rw [← E.shell_common_card]
    have he := DiskCovering.N27.Lower.Classification.CentralEnumeration.common_card_rim C E.boundary E.site E.site_injective E.site_mem_block
      (fun _ hv => E.site_surjective_block hv) hdeep (shellLabel a) (shellLabel c)
      (by simpa only [E.site_shell] using hadj)
    simpa [E.site_shell,E.rim_iff a c,target,rim] using he
  · intro a h
    have hadj : VoronoiAdjacent C.centers (E.deep 0) (E.shell a) := of_decide_eq_true h
    rw [← E.left_common_card]
    have he := DiskCovering.N27.Lower.Classification.CentralEnumeration.common_card_rim C E.boundary E.site E.site_injective E.site_mem_block
      (fun _ hv => E.site_surjective_block hv) hdeep (deepLabel 0) (shellLabel a)
      (by simpa only [E.site_shell,E.site_deep] using hadj)
    simpa only [E.site_shell,E.site_deep,ite_eq_right (E.not_rim_deep 0 _)] using he
  · intro a h
    have hadj : VoronoiAdjacent C.centers (E.deep 1) (E.shell a) := of_decide_eq_true h
    rw [← E.right_common_card]
    have he := DiskCovering.N27.Lower.Classification.CentralEnumeration.common_card_rim C E.boundary E.site E.site_injective E.site_mem_block
      (fun _ hv => E.site_surjective_block hv) hdeep (deepLabel 1) (shellLabel a)
      (by simpa only [E.site_shell,E.site_deep] using hadj)
    simpa only [E.site_shell,E.site_deep,ite_eq_right (E.not_rim_deep 1 _)] using he
  · intro h
    have hadj : VoronoiAdjacent C.centers (E.deep 0) (E.deep 1) := of_decide_eq_true h
    rw [← E.joined_common_card]
    have he := DiskCovering.N27.Lower.Classification.CentralEnumeration.common_card_rim C E.boundary E.site E.site_injective E.site_mem_block
      (fun _ hv => E.site_surjective_block hv) hdeep (deepLabel 0) (deepLabel 1)
      (by simpa only [E.site_deep] using hadj)
    simpa only [E.site_deep,ite_eq_right (E.not_rim_deep 0 _)] using he

def neighbors (v : Fin C.siteCount) : Finset (Fin (k+2)) :=
  Finset.univ.filter (fun a => VoronoiAdjacent C.centers v (E.site a))

theorem deep_neighbors_image (d : Fin 2) :
    (E.neighbors (E.deep d)).image E.site=
      DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers (E.deep d) := by
  ext v
  constructor
  · rintro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr (Finset.mem_filter.mp ha).2
  · intro hv
    have hadj := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hv
    obtain ⟨a,rfl⟩ := E.site_surjective_block (E.deep_neighbor_block d hadj)
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hadj⟩,rfl⟩

theorem deep_neighbors_ge_four (d : Fin 2) : 4≤(E.neighbors (E.deep d)).card := by
  have h := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four
    C.prepared.normalizedCover C.prepared.private_points (E.deep d) (E.deep_nonowner d)
  rw [← E.deep_neighbors_image,Finset.card_image_of_injective _ E.site_injective] at h
  exact h

theorem graph_degrees : 4≤leftDegree E.graph ∧ 4≤rightDegree E.graph := by
  have h0 := E.deep_neighbors_ge_four 0
  have h1 := E.deep_neighbors_ge_four 1
  have he0 : (E.neighbors (E.deep 0)).card=leftDegree E.graph := by
    simp only [neighbors,Finset.card_filter]
    rw [Fin.sum_univ_add]
    simp [site,leftDegree,graph,bit,Finset.card_filter,adj_self_false,-Finset.sum_boole]
  have he1 : (E.neighbors (E.deep 1)).card=rightDegree E.graph := by
    simp only [neighbors,Finset.card_filter]
    rw [Fin.sum_univ_add]
    simp [site,rightDegree,graph,bit,Finset.card_filter,
      adj_self_false,E.deep_adj_iff,-Finset.sum_boole]
  exact ⟨he0 ▸ h0,he1 ▸ h1⟩

theorem graph_recovered (hdeep : deepSites C.centers ⊆ C.block) : reconstruct E.graph.shell E.graph.left E.graph.joined=E.graph :=
  reconstruct_exact (E.graph_incidence hdeep)

theorem graph_structural (hdeep : deepSites C.centers ⊆ C.block) : Structural E.graph := by
  have cross {a b v w : Fin k} (h : Crossing a b v w) :
      Crossing (E.shellIndex a) (E.shellIndex b) (E.shellIndex v) (E.shellIndex w) := by
    have hval (x : Fin k) : (E.shellIndex x).val = x.val := rfl
    simpa only [Crossing, Fin.lt_def, hval] using h
  refine ⟨E.graph_incidence hdeep, ?_, ?_, ?_, E.graph_degrees⟩
  · intro a b v w hcross hadj
    apply decide_eq_false
    exact DiskCovering.N27.Lower.Classification.ShellChordFilling.no_crossing_chord C E.boundary hdeep
      _ _ _ _ (cross hcross) (of_decide_eq_true hadj)
  · intro a b v w hcross hadj hsplit
    exact DiskCovering.N27.Lower.Classification.ShellChordFilling.no_crossing_deep_neighbors C E.boundary hdeep
      _ _ _ _ (cross hcross) (of_decide_eq_true hadj) (E.deep_mem 0)
      (of_decide_eq_true hsplit.1) (of_decide_eq_true hsplit.2)
  · intro a b v w hcross hadj hsplit
    exact DiskCovering.N27.Lower.Classification.ShellChordFilling.no_crossing_deep_neighbors C E.boundary hdeep
      _ _ _ _ (cross hcross) (of_decide_eq_true hadj) (E.deep_mem 1)
      (of_decide_eq_true hsplit.1) (of_decide_eq_true hsplit.2)

/-- This obstruction concerns full actual degrees, not degrees in an
arbitrarily thinned necessary subnet. -/
theorem no_adjacent_four_four :
    ¬(E.graph.joined = true ∧ leftDegree E.graph = 4 ∧ rightDegree E.graph = 4) := by
  rintro ⟨hj, hl, hr⟩
  have hdegree (d : Fin 2) :
      (E.neighbors (E.deep d)).card =
        (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers (E.deep d)).card := by
    rw [← E.deep_neighbors_image, Finset.card_image_of_injective _ E.site_injective]
  have he0 : (E.neighbors (E.deep 0)).card = leftDegree E.graph := by
    simp only [neighbors, Finset.card_filter]
    rw [Fin.sum_univ_add]
    simp [site, leftDegree, graph, bit, Finset.card_filter, adj_self_false, -Finset.sum_boole]
  have he1 : (E.neighbors (E.deep 1)).card = rightDegree E.graph := by
    simp only [neighbors, Finset.card_filter]
    rw [Fin.sum_univ_add]
    simp [site, rightDegree, graph, bit, Finset.card_filter,
      adj_self_false, E.deep_adj_iff, -Finset.sum_boole]
  have deep_actual (d : Fin 2) : E.deep d ∈ deepSites C.centers :=
    Finset.mem_sdiff.mpr ⟨C.block_subset_nonowners (Finset.mem_sdiff.mp (E.deep_mem d)).1,
      (Finset.mem_sdiff.mp (E.deep_mem d)).2⟩
  exact C.no_adjacent_deep_degree_four (deep_actual 0) (deep_actual 1)
    (of_decide_eq_true hj) ((hdegree 0).symm.trans (he0.trans hl))
    ((hdegree 1).symm.trans (he1.trans hr))

def swap : ActualTwoDeepGraph C k := {E with deepFlip := !E.deepFlip}

@[simp] theorem swap_boundary : E.swap.boundary=E.boundary := rfl
@[simp] theorem swap_shell : E.swap.shell=E.shell := rfl
@[simp] theorem swap_deep_zero : E.swap.deep 0=E.deep 1 := by
  cases h : E.deepFlip <;> simp [swap,deep,deepEquiv,h]
@[simp] theorem swap_deep_one : E.swap.deep 1=E.deep 0 := by
  cases h : E.deepFlip <;> simp [swap,deep,deepEquiv,h]

theorem swap_graph : E.swap.graph=E.graph.swap := by
  have hjoin : E.swap.graph.joined=E.graph.joined := by
    change decide (VoronoiAdjacent C.centers (E.swap.deep 0) (E.swap.deep 1))=
      decide (VoronoiAdjacent C.centers (E.deep 0) (E.deep 1))
    rw [E.swap_deep_zero,E.swap_deep_one]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using E.deep_adj_iff
  apply Exact.Certificate.TwoDeepGraph.Data.ext
  · rfl
  · funext a
    simp only [graph,Exact.Certificate.TwoDeepGraph.Data.swap,E.swap_shell,E.swap_deep_zero]
  · funext a
    simp only [graph,Exact.Certificate.TwoDeepGraph.Data.swap,E.swap_shell,E.swap_deep_one]
  · exact hjoin

def ordered : ActualTwoDeepGraph C k :=
  if maskValue E.graph.left≤maskValue E.graph.right then E else E.swap

@[simp] theorem ordered_boundary : E.ordered.boundary=E.boundary := by
  unfold ordered
  split_ifs <;> rfl

theorem ordered_graph :
    maskValue E.ordered.graph.left≤maskValue E.ordered.graph.right := by
  unfold ordered
  split_ifs with h
  · exact h
  · rw [E.swap_graph]
    exact le_of_lt (Nat.lt_of_not_ge h)

@[simp] theorem ordered_shell : E.ordered.shell = E.shell := by
  unfold ordered
  split_ifs <;> rfl

/-- Constructed directly from actual counts in either requested two-deep parent. -/
def of_counts (C : ActualCompetitor R) (hB : 15 ≤ C.owners.card)
    (hk : C.interfaceShell.card = k) (hd : C.blockDeep.card = 2) :
    ActualTwoDeepGraph C k where
  boundary := C.boundary_of_fifteen_le hB
  shell_count := (C.boundary_of_fifteen_le hB).size_eq_shell_card.trans hk
  deep_count := hd

end ActualTwoDeepGraph
end
end DiskCovering.N27.Lower.Classification
