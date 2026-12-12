module

public import DiskCovering.Exact.Certificate.TwoDeepGraph
public import DiskCovering.N27.Lower.Classification.Bundle07
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-! One enumeration of the two original deep sites, together with the
complete actual shell. Every incidence below counts all actual block
faces. No central triangulation, star decomposition, or order of the
two deep labels is supplied as a premise. -/
namespace DiskCovering.N27.Lower.Classification
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open DiskCovering.Exact.Certificate.TwoDeepGraph
open scoped Classical BigOperators
noncomputable section

structure ActualTwoDeepDiagram {R : ℝ} {b k : ℕ}
    (C : ActualCompetitor R) (u : Fin k → Fin b) where
  boundary : ActualBoundaryDiagram C u
  deep_count : C.blockDeep.card=2
  deepFlip : Bool := false

namespace ActualTwoDeepDiagram
variable {R : ℝ} {b k : ℕ} {C : ActualCompetitor R} {u : Fin k → Fin b}
variable (E : ActualTwoDeepDiagram C u)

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
def site : Fin (k+2) → Fin C.siteCount := Fin.addCases E.boundary.shell E.deep

@[simp] theorem site_shell (a : Fin k) : E.site (shellLabel a)=E.boundary.shell a := by
  simp only [site,shellLabel,Fin.addCases_left]
@[simp] theorem site_deep (d : Fin 2) : E.site (deepLabel d)=E.deep d := by
  simp only [site,deepLabel,Fin.addCases_right]

theorem shell_ne_deep (a : Fin k) (d : Fin 2) : E.boundary.shell a≠E.deep d := by
  intro h
  have hs := (Finset.mem_inter.mp (E.boundary.shell_mem a)).2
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
  · exact congrArg (fun i : Fin k => i.castAdd 2) (E.boundary.shell_injective hac)
  · exact False.elim (E.shell_ne_deep a c hac)
  · exact False.elim (E.shell_ne_deep c a hac.symm)
  · exact congrArg (Fin.natAdd k) (E.deep_injective hac)

theorem site_mem_block (a : Fin (k+2)) : E.site a∈C.block := by
  refine Fin.addCases ?_ ?_ a
  · intro j
    simp only [site,Fin.addCases_left]
    exact (Finset.mem_inter.mp (E.boundary.shell_mem j)).1
  · intro d
    simpa only [site,Fin.addCases_right] using (Finset.mem_sdiff.mp (E.deep_mem d)).1

theorem site_surjective_block {v : Fin C.siteCount} (hv : v∈C.block) :
    ∃ a : Fin (k+2),E.site a=v := by
  by_cases hs : v∈shellSites C.centers
  · obtain ⟨j,rfl⟩ := E.boundary.shell_surjective (Finset.mem_inter.mpr ⟨hv,hs⟩)
    exact ⟨shellLabel j,E.site_shell j⟩
  · obtain ⟨d,rfl⟩ := E.deep_surjective (Finset.mem_sdiff.mpr ⟨hv,hs⟩)
    exact ⟨deepLabel d,E.site_deep d⟩

theorem site_nonowner (a : Fin (k+2)) : E.site a∉C.owners :=
  DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (C.block_subset_nonowners (E.site_mem_block a))

theorem deep_nonowner (d : Fin 2) : E.deep d∉C.owners := by
  simpa only [E.site_deep] using E.site_nonowner (deepLabel d)

theorem no_owner_deep (i : Fin b) (d : Fin 2) :
    ¬VoronoiAdjacent C.centers (E.boundary.owner i) (E.deep d) := by
  intro hadj
  apply (Finset.mem_sdiff.mp (E.deep_mem d)).2
  exact Finset.mem_filter.mpr ⟨C.block_subset_nonowners
    (Finset.mem_sdiff.mp (E.deep_mem d)).1,E.boundary.owner i,E.boundary.owner_mem i,
    voronoiDualGraph_symmetric C.centers hadj⟩

theorem deep_neighbor_block (d : Fin 2) {v : Fin C.siteCount}
    (hv : VoronoiAdjacent C.centers (E.deep d) v) : v∈C.block :=
  C.cutData.deep_neighbors (E.deep d) (Finset.mem_sdiff.mp (E.deep_mem d)).1
    (Finset.mem_sdiff.mp (E.deep_mem d)).2 v hv

def graph : DiskCovering.Exact.Certificate.TwoDeepGraph.Data k where
  shell := fun a c => decide (VoronoiAdjacent C.centers (E.boundary.shell a) (E.boundary.shell c))
  left := fun a => decide (VoronoiAdjacent C.centers (E.deep 0) (E.boundary.shell a))
  right := fun a => decide (VoronoiAdjacent C.centers (E.deep 1) (E.boundary.shell a))
  joined := decide (VoronoiAdjacent C.centers (E.deep 0) (E.deep 1))

theorem adj_self_false (v : Fin C.siteCount) : ¬VoronoiAdjacent C.centers v v := fun h => h.1 rfl
theorem shell_deep_adj_iff (a : Fin k) (d : Fin 2) :
    VoronoiAdjacent C.centers (E.boundary.shell a) (E.deep d) ↔
      VoronoiAdjacent C.centers (E.deep d) (E.boundary.shell a) :=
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
  · simp only [DiskCovering.Exact.Certificate.TwoDeepGraph.Data.adj,site,Fin.addCases_left,graph,decide_eq_true_eq]
  · fin_cases c <;> simp [DiskCovering.Exact.Certificate.TwoDeepGraph.Data.adj,site,graph,E.shell_deep_adj_iff]
  · fin_cases a <;> simp [DiskCovering.Exact.Certificate.TwoDeepGraph.Data.adj,site,graph]
  · fin_cases a <;> fin_cases c <;>
      simp [DiskCovering.Exact.Certificate.TwoDeepGraph.Data.adj,site,graph,adj_self_false,E.deep_adj_iff]

theorem rim_iff (a c : Fin k) (hne : a≠c) :
    ((E.boundary.shell a,E.boundary.shell c)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block ∨
      (E.boundary.shell c,E.boundary.shell a)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block) ↔
    finRotate k a=c ∨ finRotate k c=a := by
  constructor
  · exact E.boundary.rim_implies_next hne
  · have make (j : Fin k) :
        ((E.boundary.shell j,E.boundary.shell (finRotate k j))∈
            DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block ∨
          (E.boundary.shell (finRotate k j),E.boundary.shell j)∈
            DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block) := by
      apply (C.actualBoundary.rim_pair_iff_cycle _ _).mpr
      refine ⟨DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C E.boundary.shell_count (E.boundary.relabel.edge j),?_⟩
      rcases E.boundary.relabel.shell_edge j with ⟨h0,h1⟩|⟨h0,h1⟩
      · left
        simp only [DiskCovering.N27.Lower.Classification.ActualBoundaryDiagram.shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell,h0,h1,
          DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv_rotate,and_self]
      · right
        simp only [DiskCovering.N27.Lower.Classification.ActualBoundaryDiagram.shell,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell,h0,h1,
          DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv_rotate,and_self]
    rintro (rfl|rfl)
    · exact make a
    · exact (make c).symm

theorem not_rim_deep (d : Fin 2) (v : Fin C.siteCount) :
    ¬((E.deep d,v)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block ∨
      (v,E.deep d)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block) := by
  intro h
  obtain ⟨j,hj⟩ := (C.actualBoundary.rim_pair_iff_cycle _ _).mp h
  have hm : E.deep d∈C.interfaceShell := by
    rcases hj with ⟨hd,_⟩|⟨_,hd⟩
    · rw [hd]; exact C.actualBoundary.vertex_mem j
    · rw [hd]; exact C.actualBoundary.vertex_mem _
  exact (Finset.mem_sdiff.mp (E.deep_mem d)).2 (Finset.mem_inter.mp hm).2

theorem shell_common_card (a c : Fin k) :
    (DiskCovering.N27.Lower.Classification.BlockCommonNeighbors.common C E.site (shellLabel a) (shellLabel c)).card=
      shellCount E.graph a c := by
  simp only [DiskCovering.N27.Lower.Classification.BlockCommonNeighbors.common,Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [site,shellLabel,Fin.addCases_left,Fin.addCases_right,Fin.sum_univ_two]
  simp [shellCount,thirds,graph,bit,Finset.card_filter,E.shell_deep_adj_iff,Nat.add_assoc,
    -Finset.sum_boole]

theorem left_common_card (a : Fin k) :
    (DiskCovering.N27.Lower.Classification.BlockCommonNeighbors.common C E.site (deepLabel 0) (shellLabel a)).card=
      leftCount E.graph a := by
  simp only [DiskCovering.N27.Lower.Classification.BlockCommonNeighbors.common,Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [site,shellLabel,deepLabel,Fin.addCases_left,Fin.addCases_right,Fin.sum_univ_two]
  simp [leftCount,along,graph,bit,Finset.card_filter,E.shell_deep_adj_iff,
    adj_self_false,and_comm,-Finset.sum_boole]

theorem right_common_card (a : Fin k) :
    (DiskCovering.N27.Lower.Classification.BlockCommonNeighbors.common C E.site (deepLabel 1) (shellLabel a)).card=
      rightCount E.graph a := by
  simp only [DiskCovering.N27.Lower.Classification.BlockCommonNeighbors.common,Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [site,shellLabel,deepLabel,Fin.addCases_left,Fin.addCases_right,Fin.sum_univ_two]
  simp [rightCount,along,graph,bit,Finset.card_filter,E.shell_deep_adj_iff,
    E.deep_adj_iff,adj_self_false,and_comm,-Finset.sum_boole]

theorem joined_common_card :
    (DiskCovering.N27.Lower.Classification.BlockCommonNeighbors.common C E.site (deepLabel 0) (deepLabel 1)).card=
      joinedCount E.graph := by
  simp only [DiskCovering.N27.Lower.Classification.BlockCommonNeighbors.common,Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [site,deepLabel,Fin.addCases_left,Fin.addCases_right,Fin.sum_univ_two]
  simp [joinedCount,graph,Finset.card_filter,adj_self_false,-Finset.sum_boole]

theorem graph_incidence : IncidenceValid E.graph := by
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
    · exact E.boundary.shell_adj a
    · exact voronoiDualGraph_symmetric C.centers (E.boundary.shell_adj c)
  · intro a c h
    have hadj : VoronoiAdjacent C.centers (E.boundary.shell a) (E.boundary.shell c) := of_decide_eq_true h
    have hne : a≠c := fun h => hadj.1 (congrArg E.boundary.shell h)
    rw [← E.shell_common_card]
    have he := DiskCovering.N27.Lower.Classification.BlockCommonNeighbors.common_card_rim C E.site E.site_injective E.site_mem_block
      (fun _ hv => E.site_surjective_block hv) (shellLabel a) (shellLabel c)
      (by simpa only [E.site_shell] using hadj)
    simpa [E.site_shell,E.rim_iff a c hne,target,rim] using he
  · intro a h
    have hadj : VoronoiAdjacent C.centers (E.deep 0) (E.boundary.shell a) := of_decide_eq_true h
    rw [← E.left_common_card]
    have he := DiskCovering.N27.Lower.Classification.BlockCommonNeighbors.common_card_rim C E.site E.site_injective E.site_mem_block
      (fun _ hv => E.site_surjective_block hv) (deepLabel 0) (shellLabel a)
      (by simpa only [E.site_shell,E.site_deep] using hadj)
    simpa only [E.site_shell,E.site_deep,ite_eq_right (E.not_rim_deep 0 _)] using he
  · intro a h
    have hadj : VoronoiAdjacent C.centers (E.deep 1) (E.boundary.shell a) := of_decide_eq_true h
    rw [← E.right_common_card]
    have he := DiskCovering.N27.Lower.Classification.BlockCommonNeighbors.common_card_rim C E.site E.site_injective E.site_mem_block
      (fun _ hv => E.site_surjective_block hv) (deepLabel 1) (shellLabel a)
      (by simpa only [E.site_shell,E.site_deep] using hadj)
    simpa only [E.site_shell,E.site_deep,ite_eq_right (E.not_rim_deep 1 _)] using he
  · intro h
    have hadj : VoronoiAdjacent C.centers (E.deep 0) (E.deep 1) := of_decide_eq_true h
    rw [← E.joined_common_card]
    have he := DiskCovering.N27.Lower.Classification.BlockCommonNeighbors.common_card_rim C E.site E.site_injective E.site_mem_block
      (fun _ hv => E.site_surjective_block hv) (deepLabel 0) (deepLabel 1)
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
  have h := C.nonowner_degree (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (E.deep_nonowner d))
  rw [← E.deep_neighbors_image,Finset.card_image_of_injective _ E.site_injective] at h
  exact h

theorem graph_degrees : 4≤leftDegree E.graph ∧ 4≤rightDegree E.graph := by
  have h0 := E.deep_neighbors_ge_four 0
  have h1 := E.deep_neighbors_ge_four 1
  have he0 : (E.neighbors (E.deep 0)).card=leftDegree E.graph := by
    simp only [neighbors,Finset.card_filter]
    rw [Fin.sum_univ_add]
    simp [site,leftDegree,graph,bit,Fin.sum_univ_two,Finset.card_filter,adj_self_false,
      -Finset.sum_boole]
  have he1 : (E.neighbors (E.deep 1)).card=rightDegree E.graph := by
    simp only [neighbors,Finset.card_filter]
    rw [Fin.sum_univ_add]
    simp [site,rightDegree,graph,bit,Fin.sum_univ_two,Finset.card_filter,
      adj_self_false,E.deep_adj_iff,-Finset.sum_boole]
  exact ⟨he0 ▸ h0,he1 ▸ h1⟩

theorem graph_recovered : reconstruct E.graph.shell E.graph.left E.graph.joined=E.graph :=
  reconstruct_exact E.graph_incidence

theorem graph_structural : Structural E.graph := by
  refine ⟨E.graph_incidence,?_,?_,?_,E.graph_degrees⟩
  · intro a c v w hcross hadj
    apply decide_eq_false
    exact E.boundary.no_interleaving_shell_chords a c v w hcross (of_decide_eq_true hadj)
  · intro a c v w hcross hadj hsplit
    exact E.boundary.no_deep_split a c v w hcross (of_decide_eq_true hadj)
      (E.deep_mem 0) (of_decide_eq_true hsplit.1) (of_decide_eq_true hsplit.2)
  · intro a c v w hcross hadj hsplit
    exact E.boundary.no_deep_split a c v w hcross (of_decide_eq_true hadj)
      (E.deep_mem 1) (of_decide_eq_true hsplit.1) (of_decide_eq_true hsplit.2)

def ownerNeighbors (a : Fin k) : Finset (Fin b) :=
  Finset.univ.filter (fun i => VoronoiAdjacent C.centers
    (E.boundary.shell a) (E.boundary.owner i))

theorem shell_neighbors_image (ha : C.outsideBlock.card=0) (a : Fin k) :
    DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers (E.boundary.shell a)=
      (E.ownerNeighbors a).image E.boundary.owner ∪
        (E.neighbors (E.boundary.shell a)).image E.site := by
  ext v
  constructor
  · intro hv
    have hadj := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hv
    by_cases ho : v∈C.owners
    · obtain ⟨i,rfl⟩ := E.boundary.owner_surjective ho
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hadj⟩,rfl⟩)
    · have hb : v∈C.block := by
        by_contra hn
        have hm : v∈C.outsideBlock := Finset.mem_sdiff.mpr
          ⟨DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr ho,hn⟩
        have he := Finset.card_eq_zero.mp ha
        rw [he] at hm
        exact Finset.notMem_empty _ hm
      obtain ⟨i,rfl⟩ := E.site_surjective_block hb
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hadj⟩,rfl⟩)
  · rintro hv
    rcases Finset.mem_union.mp hv with ho|hi'
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ho
      exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr (Finset.mem_filter.mp hi).2
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hi'
      exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr (Finset.mem_filter.mp hi).2

theorem shell_central_degree (a : Fin k) :
    (E.neighbors (E.boundary.shell a)).card=shellDegree E.graph a := by
  simp only [neighbors,Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp [site,shellDegree,graph,bit,Fin.sum_univ_two,Finset.card_filter,E.shell_deep_adj_iff,
    Nat.add_assoc,-Finset.sum_boole]

theorem graph_shell_degrees (ha : C.outsideBlock.card=0) (a : Fin k) :
    4≤(E.ownerNeighbors a).card+shellDegree E.graph a := by
  have hn : E.boundary.shell a∈C.nonowners := C.block_subset_nonowners
    (Finset.mem_inter.mp (E.boundary.shell_mem a)).1
  have h := C.nonowner_degree hn
  rw [E.shell_neighbors_image ha a,Finset.card_union_of_disjoint] at h
  · rw [Finset.card_image_of_injective _ E.boundary.owner_injective,
      Finset.card_image_of_injective _ E.site_injective,E.shell_central_degree] at h
    exact h
  · apply Finset.disjoint_left.mpr
    intro v hvO hvI
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hvO
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hvI
    exact E.site_nonowner j (hj.symm ▸ E.boundary.owner_mem i)

def swap : ActualTwoDeepDiagram C u := {E with deepFlip := !E.deepFlip}

@[simp] theorem swap_boundary : E.swap.boundary=E.boundary := rfl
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
  apply DiskCovering.Exact.Certificate.TwoDeepGraph.Data.ext
  · rfl
  · funext a
    simp only [graph,DiskCovering.Exact.Certificate.TwoDeepGraph.Data.swap,E.swap_boundary,E.swap_deep_zero]
  · funext a
    simp only [graph,DiskCovering.Exact.Certificate.TwoDeepGraph.Data.swap,E.swap_boundary,E.swap_deep_one]
  · exact hjoin

def ordered : ActualTwoDeepDiagram C u :=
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





end ActualTwoDeepDiagram
end
end DiskCovering.N27.Lower.Classification
