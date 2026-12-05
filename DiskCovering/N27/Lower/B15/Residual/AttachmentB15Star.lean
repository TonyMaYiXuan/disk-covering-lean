module

public import DiskCovering.N27.Lower.B15.Residual.AttachmentB15Data
import DiskCovering.N27.Lower.Residual.OwnerArcData
public import DiskCovering.N27.Lower.Residual.AttachmentInnerOrder
public import DiskCovering.N27.Lower.Classification.ActualNeighborAtlas
public import DiskCovering.N27.Lower.B15.Classification.FifteenOwnerEars
public import DiskCovering.N27.Lower.Classification.OwnerWindows

@[expose] public section

/-! The unique B15 outside label has one genuine shell root and exactly
one four- or five-face star.  The common owner window, exact actual-link
degrees, and the globally unique owner ear supply the complete finite
five-label gate.  In particular, attachment-to-block connectivity is a
conclusion, not an added hypothesis. -/
namespace DiskCovering.N27.Residual.AttachmentB15Star

open Classification UnitDiskVoronoi ActualFaceGeometry FiniteLinkOrder
open AttachmentB15Data
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R) (hB : C.owners.card=15)
variable (ha : C.outsideBlock.card=1)

include hB in
theorem ownerCount : C.ownerCycle.count=15 := C.ownerCycle_count.trans hB
abbrev owner (i : Fin 15) : Fin C.siteCount := FifteenOwnerEars.site C (ownerCount C hB) i
abbrev outside : Fin C.siteCount := AttachmentBoundary.outside C ha
def rootIndex : Fin C.actualBoundary.size := AttachmentBoundary.outsideRoot C ha
def rootSite : Fin C.siteCount := C.actualBoundary.vertex (rootIndex C ha)

theorem owner_mem (i : Fin 15) : owner C hB i∈C.owners :=
  FifteenOwnerEars.site_mem C (ownerCount C hB) i
theorem owner_injective : Function.Injective (owner C hB) :=
  FifteenOwnerEars.site_injective C (ownerCount C hB)
theorem root_nonowner : rootSite C ha∉C.owners :=
  TwoLayerBoundaryCount.mem_interiorSites.mp
    (C.block_subset_nonowners (Finset.mem_inter.mp (C.actualBoundary.vertex_mem _)).1)

def ear : Option (Fin 15) :=
  if h : ∃ e : Fin 15,FifteenOwnerEars.Ear C (ownerCount C hB) e then some h.choose else none

theorem ear_eq_some (i : Fin 15) :
    ear C hB=some i ↔ FifteenOwnerEars.Ear C (ownerCount C hB) i := by
  unfold ear
  split_ifs with h
  · constructor
    · intro he
      have hi := Option.some.inj he
      exact hi ▸ h.choose_spec
    · intro hi
      exact congrArg some (FifteenOwnerEars.ear_unique C (ownerCount C hB) h.choose_spec hi)
  · constructor
    · intro he;cases he
    · intro hi;exact False.elim (h ⟨i,hi⟩)

theorem ownerEdge_iff (a b : Fin 15) :
    ownerEdge (ear C hB) a b ↔ VoronoiAdjacent C.centers (owner C hB a) (owner C hB b) := by
  constructor
  · rintro ⟨hne,hnext|hprev|⟨e,he,hends⟩⟩
    · subst b
      exact FifteenOwnerEars.step_adjacent C (ownerCount C hB) a
    · subst a
      exact voronoiDualGraph_symmetric C.centers
        (FifteenOwnerEars.step_adjacent C (ownerCount C hB) b)
    · have he' := (ear_eq_some C hB e).mp he
      rcases hends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact he'
      · exact voronoiDualGraph_symmetric C.centers he'
  · intro hadj
    refine ⟨fun h => hadj.1 (congrArg (owner C hB) h),?_⟩
    rcases FifteenOwnerEars.owner_edge_cases C (ownerCount C hB) hadj with h|h|⟨e,he,hs⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨e,(ear_eq_some C hB e).mpr he,hs⟩)

def originalStart : Fin C.ownerCycle.count :=
  (C.owner_neighbor_common_window (by rw [hB];decide) (outside C ha)).choose

def start : Fin 15 := Fin.cast (ownerCount C hB) (originalStart C hB ha)

theorem window_covers (i : Fin 15)
    (hi : VoronoiAdjacent C.centers (outside C ha) (owner C hB i)) :
    ∃ j : Fin 4,AttachmentB15Data.owner (start C hB ha) j=i := by
  have h := (C.owner_neighbor_common_window (by rw [hB];decide) (outside C ha)).choose_spec
    (CompetitorGeometry.cycleIndex C (ownerCount C hB) i)
    (voronoiDualGraph_symmetric C.centers hi)
  apply AttachmentB15Data.window
  simpa only [FiniteCyclicWindow.forward,start,Fin.val_cast,originalStart,
    CompetitorGeometry.cycleIndex,ownerCount C hB,hB,show 15-12=3 by decide] using h

/-- Every block neighbor of the outside label is on the original shell.
The third vertex of an incident face must be an owner, since a second
block neighbor would place the outside label inside the block. -/
theorem block_neighbor_shell {v : Fin C.siteCount} (hv : v∈C.block)
    (hadj : VoronoiAdjacent C.centers (outside C ha) v) : v∈C.interfaceShell := by
  obtain ⟨f,hX,hvF⟩ := C.actualLink_edge_has_face _ _ hadj
  simp only [Classification.ActualFaceGeometry.Face.linkTriangle_vertices] at hX hvF
  obtain ⟨z,hz,hzX,hzv⟩ := face_exists_third_label f (outside C ha) v
  have hzO : z∈C.owners := by
    by_contra hzO
    rcases AttachmentBoundary.nonowner_cases C ha hzO with hzB|hzEq
    · have he : z=v := C.outside_neighbor_unique hzB hv
        (TwoLayerBoundaryCount.mem_interiorSites.mpr (AttachmentBoundary.outside_nonowner C ha))
        (AttachmentBoundary.outside_not_block C ha)
        (C.face_adjacency f hX hz hzX.symm) hadj
      exact hzv he
    · exact hzX hzEq
  refine Finset.mem_inter.mpr ⟨hv,?_⟩
  exact Finset.mem_filter.mpr ⟨C.block_subset_nonowners hv,z,hzO,
    C.face_adjacency f hvF hz hzv.symm⟩

def vertex (i : Fin 5) : Fin C.siteCount :=
  if hi : i.val<4 then owner C hB (AttachmentB15Data.owner (start C hB ha) ⟨i.val,hi⟩)
    else rootSite C ha

theorem vertex_slot (i : Fin 4) : vertex C hB ha (slot i)=
    owner C hB (AttachmentB15Data.owner (start C hB ha) i) := by
  unfold vertex
  rw [dite_eq_left (show (slot i).val < 4 from i.isLt)]
  exact congrArg (fun j : Fin 4 =>
    owner C hB (AttachmentB15Data.owner (start C hB ha) j)) (Fin.ext rfl)

theorem vertex_root : vertex C hB ha 4=rootSite C ha := by norm_num [vertex]

theorem vertex_injective : Function.Injective (vertex C hB ha) := by
  intro a b he
  by_cases ha' : a.val<4 <;> by_cases hb' : b.val<4
  · have howner := (owner_injective C hB) (by simpa only [vertex,dite_eq_left ha',dite_eq_left hb'] using he)
    have hi : (⟨a.val,ha'⟩ : Fin 4)=⟨b.val,hb'⟩ :=
      OwnerArcData.point_injective (by decide : 15≤18) (by decide : 3≤4)
        (by decide : 3<15) (start C hB ha) howner
    exact Fin.ext (congrArg (fun j : Fin 4 => j.val) hi)
  · have hmem : vertex C hB ha a∈C.owners := by
      rw [vertex,dite_eq_left ha'];exact owner_mem C hB _
    have hn : vertex C hB ha b∉C.owners := by
      rw [vertex,dite_eq_right hb'];exact root_nonowner C ha
    exact False.elim (hn (he ▸ hmem))
  · have hmem : vertex C hB ha b∈C.owners := by
      rw [vertex,dite_eq_left hb'];exact owner_mem C hB _
    have hn : vertex C hB ha a∉C.owners := by
      rw [vertex,dite_eq_right ha'];exact root_nonowner C ha
    exact False.elim (hn (he.symm ▸ hmem))
  · apply Fin.ext
    have := a.isLt
    have := b.isLt
    omega

theorem vertex_covers (v : Fin C.siteCount)
    (hv : VoronoiAdjacent C.centers (outside C ha) v) :
    ∃ a : Fin 5,vertex C hB ha a=v := by
  by_cases hvO : v∈C.owners
  · obtain ⟨i,rfl⟩ := FifteenOwnerEars.site_surjective C (ownerCount C hB) hvO
    obtain ⟨j,hj⟩ := window_covers C hB ha i hv
    exact ⟨slot j,by rw [vertex_slot,hj]⟩
  · rcases AttachmentBoundary.nonowner_cases C ha hvO with hvB|hvX
    · have hs := block_neighbor_shell C ha hvB hv
      change v ∈ C.block ∩ CentralBarrier.shellSites C.centers at hs
      rw [← C.actualBoundary.vertex_image] at hs
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hs
      have hjadj : VoronoiAdjacent C.centers (outside C ha) (C.actualBoundary.vertex j) := by
        rw [hj];exact hv
      have hr := AttachmentBoundary.outsideRoot_eq C ha j hjadj
      refine ⟨4, ?_⟩
      rw [vertex_root]
      change C.actualBoundary.vertex (AttachmentBoundary.outsideRoot C ha) = v
      rw [hr,hj]
    · exact False.elim (hv.1 hvX.symm)

def alive (i : Fin 5) : Bool := decide (VoronoiAdjacent C.centers (outside C ha) (vertex C hB ha i))
def rootEdge (i : Fin 4) : Bool := decide (VoronoiAdjacent C.centers
  (rootSite C ha) (owner C hB (AttachmentB15Data.owner (start C hB ha) i)))

theorem live_eq : live (alive C hB ha)=
    ActualNeighborAtlas.neighbors C (outside C ha) (vertex C hB ha) := by
  ext i
  simp only [live,alive,ActualNeighborAtlas.neighbors,Finset.mem_filter,
    Finset.mem_univ,true_and,decide_eq_true_eq]

theorem adjacent_iff (a b : Fin 5) :
    adjacent (start C hB ha) (ear C hB) (rootEdge C hB ha) a b ↔
      VoronoiAdjacent C.centers (vertex C hB ha a) (vertex C hB ha b) := by
  by_cases ha' : a.val<4 <;> by_cases hb' : b.val<4
  · simp only [adjacent,vertex,dite_eq_left ha',dite_eq_left hb']
    exact ownerEdge_iff C hB _ _
  · simp only [adjacent,vertex,dite_eq_left ha',dite_eq_right hb',rootEdge,decide_eq_true_eq]
    exact ⟨voronoiDualGraph_symmetric C.centers,voronoiDualGraph_symmetric C.centers⟩
  · simp only [adjacent,vertex,dite_eq_right ha',dite_eq_left hb',rootEdge,decide_eq_true_eq]
  · simp only [adjacent,vertex,dite_eq_right ha',dite_eq_right hb']
    exact ⟨False.elim,fun h => h.1 rfl⟩

theorem valid : Valid (start C hB ha) (ear C hB) (alive C hB ha) (rootEdge C hB ha) := by
  refine ⟨?_,?_,?_⟩
  · rw [live_eq]
    exact ActualNeighborAtlas.neighbors_card_ge_four C (outside C ha) (vertex C hB ha)
      (AttachmentBoundary.outside_nonowner C ha) (vertex_injective C hB ha) (vertex_covers C hB ha)
  · intro i hi he
    have hear := (ear_eq_some C hB _).mp he
    have hadj : VoronoiAdjacent C.centers (outside C ha)
        (owner C hB (AttachmentB15Data.owner (start C hB ha) i)) := by
      simpa only [alive,decide_eq_true_eq,vertex_slot] using hi
    exact FifteenOwnerEars.ear_middle_unused C (ownerCount C hB) _ hear (outside C ha)
      (AttachmentBoundary.outside_nonowner C ha) (voronoiDualGraph_symmetric C.centers hadj)
  · intro a ha'
    have hs : (live (alive C hB ha)).filter
        (adjacent (start C hB ha) (ear C hB) (rootEdge C hB ha) a)=
        ActualNeighborAtlas.linkNeighbors C (outside C ha) (vertex C hB ha) a := by
      ext b
      simp only [Finset.mem_filter,adjacent_iff,live_eq,ActualNeighborAtlas.linkNeighbors]
    rw [hs]
    apply ActualNeighborAtlas.linkNeighbors_card C (outside C ha) (vertex C hB ha)
      (AttachmentBoundary.outside_nonowner C ha) (vertex_injective C hB ha) (vertex_covers C hB ha)
    rwa [live_eq] at ha'

theorem star : Star (start C hB ha) (ear C hB) (alive C hB ha) (rootEdge C hB ha) :=
  AttachmentB15Data.complete _ _ _ _ (valid C hB ha)

include hB in
theorem root_adjacent : VoronoiAdjacent C.centers (outside C ha) (rootSite C ha) := by
  have h := (star C hB ha).1
  simpa only [alive,decide_eq_true_eq,vertex_root] using h

def chain : List (Fin 15) :=
  (chainSlots (alive C hB ha)).map (AttachmentB15Data.owner (start C hB ha))

theorem mem_chain (i : Fin 15) : i∈chain C hB ha ↔
    VoronoiAdjacent C.centers (outside C ha) (owner C hB i) := by
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have ha' : alive C hB ha (slot j)=true := (List.mem_filter.mp hj).2
    simpa only [alive,decide_eq_true_eq,vertex_slot] using ha'
  · intro hi
    obtain ⟨j,hj⟩ := window_covers C hB ha i hi
    apply List.mem_map.mpr
    refine ⟨j,?_,hj⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _,?_⟩
    change decide (VoronoiAdjacent C.centers (outside C ha) (vertex C hB ha (slot j)))=true
    rw [vertex_slot,hj]
    exact decide_eq_true hi

theorem chain_length : (chain C hB ha).length=3 ∨ (chain C hB ha).length=4 := by
  simpa only [chain,List.length_map] using (star C hB ha).2.1

theorem chain_interval : ∃ lo hi : Fin 4,lo<hi ∧ ∀ i : Fin 4,
    alive C hB ha (slot i)=true ↔
      lo≤ i ∧ i≤hi ∧ ear C hB≠some (AttachmentB15Data.owner (start C hB ha) i) :=
  (star C hB ha).2.2.1

/-- Complete actual owner-neighbor set, in one original cyclic interval
with precisely the same globally possible ear removed. -/
theorem owner_neighbors_interval : ∃ lo hi : Fin 4,lo<hi ∧ ∀ a : Fin 15,
    VoronoiAdjacent C.centers (outside C ha) (owner C hB a) ↔
      ∃ j : Fin 4,lo≤j ∧ j≤hi ∧
        ear C hB≠some a ∧ AttachmentB15Data.owner (start C hB ha) j=a := by
  obtain ⟨lo,hi,hlo,hs⟩ := chain_interval C hB ha
  refine ⟨lo,hi,hlo,?_⟩
  intro a
  rw [← mem_chain C hB ha]
  constructor
  · intro hm
    obtain ⟨j,hj,hja⟩ := List.mem_map.mp hm
    have h := (hs j).mp (List.mem_filter.mp hj).2
    exact ⟨j,h.1,h.2.1,by simpa only [hja] using h.2.2,hja⟩
  · rintro ⟨j,hlo,hhi,he,hja⟩
    apply List.mem_map.mpr
    refine ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,hja⟩
    exact (hs j).mpr ⟨hlo,hhi,by simpa only [hja] using he⟩

theorem fan_face (a b : Fin 5)
    (ha' : a∈live (alive C hB ha)) (hb' : b∈live (alive C hB ha))
    (hp : s(a,b)∈(cyclePairs (boundarySlots (alive C hB ha))).map (fun p => s(p.1,p.2))) :
    ∃ f : C.Face,f.val={outside C ha,vertex C hB ha a,vertex C hB ha b} := by
  have facts := star C hB ha
  unfold AttachmentB15Data.Star at facts
  have link := (facts.2.2.2.1 a b ha' hb').mpr hp
  have hab := (adjacent_iff C hB ha a b).mp link
  have hxa : VoronoiAdjacent C.centers (outside C ha) (vertex C hB ha a) :=
    of_decide_eq_true (Finset.mem_filter.mp ha').2
  have hxb : VoronoiAdjacent C.centers (outside C ha) (vertex C hB ha b) :=
    of_decide_eq_true (Finset.mem_filter.mp hb').2
  exact C.clique_has_actual_face hxa hab (voronoiDualGraph_symmetric C.centers hxb)

/-- Complete original-neighbor list.  The same outside label and same
shell root occur in every face of this local star. -/
theorem neighbors_exact :
    InteriorVoronoiDegree.neighbors C.centers (outside C ha)=
      ((boundarySlots (alive C hB ha)).toFinset.image (vertex C hB ha)) := by
  rw [← ActualNeighborAtlas.neighbors_image C (outside C ha) (vertex C hB ha) (vertex_covers C hB ha),← live_eq]
  congr 1
  ext a
  simpa only [List.mem_toFinset] using ((star C hB ha).2.2.2.2.2 a).symm


end
end DiskCovering.N27.Residual.AttachmentB15Star
