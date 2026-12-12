module

public import DiskCovering.N27.Lower.B15.Elimination.AttachmentData
import DiskCovering.N27.Lower.Residual.OwnerArcData
public import DiskCovering.N27.Lower.Residual.AttachmentInnerOrder
public import DiskCovering.N27.Lower.Classification.Bundle02
public import DiskCovering.N27.Lower.B15.OwnerEars
public import DiskCovering.N27.Lower.Classification.OwnerWindows
public import DiskCovering.N27.Lower.B15.Elimination.SupportChecks.Part00
public import DiskCovering.N27.Lower.B15.Elimination.SupportChecks.Part01
public import DiskCovering.N27.Lower.B15.Elimination.TenSupportCensus
public import DiskCovering.N27.Lower.Residual.SupportTableCodec
public import DiskCovering.N27.Lower.Residual.AttachmentDiagram
public import DiskCovering.N27.Lower.B15.Elimination.Bundle01

@[expose] public section

section
/-! The unique B15 outside label has one genuine shell root and exactly
one four- or five-face star.  The common owner window, exact actual-link
degrees, and the globally unique owner ear supply the complete finite
five-label gate.  In particular, attachment-to-block connectivity is a
conclusion, not an added hypothesis. -/
namespace DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Star
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder
open DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Data
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R) (hB : C.owners.card=15)
variable (ha : C.outsideBlock.card=1)

include hB in
theorem ownerCount : C.ownerCycle.count=15 := C.ownerCycle_count.trans hB
abbrev owner (i : Fin 15) : Fin C.siteCount := Classification.FifteenOwnerEars.site C (ownerCount C hB) i
abbrev outside : Fin C.siteCount := DiskCovering.N27.Lower.Residual.AttachmentBoundary.outside C ha
def rootIndex : Fin C.actualBoundary.size := DiskCovering.N27.Lower.Residual.AttachmentBoundary.outsideRoot C ha
def rootSite : Fin C.siteCount := C.actualBoundary.vertex (rootIndex C ha)

theorem owner_mem (i : Fin 15) : owner C hB i∈C.owners :=
  Classification.FifteenOwnerEars.site_mem C (ownerCount C hB) i
theorem owner_injective : Function.Injective (owner C hB) :=
  Classification.FifteenOwnerEars.site_injective C (ownerCount C hB)
theorem root_nonowner : rootSite C ha∉C.owners :=
  DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp
    (C.block_subset_nonowners (Finset.mem_inter.mp (C.actualBoundary.vertex_mem _)).1)

def ear : Option (Fin 15) :=
  if h : ∃ e : Fin 15,Classification.FifteenOwnerEars.Ear C (ownerCount C hB) e then some h.choose else none

theorem ear_eq_some (i : Fin 15) :
    ear C hB=some i ↔ Classification.FifteenOwnerEars.Ear C (ownerCount C hB) i := by
  unfold ear
  split_ifs with h
  · constructor
    · intro he
      have hi := Option.some.inj he
      exact hi ▸ h.choose_spec
    · intro hi
      exact congrArg some (Classification.FifteenOwnerEars.ear_unique C (ownerCount C hB) h.choose_spec hi)
  · constructor
    · intro he;cases he
    · intro hi;exact False.elim (h ⟨i,hi⟩)

theorem ownerEdge_iff (a b : Fin 15) :
    ownerEdge (ear C hB) a b ↔ VoronoiAdjacent C.centers (owner C hB a) (owner C hB b) := by
  constructor
  · rintro ⟨hne,hnext|hprev|⟨e,he,hends⟩⟩
    · subst b
      exact Classification.FifteenOwnerEars.step_adjacent C (ownerCount C hB) a
    · subst a
      exact voronoiDualGraph_symmetric C.centers
        (Classification.FifteenOwnerEars.step_adjacent C (ownerCount C hB) b)
    · have he' := (ear_eq_some C hB e).mp he
      rcases hends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact he'
      · exact voronoiDualGraph_symmetric C.centers he'
  · intro hadj
    refine ⟨fun h => hadj.1 (congrArg (owner C hB) h),?_⟩
    rcases Classification.FifteenOwnerEars.owner_edge_cases C (ownerCount C hB) hadj with h|h|⟨e,he,hs⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨e,(ear_eq_some C hB e).mpr he,hs⟩)

def originalStart : Fin C.ownerCycle.count :=
  (C.owner_neighbor_common_window (by rw [hB];decide) (outside C ha)).choose

def start : Fin 15 := Fin.cast (ownerCount C hB) (originalStart C hB ha)

theorem window_covers (i : Fin 15)
    (hi : VoronoiAdjacent C.centers (outside C ha) (owner C hB i)) :
    ∃ j : Fin 4,DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Data.owner (start C hB ha) j=i := by
  have h := (C.owner_neighbor_common_window (by rw [hB];decide) (outside C ha)).choose_spec
    (DiskCovering.N27.Lower.Residual.CompetitorGeometry.cycleIndex C (ownerCount C hB) i)
    (voronoiDualGraph_symmetric C.centers hi)
  apply DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Data.window
  simpa only [DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward,start,Fin.val_cast,originalStart,
    DiskCovering.N27.Lower.Residual.CompetitorGeometry.cycleIndex,ownerCount C hB,hB,show 15-12=3 by decide] using h

/-- Every block neighbor of the outside label is on the original shell.
The third vertex of an incident face must be an owner, since a second
block neighbor would place the outside label inside the block. -/
theorem block_neighbor_shell {v : Fin C.siteCount} (hv : v∈C.block)
    (hadj : VoronoiAdjacent C.centers (outside C ha) v) : v∈C.interfaceShell := by
  obtain ⟨f,hX,hvF⟩ := C.actualLink_edge_has_face _ _ hadj
  simp only [DiskCovering.N27.Lower.Classification.ActualFaceGeometry.Face.linkTriangle_vertices] at hX hvF
  obtain ⟨z,hz,hzX,hzv⟩ := face_exists_third_label f (outside C ha) v
  have hzO : z∈C.owners := by
    by_contra hzO
    rcases DiskCovering.N27.Lower.Residual.AttachmentBoundary.nonowner_cases C ha hzO with hzB|hzEq
    · have he : z=v := C.outside_neighbor_unique hzB hv
        (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (DiskCovering.N27.Lower.Residual.AttachmentBoundary.outside_nonowner C ha))
        (DiskCovering.N27.Lower.Residual.AttachmentBoundary.outside_not_block C ha)
        (C.face_adjacency f hX hz hzX.symm) hadj
      exact hzv he
    · exact hzX hzEq
  refine Finset.mem_inter.mpr ⟨hv,?_⟩
  exact Finset.mem_filter.mpr ⟨C.block_subset_nonowners hv,z,hzO,
    C.face_adjacency f hvF hz hzv.symm⟩

def vertex (i : Fin 5) : Fin C.siteCount :=
  if hi : i.val<4 then owner C hB (DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Data.owner (start C hB ha) ⟨i.val,hi⟩)
    else rootSite C ha

theorem vertex_slot (i : Fin 4) : vertex C hB ha (slot i)=
    owner C hB (DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Data.owner (start C hB ha) i) := by
  unfold vertex
  rw [dite_eq_left (show (slot i).val < 4 from i.isLt)]
  exact congrArg (fun j : Fin 4 =>
    owner C hB (DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Data.owner (start C hB ha) j)) (Fin.ext rfl)

theorem vertex_root : vertex C hB ha 4=rootSite C ha := by norm_num [vertex]

theorem vertex_injective : Function.Injective (vertex C hB ha) := by
  intro a b he
  by_cases ha' : a.val<4 <;> by_cases hb' : b.val<4
  · have howner := (owner_injective C hB) (by simpa only [vertex,dite_eq_left ha',dite_eq_left hb'] using he)
    have hi : (⟨a.val,ha'⟩ : Fin 4)=⟨b.val,hb'⟩ :=
      DiskCovering.N27.Lower.Residual.OwnerArcData.point_injective (by decide : 15≤18) (by decide : 3≤4)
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
  · obtain ⟨i,rfl⟩ := Classification.FifteenOwnerEars.site_surjective C (ownerCount C hB) hvO
    obtain ⟨j,hj⟩ := window_covers C hB ha i hv
    exact ⟨slot j,by rw [vertex_slot,hj]⟩
  · rcases DiskCovering.N27.Lower.Residual.AttachmentBoundary.nonowner_cases C ha hvO with hvB|hvX
    · have hs := block_neighbor_shell C ha hvB hv
      change v ∈ C.block ∩ DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites C.centers at hs
      rw [← C.actualBoundary.vertex_image] at hs
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hs
      have hjadj : VoronoiAdjacent C.centers (outside C ha) (C.actualBoundary.vertex j) := by
        rw [hj];exact hv
      have hr := DiskCovering.N27.Lower.Residual.AttachmentBoundary.outsideRoot_eq C ha j hjadj
      refine ⟨4, ?_⟩
      rw [vertex_root]
      change C.actualBoundary.vertex (DiskCovering.N27.Lower.Residual.AttachmentBoundary.outsideRoot C ha) = v
      rw [hr,hj]
    · exact False.elim (hv.1 hvX.symm)

def alive (i : Fin 5) : Bool := decide (VoronoiAdjacent C.centers (outside C ha) (vertex C hB ha i))
def rootEdge (i : Fin 4) : Bool := decide (VoronoiAdjacent C.centers
  (rootSite C ha) (owner C hB (DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Data.owner (start C hB ha) i)))

theorem live_eq : live (alive C hB ha)=
    DiskCovering.N27.Lower.Classification.ActualNeighborAtlas.neighbors C (outside C ha) (vertex C hB ha) := by
  ext i
  simp only [live,alive,DiskCovering.N27.Lower.Classification.ActualNeighborAtlas.neighbors,Finset.mem_filter,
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
    exact DiskCovering.N27.Lower.Classification.ActualNeighborAtlas.neighbors_card_ge_four C (outside C ha) (vertex C hB ha)
      (DiskCovering.N27.Lower.Residual.AttachmentBoundary.outside_nonowner C ha) (vertex_injective C hB ha) (vertex_covers C hB ha)
  · intro i hi he
    have hear := (ear_eq_some C hB _).mp he
    have hadj : VoronoiAdjacent C.centers (outside C ha)
        (owner C hB (DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Data.owner (start C hB ha) i)) := by
      simpa only [alive,decide_eq_true_eq,vertex_slot] using hi
    exact Classification.FifteenOwnerEars.ear_middle_unused C (ownerCount C hB) _ hear (outside C ha)
      (DiskCovering.N27.Lower.Residual.AttachmentBoundary.outside_nonowner C ha) (voronoiDualGraph_symmetric C.centers hadj)
  · intro a ha'
    have hs : (live (alive C hB ha)).filter
        (adjacent (start C hB ha) (ear C hB) (rootEdge C hB ha) a)=
        DiskCovering.N27.Lower.Classification.ActualNeighborAtlas.linkNeighbors C (outside C ha) (vertex C hB ha) a := by
      ext b
      simp only [Finset.mem_filter,adjacent_iff,live_eq,DiskCovering.N27.Lower.Classification.ActualNeighborAtlas.linkNeighbors]
    rw [hs]
    apply DiskCovering.N27.Lower.Classification.ActualNeighborAtlas.linkNeighbors_card C (outside C ha) (vertex C hB ha)
      (DiskCovering.N27.Lower.Residual.AttachmentBoundary.outside_nonowner C ha) (vertex_injective C hB ha) (vertex_covers C hB ha)
    rwa [live_eq] at ha'

theorem star : Star (start C hB ha) (ear C hB) (alive C hB ha) (rootEdge C hB ha) :=
  DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Data.complete _ _ _ _ (valid C hB ha)

include hB in
theorem root_adjacent : VoronoiAdjacent C.centers (outside C ha) (rootSite C ha) := by
  have h := (star C hB ha).1
  simpa only [alive,decide_eq_true_eq,vertex_root] using h

def chain : List (Fin 15) :=
  (chainSlots (alive C hB ha)).map (DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Data.owner (start C hB ha))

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
      lo≤ i ∧ i≤hi ∧ ear C hB≠some (DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Data.owner (start C hB ha) i) :=
  (star C hB ha).2.2.1

/-- Complete actual owner-neighbor set, in one original cyclic interval
with precisely the same globally possible ear removed. -/
theorem owner_neighbors_interval : ∃ lo hi : Fin 4,lo<hi ∧ ∀ a : Fin 15,
    VoronoiAdjacent C.centers (outside C ha) (owner C hB a) ↔
      ∃ j : Fin 4,lo≤j ∧ j≤hi ∧
        ear C hB≠some a ∧ DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Data.owner (start C hB ha) j=a := by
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
  unfold DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Data.Star at facts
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
    DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers (outside C ha)=
      ((boundarySlots (alive C hB ha)).toFinset.image (vertex C hB ha)) := by
  rw [← DiskCovering.N27.Lower.Classification.ActualNeighborAtlas.neighbors_image C (outside C ha) (vertex C hB ha) (vertex_covers C hB ha),← live_eq]
  congr 1
  ext a
  simpa only [List.mem_toFinset] using ((star C hB ha).2.2.2.2.2 a).symm


end
end DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Star
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus

theorem all_blocks : ∀ i : Fin 49,table.blockCheck i=true := by
  intro i
  fin_cases i
  · exact SupportChecks.Residual.B15SupportChecks.Block000.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block001.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block002.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block003.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block004.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block005.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block006.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block007.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block008.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block009.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block010.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block011.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block012.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block013.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block014.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block015.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block016.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block017.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block018.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block019.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block020.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block021.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block022.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block023.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block024.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block025.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block026.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block027.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block028.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block029.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block030.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block031.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block032.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block033.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block034.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block035.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block036.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block037.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block038.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block039.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block040.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block041.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block042.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block043.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block044.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block045.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block046.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block047.checked
  · exact SupportChecks.Residual.B15SupportChecks.Block048.checked

end DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenSupportCensus.Compact
open DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec

def decode (text : String) : Option Table := do
  let (codes,orbits) ← parseCompressed DiskCovering.N27.Lower.Residual.SupportTableCodec.keyDocument text
  let table : Table := ⟨codes,orbits⟩
  if table.formatCheck then some table else none

end DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenSupportCensus.Compact
end

section
/-! Complete B15 single-attachment outer-face provider.  The local
actual-link classification proves the one outside label has a genuine
shell root; this supplies mixed connectivity and removes that hypothesis
from the public arbitrary-frame collar theorem. -/
namespace DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Star

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open scoped Classical
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (hB : C.owners.card=15)
variable (ha : C.outsideBlock.card=1)

include hB ha in
theorem mixed_connected : (DiskCovering.N27.Lower.Residual.MixedIncidence.system C).graph.Connected := by
  apply DiskCovering.N27.Lower.Residual.AttachmentBoundary.system_connected_of_attachment_neighbor C ha
  exact ⟨rootSite C ha,(Finset.mem_inter.mp (C.actualBoundary.vertex_mem _)).1,
    root_adjacent C hB ha⟩

include hB ha in
theorem active_eq_global : DiskCovering.N27.Lower.Residual.AttachmentBoundary.active C=DiskCovering.N27.Lower.Residual.MixedIncidence.active C :=
  DiskCovering.N27.Lower.Residual.AttachmentBoundary.active_eq_global C (mixed_connected C hB ha)

end
end DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Star

namespace DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Outer

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} {k : ℕ} {C : ActualCompetitor R} {u : Fin k → Fin 15}
variable (D : ActualBoundaryDiagram C u)
variable (ha : C.outsideBlock.card=1) (hused : 6≤(Finset.univ.image u).card)

section
include ha hused

theorem outer_face (color : Fin (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet D).card → Fin k)
    (hc : collarBoundaryCheck (DiskCovering.N27.Lower.Residual.ActiveDiagram.support D) color=true)
    (i : Fin (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet D).card) :
    ∃ f : C.Face,
      f.val={D.owner (DiskCovering.N27.Lower.Residual.ActiveDiagram.embed D i),
        D.owner (DiskCovering.N27.Lower.Residual.ActiveDiagram.embed D (finRotate (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet D).card i)),
        D.shell (color i)} ∨
      (f.val={D.owner (DiskCovering.N27.Lower.Residual.ActiveDiagram.embed D i),
        D.owner (DiskCovering.N27.Lower.Residual.ActiveDiagram.embed D (finRotate (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet D).card i)),
        DiskCovering.N27.Lower.Residual.AttachmentBoundary.outside C ha} ∧ color i=DiskCovering.N27.Lower.Residual.AttachmentDiagram.root D ha) :=
  DiskCovering.N27.Lower.Residual.AttachmentDiagram.outer_face D (DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Star.mixed_connected C D.owner_count ha)
    (by decide : 15≤17) hused ha color hc i

end

theorem root_adjacent : VoronoiAdjacent C.centers (DiskCovering.N27.Lower.Residual.AttachmentBoundary.outside C ha)
    (D.shell (DiskCovering.N27.Lower.Residual.AttachmentDiagram.root D ha)) := by
  rw [DiskCovering.N27.Lower.Residual.NoChordDiagram.shell_binding,DiskCovering.N27.Lower.Residual.AttachmentDiagram.root,Equiv.apply_symm_apply]
  exact DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Star.root_adjacent C D.owner_count ha

include ha hused

/-- A literal OOX face on an active-owner edge forces its collapsed
color to be the one shell root.  This is the bridge used to locate the
complete X star inside one finite gap-chain state. -/
theorem color_of_attachment_face (color : Fin (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet D).card → Fin k)
    (hc : collarBoundaryCheck (DiskCovering.N27.Lower.Residual.ActiveDiagram.support D) color=true)
    (i : Fin (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet D).card) (f : C.Face)
    (hf : f.val={D.owner (DiskCovering.N27.Lower.Residual.ActiveDiagram.embed D i),
      D.owner (DiskCovering.N27.Lower.Residual.ActiveDiagram.embed D (finRotate (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet D).card i)),
      DiskCovering.N27.Lower.Residual.AttachmentBoundary.outside C ha}) : color i=DiskCovering.N27.Lower.Residual.AttachmentDiagram.root D ha := by
  obtain ⟨g,hg⟩ := outer_face D ha hused color hc i
  rcases hg with hS|⟨hX,hroot⟩
  · let a := DiskCovering.N27.Lower.Residual.ActiveDiagram.embed D i
    let b := DiskCovering.N27.Lower.Residual.ActiveDiagram.embed D (finRotate (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet D).card i)
    let u := (DiskCovering.N27.Lower.Residual.NoChordDiagram.ownerRing D).vertex a
    let v := (DiskCovering.N27.Lower.Residual.NoChordDiagram.ownerRing D).vertex b
    have hu : C.ownerCycle.owner u=D.owner a := (DiskCovering.N27.Lower.Residual.NoChordDiagram.owner_binding D a).symm
    have hv : C.ownerCycle.owner v=D.owner b := (DiskCovering.N27.Lower.Residual.NoChordDiagram.owner_binding D b).symm
    have huv : u≠v := by
      intro he
      have hi := (DiskCovering.N27.Lower.Residual.ActiveDiagram.embed D).injective ((DiskCovering.N27.Lower.Residual.NoChordDiagram.ownerRing D).vertex.injective he)
      exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := DiskCovering.N27.Lower.Residual.ActiveDiagram.active_ge_six D hused;omega) i hi.symm
    have hfa : D.owner a∈f.val := by rw [hf];simp [a]
    have hfb : D.owner b∈f.val := by rw [hf];simp [b]
    have hfX : DiskCovering.N27.Lower.Residual.AttachmentBoundary.outside C ha∈f.val := by rw [hf];simp
    have hga : D.owner a∈g.val := by rw [hS];simp [a]
    have hgb : D.owner b∈g.val := by rw [hS];simp [b]
    have hgS : D.shell (color i)∈g.val := by rw [hS];simp
    have hSblock : D.shell (color i)∈C.block := (Finset.mem_inter.mp (D.shell_mem _)).1
    have hSnon : D.shell (color i)∉C.owners :=
      DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (C.block_subset_nonowners hSblock)
    let F : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C := ⟨f,
      ⟨D.owner a,Finset.mem_inter.mpr ⟨hfa,D.owner_mem a⟩⟩,
      ⟨DiskCovering.N27.Lower.Residual.AttachmentBoundary.outside C ha,Finset.mem_sdiff.mpr
        ⟨hfX,DiskCovering.N27.Lower.Residual.AttachmentBoundary.outside_nonowner C ha⟩⟩⟩
    let G : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C := ⟨g,
      ⟨D.owner a,Finset.mem_inter.mpr ⟨hga,D.owner_mem a⟩⟩,
      ⟨D.shell (color i),Finset.mem_sdiff.mpr ⟨hgS,hSnon⟩⟩⟩
    have he := DiskCovering.N27.Lower.Residual.AttachmentBoundary.whole_owner_pair_unique C ha
      (DiskCovering.N27.Lower.Residual.ActiveDiagram.original_owner_bound D (by decide : 15≤17))
      (DiskCovering.N27.Lower.Residual.ActiveDiagram.original_support_bound D hused)
      (DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Star.mixed_connected C D.owner_count ha) u v huv F G
      (hu.symm ▸ hfa) (hv.symm ▸ hfb) (hu.symm ▸ hga) (hv.symm ▸ hgb)
    have hfg : f=g := congrArg Subtype.val he
    rw [hfg,hS] at hfX
    simp only [Finset.mem_insert,Finset.mem_singleton] at hfX
    rcases hfX with h|h|h
    · exact False.elim (DiskCovering.N27.Lower.Residual.AttachmentBoundary.outside_nonowner C ha (h.symm ▸ D.owner_mem _))
    · exact False.elim (DiskCovering.N27.Lower.Residual.AttachmentBoundary.outside_nonowner C ha (h.symm ▸ D.owner_mem _))
    · exact False.elim (DiskCovering.N27.Lower.Residual.AttachmentBoundary.outside_not_block C ha (h.symm ▸ hSblock))
  · exact hroot



end
end DiskCovering.N27.Lower.B15.Elimination.Residual.AttachmentB15Outer
end

section
/-!
Actual B15,k9 classification to the fifteen retained support words.

The actual input is only the strict competitor and its two cardinalities.
It supplies short paths, at least eight distinct physical supporters, and
the proved six-owner gap obstruction. Every possible encoded support is
then checked against a shared-center source map or a retained word.
The resulting two dihedral maps are part of the output and are carried to
the central-graph continuation; no normalized owner label is silently
identified with the original label.
-/
namespace DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportClassification

open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus
noncomputable section

theorem Case.sound {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=15) (hk : C.interfaceShell.card=9) (c : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Case)
    (h : c.check (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk)=true) :
    ∃ i : Fin 15,∃ r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data,
      Relabels r (DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportTargets.support i) (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk) := by
  cases c with
  | gap => simp only [B15SupportCensus.Case.check,Bool.false_eq_true] at h
  | source id r center image =>
      let actual := DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.realization C hB hk
      let mapping := sourceMap center image
      have checked : mapping.check
          ((DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk)).reframe (frame r))
          (Ordinary.Residual.B15Ordinary.allData id)=true := h
      let I := (actual.reframe (frame r)).incidence mapping (Ordinary.Residual.B15Ordinary.allData id) checked
      exact False.elim (DiskCovering.N27.Lower.B15.Elimination.Residual.OrdinaryActual.excluded C (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerCount C hB)
        id (frame r) (frame_valid r) I)
  | survivor id r =>
      refine ⟨id,r,?_⟩
      exact of_decide_eq_true h

theorem rotate_shell (j : Fin 9) : finRotate 9 j=nextShell j := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  rfl

/-- Every actual nine-shell B15 competitor has one of the fifteen original
support words, with an explicit global owner/shell relabeling. -/
theorem actual_survivor {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card=15) (hk : C.interfaceShell.card=9) :
    ∃ i : Fin 15,∃ r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data,
      Relabels r (DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportTargets.support i) (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk) := by
  let u := DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk
  have hraw := DiskCovering.N27.Lower.Classification.BoundaryLabels.fifteen_nine_raw_conditions C hB hk
  have hu : Valid u := by
    refine ⟨DiskCovering.N27.Lower.Classification.SupportAccounting.nine_fifteen_used_ge_eight u
      (DiskCovering.N27.Lower.Classification.BoundaryLabels.paid_bound C hB hk),?_,?_⟩
    · intro j
      simpa only [rotate_shell] using hraw.2.2.1 j
    · intro j
      simpa only [rotate_shell] using hraw.2.2.2 j
  have hhit : DiskCovering.N27.Lower.Classification.SupportGap.HitsEverySix u := DiskCovering.N27.Lower.Classification.SupportGap.boundary_hits_every_six C hB hk
  let base := u 0
  let v := normalize base u
  have hv : Valid v := normalize_valid base u hu
  have hvhit : DiskCovering.N27.Lower.Classification.SupportGap.HitsEverySix v := normalize_hits base u hhit
  have hvzero : v 0=0 := unshift_zero (u 0)
  obtain ⟨code,hcode⟩ := exists_code v hv hvzero
  have htarget : supportCode base code=u := by
    rw [supportCode,support_rebase]
    change (fun j => DiskCovering.N27.Lower.Classification.SupportGap.shift base (supportCode 0 code j))=u
    rw [hcode]
    funext j
    exact DiskCovering.N27.Lower.Classification.SupportGap.shift_unshift base (u j)
  have checked := table.complete all_blocks code
    (by simpa only [hcode] using hv) (by simpa only [hcode] using hvhit) base
  rw [htarget] at checked
  exact Case.sound C hB hk (table.entry code base) checked

end
end DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportClassification
end
