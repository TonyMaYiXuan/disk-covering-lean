module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame

@[expose] public section

/-! The original first-parent raw graph on one common physical map.
The graph is the union of the original owner cycle, the selected original
outer faces and one complete original 6435-key central graph. Every edge
is actual, and every NONOWNER neighborhood is the entire actual one.
Consequently the original degree and adjacent-four-four filters are
sound on this graph, not merely on a thinned necessary subnet.

The final actual_entry does not assume frontier membership or source
coverage. The finite path/source dispatch into the saved 6884 records is
a separate obligation; no unchecked table is declared complete here. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstActualNetwork

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi
open DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport DiskCovering.N27.Lower.Residual.SourcePathDomain
open DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstPhysicalFrame
set_option maxHeartbeats 0

def ownerEdge (a b : Fin 27) : Bool :=
  Fin.addCases (fun i : Fin 16 =>
    Fin.addCases (fun j : Fin 16 => decide (j=SourcePathDomain.Cyclic.next i ∨ i=SourcePathDomain.Cyclic.next j))
      (fun _ : Fin 11 => false) b) (fun _ : Fin 11 => false) a

def coreEdge (core : Fin 6435) (a b : Fin 27) : Bool :=
  Fin.addCases (fun _ : Fin 16 => false)
    (fun i : Fin 11 => Fin.addCases (fun _ : Fin 16 => false)
      (fun j : Fin 11 => (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData.entries core).graph.adj i j) b) a

def faceEdge (F : Finset (Finset (Fin 27))) (a b : Fin 27) : Bool :=
  decide (a≠b) && F.checkAny (fun f => decide (a ∈ f ∧ b ∈ f))

theorem faceEdge_iff (F : Finset (Finset (Fin 27))) (a b : Fin 27) :
    faceEdge F a b=true ↔ a≠b ∧ ∃ f ∈ F, a ∈ f ∧ b ∈ f := by
  simp only [faceEdge,Bool.and_eq_true,decide_eq_true_eq,Finset.checkAny_eq_true]

def graph (core : Fin 6435) (F : Finset (Finset (Fin 27))) : Target 16 27 where
  owner := ownerLabel
  edge := fun a b => ownerEdge a b || faceEdge F a b || coreEdge core a b

def neighbors (core : Fin 6435) (F : Finset (Finset (Fin 27))) (a : Fin 27) : Finset (Fin 27) :=
  Finset.univ.filter fun b => (graph core F).edge a b=true

/-- The original full-nonowner degree rejection, as a finite predicate. -/
def degreeCheck (core : Fin 6435) (F : Finset (Finset (Fin 27))) : Bool := decide
  ((∀ a : Fin 11, 4 ≤ (neighbors core F (innerLabel a)).card) ∧
    (∀ a b : Fin 11, (graph core F).edge (innerLabel a) (innerLabel b)=true →
      (neighbors core F (innerLabel a)).card=4 →
      (neighbors core F (innerLabel b)).card=4 → False))

@[simp] theorem coreEdge_inner (core : Fin 6435) (a b : Fin 11) :
    coreEdge core (innerLabel a) (innerLabel b)=(DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData.entries core).graph.adj a b := by
  simp only [coreEdge,innerLabel,Fin.addCases_right]

@[simp] theorem coreEdge_owner_left (core : Fin 6435) (a : Fin 16) (b : Fin 27) :
    coreEdge core (ownerLabel a) b=false := by
  simp only [coreEdge,ownerLabel,Fin.addCases_left]

@[simp] theorem coreEdge_owner_right (core : Fin 6435) (a : Fin 11) (b : Fin 16) :
    coreEdge core (innerLabel a) (ownerLabel b)=false := by
  simp only [coreEdge,innerLabel,ownerLabel,Fin.addCases_right,Fin.addCases_left]

@[simp] theorem ownerEdge_inner (a : Fin 11) (b : Fin 27) :
    ownerEdge (innerLabel a) b=false := by
  simp only [ownerEdge,innerLabel,Fin.addCases_right]

def ownerStepCheck : Bool := decide
  (∀ (base : Fin 16) (reverse : Bool) (i : Fin 16),
    DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base reverse (SourcePathDomain.Cyclic.next i)=SourcePathDomain.Cyclic.next (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base reverse i) ∨
      DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base reverse i=SourcePathDomain.Cyclic.next (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner base reverse (SourcePathDomain.Cyclic.next i)))

theorem owner_step_checked : ownerStepCheck=true := by decide +kernel

noncomputable section
open scoped Classical
variable {R : ℝ} {C : ActualCompetitor R} (P : DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalParent.Data C)
  (h : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.first) (flip : Bool)
local instance : NeZero C.ownerCycle.count := ⟨Nat.ne_of_gt C.ownerCycle.count_pos⟩

private theorem physical_owner_cast (i : Fin 16) :
    physical P flip (ownerLabel i) =
      DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C (owner_count P h)
        (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner (Fin.cast (owner_count P h) P.A.base) P.A.reverse i) := by
  rw [physical_owner P h]
  change C.ownerCycle.owner
      (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner P.A.base P.A.reverse (Fin.cast (owner_count P h).symm i)) = _
  rw [DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.owner_cast (owner_count P h)]
  rfl

include h in
private theorem physical_owner_next (i : Fin 16) :
    VoronoiAdjacent C.centers (physical P flip (ownerLabel i))
      (physical P flip (ownerLabel (SourcePathDomain.Cyclic.next i))) := by
  rw [physical_owner_cast P h,physical_owner_cast P h]
  have hn (j : Fin 16) : VoronoiAdjacent C.centers
      (DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C (owner_count P h) j)
      (DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C (owner_count P h) (SourcePathDomain.Cyclic.next j)) := by
    have hh := Classification.OwnerBoundaryCoefficients.owner_step_adjacent C
      (DiskCovering.N27.Lower.Residual.CompetitorGeometry.cycleIndex C (owner_count P h) j)
    simpa only [DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner,DiskCovering.N27.Lower.Residual.CompetitorGeometry.cycleIndex_next] using hh
  rcases (of_decide_eq_true owner_step_checked)
      (Fin.cast (owner_count P h) P.A.base) P.A.reverse i with he | he
  · rw [he]
    exact hn _
  · rw [he]
    exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).adj_comm _ _ |>.mpr (hn _)

include h in
theorem ownerEdge_sound {a b : Fin 27} (hab : ownerEdge a b=true) :
    VoronoiAdjacent C.centers (physical P flip a) (physical P flip b) := by
  revert hab
  refine Fin.addCases (m := 16) (n := 11) ?_ ?_ a
  · intro i hab
    revert hab
    refine Fin.addCases (m := 16) (n := 11) ?_ ?_ b
    · intro j hab
      have hh : j=SourcePathDomain.Cyclic.next i ∨ i=SourcePathDomain.Cyclic.next j := by
        simpa only [ownerEdge,Fin.addCases_left,decide_eq_true_eq] using hab
      rcases hh with rfl | rfl
      · exact physical_owner_next P h flip i
      · exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).adj_comm _ _ |>.mpr
          (physical_owner_next P h flip j)
    · intro j hab
      simp only [ownerEdge,Fin.addCases_left,Fin.addCases_right,Bool.false_eq_true] at hab
  · intro i hab
    simp only [ownerEdge,Fin.addCases_right,Bool.false_eq_true] at hab

variable (core : Fin 6435) (F : Finset (Finset (Fin 27)))
  (hcore : ∀ a b : Fin 11, (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData.entries core).graph.adj a b=true ↔
    VoronoiAdjacent C.centers (physical P flip (innerLabel a)) (physical P flip (innerLabel b)))
  (houter : DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip) F =
    (Classification.ActualOuterData.outerFaces C P.D P.L).image Subtype.val)

include hcore in
theorem coreEdge_sound {a b : Fin 27} (hab : coreEdge core a b=true) :
    VoronoiAdjacent C.centers (physical P flip a) (physical P flip b) := by
  revert hab
  refine Fin.addCases (m := 16) (n := 11) ?_ ?_ a
  · intro i hab
    simp only [coreEdge,Fin.addCases_left,Bool.false_eq_true] at hab
  · intro i hab
    revert hab
    refine Fin.addCases (m := 16) (n := 11) ?_ ?_ b
    · intro j hab
      simp only [coreEdge,Fin.addCases_right,Fin.addCases_left,Bool.false_eq_true] at hab
    · intro j hab
      exact (hcore i j).mp (by simpa only [coreEdge,Fin.addCases_right] using hab)

include houter in
theorem faceEdge_sound {a b : Fin 27} (hab : faceEdge F a b=true) :
    VoronoiAdjacent C.centers (physical P flip a) (physical P flip b) := by
  obtain ⟨hne,f,hf,ha,hb⟩ := (faceEdge_iff F _ _).mp hab
  have hm : f.image (physical P flip) ∈ DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip) F :=
    Finset.mem_image.mpr ⟨f,hf,rfl⟩
  rw [houter] at hm
  obtain ⟨g,_,hg⟩ := Finset.mem_image.mp hm
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover g
    (fun he => hne (physical_injective P flip he))
    (hg.symm ▸ Finset.mem_image.mpr ⟨a,ha,rfl⟩)
    (hg.symm ▸ Finset.mem_image.mpr ⟨b,hb,rfl⟩)

include h hcore houter in
/-- Every raw edge retains its actual common Voronoi incidence. -/
theorem edge_sound {a b : Fin 27} (hab : (graph core F).edge a b=true) :
    VoronoiAdjacent C.centers (physical P flip a) (physical P flip b) := by
  have hh : ownerEdge a b=true ∨ faceEdge F a b=true ∨ coreEdge core a b=true := by
    simpa only [graph,Bool.or_eq_true,or_assoc] using hab
  rcases hh with hh | hh | hh
  · exact ownerEdge_sound P h flip hh
  · exact faceEdge_sound P flip F houter hh
  · exact coreEdge_sound P flip core hcore hh

private theorem image_mem_iff (f : Finset (Fin 27)) (v : Fin 27) :
    physical P flip v ∈ f.image (physical P flip) ↔ v ∈ f := by
  constructor
  · intro hv
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hv
    exact (physical_injective P flip he) ▸ hw
  · intro hv
    exact Finset.mem_image.mpr ⟨v,hv,rfl⟩

include h hcore houter in
/-- This is the critical degree guard: the raw graph keeps ALL actual
neighbors of every one of the eleven nonowners. -/
theorem edge_iff_at_nonowner (a : Fin 11) (b : Fin 27) :
    (graph core F).edge (innerLabel a) b=true ↔
      VoronoiAdjacent C.centers (physical P flip (innerLabel a)) (physical P flip b) := by
  constructor
  · exact edge_sound P h flip core F hcore houter
  · intro hadj
    revert hadj
    refine Fin.addCases (m := 16) (n := 11) ?_ ?_ b
    · intro j hadj
      change VoronoiAdjacent C.centers (physical P flip (innerLabel a))
        (physical P flip (ownerLabel j)) at hadj
      change (graph core F).edge (innerLabel a) (ownerLabel j) = true
      have hv := physical_inner_not_owner P h flip a
      have ho := physical_owner_mem P h flip j
      have hs : physical P flip (innerLabel a) ∈ DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites C.centers :=
        Finset.mem_filter.mpr ⟨DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr hv,physical P flip (ownerLabel j),ho,hadj⟩
      have hm := Finset.mem_inter.mpr ⟨physical_inner_mem P h flip a,hs⟩
      rw [←P.D.vertex_image] at hm
      obtain ⟨s,_,hs⟩ := Finset.mem_image.mp hm
      obtain ⟨g,hg,hga,hgb⟩ := Classification.ActualOuterData.outer_oi_retained C P.D P.L P.hp P.ha P.hdeep
        s (physical P flip (ownerLabel j)) ho (by simpa only [hs] using hadj)
      have hm : g.val ∈ DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip) F := by
        rw [houter]
        exact Finset.mem_image.mpr ⟨g,hg,rfl⟩
      obtain ⟨f,hf,he⟩ := Finset.mem_image.mp hm
      have ha : innerLabel a ∈ f := (image_mem_iff P flip f _).mp
        (he.symm ▸ (by simpa only [hs] using hga))
      have hb : ownerLabel j ∈ f := (image_mem_iff P flip f _).mp (he.symm ▸ hgb)
      have hface : faceEdge F (innerLabel a) (ownerLabel j)=true :=
        (faceEdge_iff F _ _).mpr
          ⟨fun he => hadj.1 (congrArg (physical P flip) he),f,hf,ha,hb⟩
      simp only [graph,hface,Bool.or_true,Bool.true_or]
    · intro j hadj
      change (graph core F).edge (innerLabel a) (innerLabel j) = true
      have hc := (hcore a j).mpr hadj
      simp only [graph,coreEdge_inner,hc,Bool.or_true]

include h hcore houter in
theorem neighbors_image (a : Fin 11) :
    (neighbors core F (innerLabel a)).image (physical P flip) =
      DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers (physical P flip (innerLabel a)) := by
  ext v
  constructor
  · intro hv
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr
      ((edge_iff_at_nonowner P h flip core F hcore houter a b).mp (Finset.mem_filter.mp hb).2)
  · intro hv
    obtain ⟨b,rfl⟩ := physical_surjective P flip v
    exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (edge_iff_at_nonowner P h flip core F hcore houter a b).mpr
        (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hv)⟩,rfl⟩

include h hcore houter in
theorem degree_exact (a : Fin 11) :
    (neighbors core F (innerLabel a)).card =
      (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers (physical P flip (innerLabel a))).card := by
  rw [←neighbors_image P h flip core F hcore houter a,
    Finset.card_image_of_injective _ (physical_injective P flip)]

include h hcore houter in
theorem degree_ge_four (a : Fin 11) : 4 ≤ (neighbors core F (innerLabel a)).card := by
  rw [degree_exact P h flip core F hcore houter a]
  exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four C.prepared.normalizedCover
    C.prepared.private_points _ (physical_inner_not_owner P h flip a)

include h hcore houter in
theorem no_adjacent_four_four (a b : Fin 11)
    (hadj : (graph core F).edge (innerLabel a) (innerLabel b)=true)
    (ha : (neighbors core F (innerLabel a)).card=4)
    (hb : (neighbors core F (innerLabel b)).card=4) : False := by
  rw [degree_exact P h flip core F hcore houter a] at ha
  rw [degree_exact P h flip core F hcore houter b] at hb
  exact C.no_adjacent_nonowner_degree_four (physical_inner_not_owner P h flip a)
    (physical_inner_not_owner P h flip b) (edge_sound P h flip core F hcore houter hadj) ha hb

include h hcore houter in
theorem degree_filter : degreeCheck core F=true :=
  decide_eq_true ⟨degree_ge_four P h flip core F hcore houter,
    no_adjacent_four_four P h flip core F hcore houter⟩

/-- One map for every source and every recipe; its owner frame is
exactly P.A's frame, unaffected by the global deep exchange. -/
def relabel : DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport.Relabel (graph core F)
    (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.target C P.D (owner_count P h) P.hsize)
    (Fin.cast (owner_count P h) P.A.base) P.A.reverse where
  label := fun v => (P.A.relabel (owner_count P h) P.hsize P.ha).label (deepPermutation flip v)
  injective := (P.A.relabel (owner_count P h) P.hsize P.ha).injective.comp
    (deepPermutation flip).injective
  owner := by
    intro i
    change (P.A.relabel (owner_count P h) P.hsize P.ha).label
      (deepPermutation flip (ownerLabel i)) = _
    rw [deepPermutation_fixed flip _ (by change i.val<25; have := i.isLt; omega),ownerLabel_eq]
    exact (P.A.relabel (owner_count P h) P.hsize P.ha).owner i
  edge := by
    intro a b hab
    apply (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.edge_iff C P.D (owner_count P h) P.hsize _ _).mpr
    rw [P.relabel_physical (owner_count P h),P.relabel_physical (owner_count P h)]
    exact edge_sound P h flip core F hcore houter hab

theorem relabel_same_physical (v : Fin 27) :
    Classification.ActualPhaseNetwork.site27 C P.D P.hsize ((relabel P h flip core F hcore houter).label v) =
      physical P flip v := P.relabel_physical (owner_count P h) (deepPermutation flip v)

end

noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} (P : DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalParent.Data C)
  (h : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.first)

/-- The actual first parent enters a raw ORIGINAL word/core/outer state.
Its entire finite graph has the one explicit physical interpretation.
No finite source-dispatch or frontier-membership assumption occurs here. -/
theorem actual_entry :
    ∃ (t : DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.Target 6435) (q : OptionState P),
      (∀ a b : Fin 11, (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData.entries t.original).graph.adj a b=true ↔
        VoronoiAdjacent C.centers (physical P t.flip (innerLabel a))
          (physical P t.flip (innerLabel b))) ∧
      DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P t.flip) (outerOf P q) =
        (Classification.ActualOuterData.outerFaces C P.D P.L).image Subtype.val ∧
      ∃ r : DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport.Relabel (graph t.original (outerOf P q))
          (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.target C P.D (owner_count P h) P.hsize)
          (Fin.cast (owner_count P h) P.A.base) P.A.reverse,
        (∀ v, Classification.ActualPhaseNetwork.site27 C P.D P.hsize (r.label v)=physical P t.flip v) ∧
        (∀ (a : Fin 11) (b : Fin 27),
          (graph t.original (outerOf P q)).edge (innerLabel a) b=true ↔
            VoronoiAdjacent C.centers (physical P t.flip (innerLabel a)) (physical P t.flip b)) ∧
        (∀ a : Fin 11, 4 ≤ (neighbors t.original (outerOf P q) (innerLabel a)).card) ∧
        (∀ a b : Fin 11, (graph t.original (outerOf P q)).edge (innerLabel a) (innerLabel b)=true →
          (neighbors t.original (outerOf P q) (innerLabel a)).card=4 →
          (neighbors t.original (outerOf P q) (innerLabel b)).card=4 → False) := by
  obtain ⟨t,q,hcore,houter⟩ := actual_common_state P h
  exact ⟨t,q,hcore,houter,relabel P h t.flip t.original (outerOf P q) hcore houter,
    relabel_same_physical P h t.flip t.original (outerOf P q) hcore houter,
    edge_iff_at_nonowner P h t.flip t.original (outerOf P q) hcore houter,
    degree_ge_four P h t.flip t.original (outerOf P q) hcore houter,
    no_adjacent_four_four P h t.flip t.original (outerOf P q) hcore houter⟩











end
end DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstActualNetwork
