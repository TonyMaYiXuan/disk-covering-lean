module

public import DiskCovering.N15.Lower.Classification.ActualMarking
public import DiskCovering.N15.Lower.Classification.SiteLabels
public import DiskCovering.N15.Lower.Classification.InnerFan
public import DiskCovering.N15.Lower.Classification.FanGeometry
public import DiskCovering.N15.Lower.Classification.CoreFanTransport

@[expose] public section

/-!
Reconstruction of the literal census graph from the actual annulus.

Every label below is an original site, and every triangle is an original
Voronoi face.  A cyclic change of the starting guard changes the original
outer indexing, the complete ear/guard word, and the fan parameters together.
-/

namespace DiskCovering.N15.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section
namespace ActualBoundaryData.MarkedWord
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {D : ActualBoundaryData ρ}
  {hρ : ρ < radiusMajorant}
  {hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11}
  {c : SimpleCycle D.reducedInnerEdges}

def shifted (W : D.MarkedWord hρ hB c) (s : Fin D.boundaryCount)
    (hs : DiskCovering.N15.Lower.Classification.Annulus.ValidMarking (DiskCovering.N15.Lower.Classification.Annulus.shiftMark W.marking s)) :
    D.MarkedWord hρ hB c where
  length_eq := W.length_eq
  shift := DiskCovering.N15.Lower.Classification.Annulus.shiftIndex W.shift s
  marking := DiskCovering.N15.Lower.Classification.Annulus.shiftMark W.marking s
  valid := hs
  word := DiskCovering.N15.Lower.Classification.Annulus.shiftWord W.word s
  noChange := DiskCovering.N15.Lower.Classification.Annulus.shiftWord_noChange W.marking hB W.word W.noChange s
  transitions := DiskCovering.N15.Lower.Classification.Annulus.shiftWord_transitions W.marking hB W.word W.transitions s
  ear_iff := by
    intro b
    simpa only [DiskCovering.N15.Lower.Classification.Annulus.shiftMark,DiskCovering.N15.Lower.Classification.Annulus.shiftIndex_compose hB] using
      W.ear_iff (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex s b)
  guard_iff := by
    intro b
    simpa only [DiskCovering.N15.Lower.Classification.Annulus.shiftMark,DiskCovering.N15.Lower.Classification.Annulus.shiftIndex_compose hB] using
      W.guard_iff (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex s b)
  word_active := by
    intro b hb i hi
    apply W.word_active (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex s b) hb i
    rw [DiskCovering.N15.Lower.Classification.Annulus.shiftIndex_compose hB]
    exact hi
  guard_pair := by
    intro b j hj
    have hjs : (D.cycleSupport c j).guard =
        DiskCovering.N15.Lower.Classification.Annulus.shiftIndex W.shift (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex s b) := by
      rw [DiskCovering.N15.Lower.Classification.Annulus.shiftIndex_compose hB]
      exact hj
    have hp := W.guard_pair (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex s b) j hjs
    simpa only [DiskCovering.N15.Lower.Classification.Annulus.shiftWord,←(DiskCovering.N15.Lower.Classification.Annulus.shiftIndex_spec hB s).2 b] using hp

variable (W : D.MarkedWord hρ hB c)

include W in
theorem core_count : 15-D.boundaryCount = 4 ∨ 15-D.boundaryCount = 5 := by
  rcases hB with h | h <;> omega

def coarseWord : Fin (15-D.boundaryCount) → Fin (15-D.boundaryCount) :=
  DiskCovering.N15.Lower.Classification.Annulus.cutWord W.marking W.valid W.word

theorem coarseWord_cycle : DiskCovering.N15.Lower.Classification.Annulus.CycleWord W.coarseWord :=
  DiskCovering.N15.Lower.Classification.Annulus.previousCycleWord_cycleWord W.core_count _
    (DiskCovering.N15.Lower.Classification.Annulus.cutWord_closed W.marking W.valid W.word W.noChange W.transitions)

theorem coarseWord_bijective : Function.Bijective W.coarseWord :=
  DiskCovering.N15.Lower.Classification.Annulus.cycleWord_bijective W.core_count _ W.coarseWord_cycle

def innerLabel (j : Fin (15-D.boundaryCount)) : Fin D.prepared.m :=
  c.vertex (Fin.cast W.length_eq.symm (W.coarseWord j))

def outerLabel (b : Fin D.boundaryCount) : Fin D.prepared.m :=
  D.cycle.owner (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex W.shift b)

theorem innerLabel_injective : Function.Injective W.innerLabel := by
  intro i j hij
  apply W.coarseWord_bijective.1
  have hc := c.vertex_injective hij
  apply Fin.ext
  exact congrArg (fun x : Fin c.length => x.val) hc

theorem innerLabel_inner (j : Fin (15-D.boundaryCount)) : D.IsInner (W.innerLabel j) :=
  (D.reducedInnerEdge_inner
    (c.edge_mem (Fin.cast W.length_eq.symm (W.coarseWord j)))).1

theorem innerLabel_range (hkI : c.length = D.innerCount) (x : Fin D.prepared.m) :
    D.IsInner x ↔ ∃ j,W.innerLabel j = x := by
  constructor
  · intro hx
    let R := DiskCovering.N15.Lower.Classification.ActualBoundaryData.HamiltonianInnerRing.ofCycle D c hkI
    obtain ⟨i,hi⟩ := (R.inner_iff x).mp hx
    obtain ⟨j,hj⟩ := W.coarseWord_bijective.2 (Fin.cast W.length_eq i)
    refine ⟨j,?_⟩
    change c.vertex (Fin.cast W.length_eq.symm (W.coarseWord j)) = x
    rw [hj]
    have hcast : Fin.cast W.length_eq.symm (Fin.cast W.length_eq i) = i := Fin.ext rfl
    rw [hcast]
    exact hi
  · rintro ⟨j,rfl⟩
    exact W.innerLabel_inner j

def labels (hkI : c.length = D.innerCount) : Fin 15 ≃ Fin D.prepared.m :=
  DiskCovering.N15.Lower.Classification.SiteLabels.labels D hB W.shift W.innerLabel W.innerLabel_injective (W.innerLabel_range hkI)

theorem extend_outer (hkI : c.length = D.innerCount) (b : Fin D.boundaryCount) :
    extendLabels (W.labels hkI) b.val = W.outerLabel b :=
  DiskCovering.N15.Lower.Classification.SiteLabels.extend_outer_shift D hB W.shift W.innerLabel W.innerLabel_injective
    (W.innerLabel_range hkI) b

theorem extend_inner (hkI : c.length = D.innerCount) (j : Fin (15-D.boundaryCount)) :
    extendLabels (W.labels hkI) (D.boundaryCount+j.val) = W.innerLabel j :=
  DiskCovering.N15.Lower.Classification.SiteLabels.extend_inner D hB W.shift W.innerLabel W.innerLabel_injective
    (W.innerLabel_range hkI) j

theorem word_is_innerLabel (b : Fin D.boundaryCount) :
    c.vertex (Fin.cast W.length_eq.symm (W.word b)) =
      W.innerLabel ⟨DiskCovering.N15.Lower.Classification.Annulus.block W.marking b.val,
        ((DiskCovering.N15.Lower.Classification.Annulus.index_spec W.marking W.valid).1 b).1⟩ := by
  exact congrArg (fun j => c.vertex (Fin.cast W.length_eq.symm j))
    (DiskCovering.N15.Lower.Classification.Annulus.word_eq_cutWord W.marking W.valid W.word W.noChange b)

theorem outer_previous (b : Fin D.boundaryCount) :
    W.outerLabel (DiskCovering.N15.Lower.Classification.Annulus.previous b) =
      D.cycle.owner (D.boundaryPrev (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex W.shift b)) := by
  unfold outerLabel
  rw [(DiskCovering.N15.Lower.Classification.Annulus.shiftIndex_spec hB W.shift).2 b]
  rfl

theorem outer_next (b : Fin D.boundaryCount) :
    W.outerLabel (finRotate D.boundaryCount b) =
      D.cycle.owner (D.cycle.next (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex W.shift b)) := by
  unfold outerLabel
  rw [DiskCovering.N15.Lower.Classification.Annulus.shiftIndex_next hB,(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle)]

theorem nextActive_transport (b : Fin D.boundaryCount) :
    DiskCovering.N15.Lower.Classification.Annulus.shiftIndex W.shift (DiskCovering.N15.Lower.Classification.Annulus.nextActiveIndex W.marking b) =
      D.nextActiveOwner (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex W.shift b) := by
  classical
  rw [DiskCovering.N15.Lower.Classification.Annulus.nextActiveIndex_eq]
  have hear : W.marking (finRotate D.boundaryCount b) = 1 ↔
      D.EarMiddle (D.cycle.next (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex W.shift b)) := by
    rw [W.ear_iff,DiskCovering.N15.Lower.Classification.Annulus.shiftIndex_next hB,(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle)]
  by_cases he : W.marking (finRotate D.boundaryCount b) = 1
  · rw [ite_eq_left he,DiskCovering.N15.Lower.Classification.Annulus.shiftIndex_next hB,DiskCovering.N15.Lower.Classification.Annulus.shiftIndex_next hB]
    rw [DiskCovering.N15.Lower.Classification.ActualBoundaryData.nextActiveOwner,ite_eq_left (hear.mp he)]
    simp only [(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle)]
  · have hn : ¬D.EarMiddle (D.cycle.next (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex W.shift b)) :=
      fun h => he (hear.mpr h)
    rw [ite_eq_right he,DiskCovering.N15.Lower.Classification.Annulus.shiftIndex_next hB]
    rw [DiskCovering.N15.Lower.Classification.ActualBoundaryData.nextActiveOwner,ite_eq_right hn]
    simp only [(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle)]

theorem active_triangle_nodes (b : Fin D.boundaryCount) (hb : W.marking b ≠ 1)
    (i : Fin D.activeCount) (hi : D.activeOwnerIndex i = DiskCovering.N15.Lower.Classification.Annulus.shiftIndex W.shift b) :
    (D.activeCircleFace hρ hB i).val.val =
      {W.outerLabel b,W.outerLabel (DiskCovering.N15.Lower.Classification.Annulus.nextActiveIndex W.marking b),
        W.innerLabel ⟨DiskCovering.N15.Lower.Classification.Annulus.block W.marking b.val,
          ((DiskCovering.N15.Lower.Classification.Annulus.index_spec W.marking W.valid).1 b).1⟩} := by
  rw [D.activeCircleFace_nodes,D.activeOwnerIndex_next hρ hB i,hi,
    ←W.nextActive_transport b,←W.word_active b hb i hi,W.word_is_innerLabel b]
  rfl

/-- Each finite active edge is its original unique BBI face. -/
theorem active_triangle_actual (b : Fin D.boundaryCount) (hb : W.marking b ≠ 1) :
    ∃ f : D.BBIFace,
      f.val.val = {W.outerLabel b,W.outerLabel (DiskCovering.N15.Lower.Classification.Annulus.nextActiveIndex W.marking b),
        W.innerLabel ⟨DiskCovering.N15.Lower.Classification.Annulus.block W.marking b.val,
          ((DiskCovering.N15.Lower.Classification.Annulus.index_spec W.marking W.valid).1 b).1⟩} := by
  have ha : D.IsActiveOwner (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex W.shift b) := by
    intro h
    exact hb ((W.ear_iff b).mpr h)
  obtain ⟨i,hi⟩ := (D.activeOwnerIndex_range hρ hB _).mpr ha
  exact ⟨D.activeCircleFace hρ hB i,W.active_triangle_nodes b hb i hi⟩

/-- Each marked ear is the same original BBB face on three consecutive
original owners; its middle has never been discarded from the word. -/
theorem ear_triangle_actual (b : Fin D.boundaryCount) (hb : W.marking b = 1) :
    ∃ f : D.ActualFace,
      f.val = {W.outerLabel (DiskCovering.N15.Lower.Classification.Annulus.previous b),W.outerLabel b,
        W.outerLabel (finRotate D.boundaryCount b)} := by
  obtain ⟨f,hf⟩ := (W.ear_iff b).mp hb
  refine ⟨f,?_⟩
  rw [hf,D.earSites_eq,←W.outer_previous b,←W.outer_next b]
  rfl

theorem guard_triangle_nodes (j : Fin (15-D.boundaryCount)) (k : Fin c.length)
    (hk : (D.cycleSupport c k).guard =
      DiskCovering.N15.Lower.Classification.Annulus.shiftIndex W.shift (DiskCovering.N15.Lower.Classification.Annulus.cutIndex W.marking W.valid j)) :
    (D.cycleSupport c k).outside.val =
      {W.outerLabel (DiskCovering.N15.Lower.Classification.Annulus.cutIndex W.marking W.valid j),
        W.innerLabel (DiskCovering.N15.Lower.Classification.Annulus.previous j),W.innerLabel j} := by
  let b := DiskCovering.N15.Lower.Classification.Annulus.cutIndex W.marking W.valid j
  have hp := W.guard_pair b k hk
  have hp' : ({W.innerLabel (DiskCovering.N15.Lower.Classification.Annulus.previous j),W.innerLabel j} :
      Finset (Fin D.prepared.m)) = {c.vertex k,c.vertex (finRotate c.length k)} := by
    simpa only [b,DiskCovering.N15.Lower.Classification.Annulus.word_previous_cut W.marking W.valid W.word W.noChange j,
      innerLabel,coarseWord,DiskCovering.N15.Lower.Classification.Annulus.cutWord] using hp
  rw [D.cycleSupport_outside_val,hk]
  change {c.vertex k,c.vertex (finRotate c.length k),W.outerLabel b} =
    {W.outerLabel b,W.innerLabel (DiskCovering.N15.Lower.Classification.Annulus.previous j),W.innerLabel j}
  rw [hp']
  ext v
  simp [or_comm, or_left_comm]

/-- The finite guard triangle uses the actual BII face at that very guard,
with both original inner sites retained by `guard_pair`. -/
theorem guard_triangle_actual (j : Fin (15-D.boundaryCount)) :
    ∃ f : D.ActualFace,
      f.val = {W.outerLabel (DiskCovering.N15.Lower.Classification.Annulus.cutIndex W.marking W.valid j),
        W.innerLabel (DiskCovering.N15.Lower.Classification.Annulus.previous j),W.innerLabel j} := by
  let b := DiskCovering.N15.Lower.Classification.Annulus.cutIndex W.marking W.valid j
  have hb : W.marking b = 2 := by
    simpa only [DiskCovering.N15.Lower.Classification.Annulus.markAt_fin] using DiskCovering.N15.Lower.Classification.Annulus.cutIndex_guard W.marking W.valid j
  obtain ⟨k,hk⟩ := (W.guard_iff b).mp hb
  exact ⟨(D.cycleSupport c k).outside,W.guard_triangle_nodes j k hk⟩

theorem directFan_face (j : Fin (15-D.boundaryCount)) (b : Fin D.boundaryCount)
    (hb : DiskCovering.N15.Lower.Classification.Annulus.DirectFanIncidence W.marking j.val b.val) :
    ∃ f : D.ActualFace,W.innerLabel j ∈ f.val ∧ W.outerLabel b ∈ f.val := by
  obtain ⟨i,hi,hia,hij,hbi⟩ := hb
  let a : Fin D.boundaryCount := ⟨i,List.mem_range.mp hi⟩
  have ha : W.marking a ≠ 1 := by
    change DiskCovering.N15.Lower.Classification.Annulus.markAt W.marking a.val ≠ 1 at hia
    simpa only [DiskCovering.N15.Lower.Classification.Annulus.markAt_fin] using hia
  obtain ⟨f,hf⟩ := W.active_triangle_actual a ha
  have hj : (⟨DiskCovering.N15.Lower.Classification.Annulus.block W.marking a.val,
      ((DiskCovering.N15.Lower.Classification.Annulus.index_spec W.marking W.valid).1 a).1⟩ : Fin (15-D.boundaryCount)) = j :=
    Fin.ext hij
  refine ⟨f.val,?_,?_⟩
  · rw [hf,hj]
    simp
  · rcases hbi with hbi | hbi
    · have hba : b = a := Fin.ext hbi
      rw [hf,hba]
      simp
    · have hba : b = DiskCovering.N15.Lower.Classification.Annulus.nextActiveIndex W.marking a := Fin.ext hbi
      rw [hf,hba]
      simp

def fanOwners (j : Fin (15-D.boundaryCount)) : Finset (Fin D.boundaryCount) :=
  (DiskCovering.N15.Lower.Classification.Annulus.ownerIndices W.marking j.val).attach.image (fun b =>
    DiskCovering.N15.Lower.Classification.Annulus.shiftIndex W.shift ⟨b.val,
      (((DiskCovering.N15.Lower.Classification.Annulus.partition_spec W.marking W.valid).2.2.1 j).2.2.2.2.2 b.val b.prop).1⟩)

theorem fanOwners_card (j : Fin (15-D.boundaryCount)) :
    (W.fanOwners j).card = DiskCovering.N15.Lower.Classification.Census.fanWeight (DiskCovering.N15.Lower.Classification.Annulus.fan W.marking j.val)+1 := by
  classical
  rw [fanOwners,Finset.card_image_of_injective]
  · rw [Finset.card_attach]
    exact ((DiskCovering.N15.Lower.Classification.Annulus.partition_spec W.marking W.valid).2.2.1 j).2.2.2.2.1
  · intro a b hab
    apply Subtype.ext
    exact congrArg Fin.val ((DiskCovering.N15.Lower.Classification.Annulus.shiftIndex_spec hB W.shift).1.1 hab)

theorem fanOwners_faces (j : Fin (15-D.boundaryCount))
    (b : Fin D.boundaryCount) (hb : b ∈ W.fanOwners j) :
    D.FanOwnerFaces (W.innerLabel j) b := by
  classical
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  have hp := ((DiskCovering.N15.Lower.Classification.Annulus.partition_spec W.marking W.valid).2.2.1 j).2.2.2.2.2
    a.val a.prop
  let aa : Fin D.boundaryCount := ⟨a.val,hp.1⟩
  rcases hp.2 with hd | ⟨hl,hr⟩
  · exact Or.inl (W.directFan_face j aa hd)
  · have hl' : DiskCovering.N15.Lower.Classification.Annulus.DirectFanIncidence W.marking j.val (DiskCovering.N15.Lower.Classification.Annulus.previous aa).val := by
      rw [DiskCovering.N15.Lower.Classification.Annulus.previous_boundary_val hB]
      exact hl
    have hr' : DiskCovering.N15.Lower.Classification.Annulus.DirectFanIncidence W.marking j.val
        (finRotate D.boundaryCount aa).val := by
      rw [finRotate_val]
      exact hr
    obtain ⟨f,hf,ha⟩ := W.directFan_face j (DiskCovering.N15.Lower.Classification.Annulus.previous aa) hl'
    obtain ⟨g,hg,hb⟩ := W.directFan_face j (finRotate D.boundaryCount aa) hr'
    exact Or.inr ⟨⟨f,hf,by simpa only [W.outer_previous] using ha⟩,
      ⟨g,hg,by simpa only [W.outer_next] using hb⟩⟩

/-- The real radius budget controls the full original span of each fan,
including the original owners which have been identified as ear middles. -/
theorem fan_weight_bound (j : Fin (15-D.boundaryCount)) :
    DiskCovering.N15.Lower.Classification.Census.fanWeight (DiskCovering.N15.Lower.Classification.Annulus.fan W.marking j.val) ≤ DiskCovering.N15.Lower.Classification.Census.stepLimit D.boundaryCount := by
  have h := D.fan_steps_of_actual_faces hρ (W.innerLabel j) (W.fanOwners j)
    (W.fanOwners_card j) (W.fanOwners_faces j)
  have hstep : DiskCovering.N15.Lower.Classification.Census.stepLimit D.boundaryCount = D.boundaryCount-7 := by
    rcases hB with hB | hB <;> simp [DiskCovering.N15.Lower.Classification.Census.stepLimit,hB]
  simpa only [hstep] using h

theorem parameters_valid :
    DiskCovering.N15.Lower.Classification.Census.ParametersValid D.boundaryCount (DiskCovering.N15.Lower.Classification.Annulus.parameters W.marking) :=
  DiskCovering.N15.Lower.Classification.Annulus.parameters_valid W.marking W.valid W.fan_weight_bound

def guardTuple (j : Fin (15-D.boundaryCount)) : Face :=
  (DiskCovering.N15.Lower.Classification.Annulus.start W.marking j.val,
    D.boundaryCount+(j.val+(15-D.boundaryCount)-1)%(15-D.boundaryCount),
    D.boundaryCount+j.val)

def activeTuple (b : Fin D.boundaryCount) : Face :=
  (b.val,DiskCovering.N15.Lower.Classification.Annulus.nextActive W.marking b.val,D.boundaryCount+DiskCovering.N15.Lower.Classification.Annulus.block W.marking b.val)

def earTuple (_W : D.MarkedWord hρ hB c) (b : Fin D.boundaryCount) : Face :=
  ((b.val+D.boundaryCount-1)%D.boundaryCount,b.val,(b.val+1)%D.boundaryCount)

theorem label_guardTuple (hkI : c.length = D.innerCount) (j : Fin (15-D.boundaryCount)) :
    labelFace (W.labels hkI) (W.guardTuple j) =
      {W.outerLabel (DiskCovering.N15.Lower.Classification.Annulus.cutIndex W.marking W.valid j),
        W.innerLabel (DiskCovering.N15.Lower.Classification.Annulus.previous j),W.innerLabel j} := by
  unfold guardTuple
  rw [←DiskCovering.N15.Lower.Classification.Annulus.previous_core_val W.core_count j,DiskCovering.N15.Lower.Classification.SiteLabels.labelFace_triple]
  have hout := W.extend_outer hkI (DiskCovering.N15.Lower.Classification.Annulus.cutIndex W.marking W.valid j)
  change extendLabels (W.labels hkI) (DiskCovering.N15.Lower.Classification.Annulus.start W.marking j.val) = _ at hout
  rw [hout,W.extend_inner hkI (DiskCovering.N15.Lower.Classification.Annulus.previous j),W.extend_inner hkI j]

theorem label_activeTuple (hkI : c.length = D.innerCount) (b : Fin D.boundaryCount) :
    labelFace (W.labels hkI) (W.activeTuple b) =
      {W.outerLabel b,W.outerLabel (DiskCovering.N15.Lower.Classification.Annulus.nextActiveIndex W.marking b),
        W.innerLabel ⟨DiskCovering.N15.Lower.Classification.Annulus.block W.marking b.val,
          ((DiskCovering.N15.Lower.Classification.Annulus.index_spec W.marking W.valid).1 b).1⟩} := by
  unfold activeTuple
  have hout := W.extend_outer hkI (DiskCovering.N15.Lower.Classification.Annulus.nextActiveIndex W.marking b)
  change extendLabels (W.labels hkI) (DiskCovering.N15.Lower.Classification.Annulus.nextActive W.marking b.val) = _ at hout
  have hin := W.extend_inner hkI ⟨DiskCovering.N15.Lower.Classification.Annulus.block W.marking b.val,
    ((DiskCovering.N15.Lower.Classification.Annulus.index_spec W.marking W.valid).1 b).1⟩
  change extendLabels (W.labels hkI) (D.boundaryCount+DiskCovering.N15.Lower.Classification.Annulus.block W.marking b.val) = _ at hin
  rw [DiskCovering.N15.Lower.Classification.SiteLabels.labelFace_triple,W.extend_outer hkI b,hout,hin]

theorem label_earTuple (hkI : c.length = D.innerCount) (b : Fin D.boundaryCount) :
    labelFace (W.labels hkI) (W.earTuple b) =
      {W.outerLabel (DiskCovering.N15.Lower.Classification.Annulus.previous b),W.outerLabel b,
        W.outerLabel (finRotate D.boundaryCount b)} := by
  unfold earTuple
  rw [←DiskCovering.N15.Lower.Classification.Annulus.previous_boundary_val hB b,←finRotate_val b,
    DiskCovering.N15.Lower.Classification.SiteLabels.labelFace_triple,W.extend_outer hkI (DiskCovering.N15.Lower.Classification.Annulus.previous b),
    W.extend_outer hkI b,W.extend_outer hkI (finRotate D.boundaryCount b)]

theorem guardTuple_mem (j : Fin (15-D.boundaryCount)) :
    W.guardTuple j ∈ DiskCovering.N15.Lower.Classification.Annulus.annularTable W.marking := by
  simp only [DiskCovering.N15.Lower.Classification.Annulus.annularTable,List.append_assoc]
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨j.val,List.mem_range.mpr ?_,?_⟩
  · rw [W.valid.2.2.1]
    exact j.isLt
  · simp only [W.valid.2.2.1,guardTuple]

theorem activeTuple_mem (b : Fin D.boundaryCount) (hb : W.marking b ≠ 1) :
    W.activeTuple b ∈ DiskCovering.N15.Lower.Classification.Annulus.annularTable W.marking := by
  simp only [DiskCovering.N15.Lower.Classification.Annulus.annularTable,List.append_assoc]
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨b.val,List.mem_filter.mpr ⟨List.mem_range.mpr b.isLt,?_⟩,rfl⟩
  simpa only [DiskCovering.N15.Lower.Classification.Annulus.markAt_fin,decide_eq_true_eq] using hb

theorem earTuple_mem (b : Fin D.boundaryCount) (hb : W.marking b = 1) :
    W.earTuple b ∈ DiskCovering.N15.Lower.Classification.Annulus.annularTable W.marking := by
  simp only [DiskCovering.N15.Lower.Classification.Annulus.annularTable,List.append_assoc]
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨b.val,List.mem_filter.mpr ⟨List.mem_range.mpr b.isLt,?_⟩,rfl⟩
  simpa only [DiskCovering.N15.Lower.Classification.Annulus.markAt_fin,decide_eq_true_eq] using hb

theorem table_face_actual (hkI : c.length = D.innerCount) (t : Face)
    (ht : t ∈ DiskCovering.N15.Lower.Classification.Annulus.annularTable W.marking) :
    labelFace (W.labels hkI) t ∈ D.prepared.toPreparedCover.faces := by
  classical
  simp only [DiskCovering.N15.Lower.Classification.Annulus.annularTable,List.append_assoc] at ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    have hjI : j < 15-D.boundaryCount := by
      have hh := List.mem_range.mp hj
      rwa [W.valid.2.2.1] at hh
    let jj : Fin (15-D.boundaryCount) := ⟨j,hjI⟩
    obtain ⟨f,hf⟩ := W.guard_triangle_actual jj
    have ht' : (DiskCovering.N15.Lower.Classification.Annulus.start W.marking j,
        D.boundaryCount+(j+(DiskCovering.N15.Lower.Classification.Annulus.cuts W.marking).length-1)%(DiskCovering.N15.Lower.Classification.Annulus.cuts W.marking).length,
        D.boundaryCount+j) = W.guardTuple jj := by
      simp only [W.valid.2.2.1,guardTuple,jj]
    rw [ht',W.label_guardTuple hkI jj,←hf]
    exact f.prop
  · rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
      have hbf := List.mem_filter.mp hb
      let bb : Fin D.boundaryCount := ⟨b,List.mem_range.mp hbf.1⟩
      have ha : W.marking bb ≠ 1 := by
        have hh : DiskCovering.N15.Lower.Classification.Annulus.markAt W.marking bb.val ≠ 1 := of_decide_eq_true hbf.2
        simpa only [DiskCovering.N15.Lower.Classification.Annulus.markAt_fin] using hh
      obtain ⟨f,hf⟩ := W.active_triangle_actual bb ha
      change labelFace (W.labels hkI) (W.activeTuple bb) ∈ _
      rw [W.label_activeTuple hkI bb,←hf]
      exact f.val.prop
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
      have hbf := List.mem_filter.mp hb
      let bb : Fin D.boundaryCount := ⟨b,List.mem_range.mp hbf.1⟩
      have ha : W.marking bb = 1 := by
        have hh : DiskCovering.N15.Lower.Classification.Annulus.markAt W.marking bb.val = 1 := of_decide_eq_true hbf.2
        simpa only [DiskCovering.N15.Lower.Classification.Annulus.markAt_fin] using hh
      obtain ⟨f,hf⟩ := W.ear_triangle_actual bb ha
      change labelFace (W.labels hkI) (W.earTuple bb) ∈ _
      rw [W.label_earTuple hkI bb,←hf]
      exact f.prop

theorem every_BBI_in_table (hkI : c.length = D.innerCount) (f : D.BBIFace) :
    ∃ t ∈ DiskCovering.N15.Lower.Classification.Annulus.annularTable W.marking,labelFace (W.labels hkI) t = f.val.val := by
  obtain ⟨i,hi⟩ := D.every_BBI_is_activeCircleFace hρ hB f
  obtain ⟨b,hb⟩ := (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex_spec hB W.shift).1.2 (D.activeOwnerIndex i)
  have ha : W.marking b ≠ 1 := by
    intro h
    have hh := (W.ear_iff b).mp h
    rw [hb] at hh
    exact D.activeOwnerIndex_active hρ hB i hh
  refine ⟨W.activeTuple b,W.activeTuple_mem b ha,?_⟩
  rw [hi,W.label_activeTuple hkI b]
  exact (W.active_triangle_nodes b ha i hb.symm).symm

theorem every_BBB_in_table (hkI : c.length = D.innerCount) (f : D.ActualFace)
    (hf : D.faceOuterCount f = 3) :
    ∃ t ∈ DiskCovering.N15.Lower.Classification.Annulus.annularTable W.marking,labelFace (W.labels hkI) t = f.val := by
  obtain ⟨_,a,haf,_⟩ := D.BBB_is_unique_ear hρ hB f hf
  obtain ⟨b,hb⟩ := (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex_spec hB W.shift).1.2 a
  have he : W.marking b = 1 := (W.ear_iff b).mpr (by rw [hb]; exact ⟨f,haf⟩)
  refine ⟨W.earTuple b,W.earTuple_mem b he,?_⟩
  rw [W.label_earTuple hkI b,W.outer_previous b,W.outer_next b]
  unfold outerLabel
  rw [hb,←D.earSites_eq,haf]

theorem every_BII_in_table (hkI : c.length = D.innerCount)
    (hweight : (∑ j : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex j))
      (D.prepared.center (c.vertex (finRotate c.length j)))) ≠ 0)
    (f : D.ActualFace) (hf : D.faceOuterCount f = 1) :
    ∃ t ∈ DiskCovering.N15.Lower.Classification.Annulus.annularTable W.marking,labelFace (W.labels hkI) t = f.val := by
  have hk45 : c.length = 4 ∨ c.length = 5 := by
    rw [W.length_eq]
    exact W.core_count
  have hmem : f ∈ D.biiFaces :=
    (D.mem_biiFaces f).mpr ((D.faceOuterCount_one_iff f).mp hf)
  rw [D.biiFaces_eq_cycleSupport hρ c hk45 hkI hweight] at hmem
  obtain ⟨k,_,hkf⟩ := Finset.mem_image.mp hmem
  obtain ⟨b,hb⟩ := (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex_spec hB W.shift).1.2 (D.cycleSupport c k).guard
  have hbg : W.marking b = 2 := (W.guard_iff b).mpr ⟨k,hb.symm⟩
  let j : Fin (15-D.boundaryCount) :=
    ⟨DiskCovering.N15.Lower.Classification.Annulus.block W.marking b.val,((DiskCovering.N15.Lower.Classification.Annulus.index_spec W.marking W.valid).1 b).1⟩
  have hj : DiskCovering.N15.Lower.Classification.Annulus.cutIndex W.marking W.valid j = b := by
    apply Fin.ext
    exact ((DiskCovering.N15.Lower.Classification.Annulus.index_spec W.marking W.valid).1 b).2.1
      (by simpa only [DiskCovering.N15.Lower.Classification.Annulus.markAt_fin] using hbg)
  refine ⟨W.guardTuple j,W.guardTuple_mem j,?_⟩
  rw [W.label_guardTuple hkI j,←hkf]
  exact (W.guard_triangle_nodes j k (by rw [hj]; exact hb.symm)).symm

/-- Every original non-III face occurs in the reconstructed literal table;
there are no discarded BBI, BII or BBB components. -/
theorem every_noninner_in_table (hkI : c.length = D.innerCount)
    (hweight : (∑ j : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex j))
      (D.prepared.center (c.vertex (finRotate c.length j)))) ≠ 0)
    (f : D.ActualFace) (hf : ¬D.IsInnerFace f) :
    ∃ t ∈ DiskCovering.N15.Lower.Classification.Annulus.annularTable W.marking,labelFace (W.labels hkI) t = f.val := by
  have hn : D.faceOuterCount f ≠ 0 := fun h => hf ((D.faceOuterCount_zero_iff f).mp h)
  have hle := D.faceOuterCount_le_three f
  have hcases : D.faceOuterCount f = 1 ∨ D.faceOuterCount f = 2 ∨ D.faceOuterCount f = 3 := by
    omega
  rcases hcases with h | h | h
  · exact W.every_BII_in_table hkI hweight f h
  · exact W.every_BBI_in_table hkI ⟨f,h⟩
  · exact W.every_BBB_in_table hkI f h

/-- Actual full-face equality after adjoining the already identified III
fan.  Both inclusions retain the original face witnesses through equality
of their complete three-site sets. -/
theorem full_faces (hkI : c.length = D.innerCount)
    (hweight : (∑ j : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex j))
      (D.prepared.center (c.vertex (finRotate c.length j)))) ≠ 0)
    (hcore : ((DiskCovering.N15.Lower.Classification.Census.coreFaces D.boundaryCount).map (labelFace (W.labels hkI))).toFinset =
      D.innerFaceSites) :
    (((DiskCovering.N15.Lower.Classification.Census.model D.boundaryCount (DiskCovering.N15.Lower.Classification.Annulus.parameters W.marking)).faces.map
      (labelFace (W.labels hkI))).toFinset) = D.prepared.toPreparedCover.faces := by
  classical
  have htable := DiskCovering.N15.Lower.Classification.SiteLabels.map_faces_of_vertexSets_eq (W.labels hkI)
    (DiskCovering.N15.Lower.Classification.Annulus.partition_spec W.marking W.valid).2.2.2.2.1
  rw [DiskCovering.N15.Lower.Classification.SiteLabels.model_faces,hcore,htable]
  ext s
  constructor
  · intro hs
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
      exact f.prop
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
      exact W.table_face_actual hkI t ht
  · intro hs
    let f : D.ActualFace := ⟨s,hs⟩
    by_cases hi : D.IsInnerFace f
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨f,(D.mem_innerFaces f).mpr hi,rfl⟩
    · obtain ⟨t,ht,hf⟩ := W.every_noninner_in_table hkI hweight f hi
      apply Finset.mem_union_right
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,hf⟩)

def toNormalForm (hkI : c.length = D.innerCount)
    (hweight : (∑ j : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex j))
      (D.prepared.center (c.vertex (finRotate c.length j)))) ≠ 0)
    (hcore : ((DiskCovering.N15.Lower.Classification.Census.coreFaces D.boundaryCount).map (labelFace (W.labels hkI))).toFinset =
      D.innerFaceSites) : CombinatorialNormalForm D where
  B := D.boundaryCount
  boundary_count := rfl
  parameters := DiskCovering.N15.Lower.Classification.Annulus.parameters W.marking
  parameters_valid := W.parameters_valid
  labels := W.labels hkI
  shift := W.shift
  reflected := false
  outer_labels := by
    intro i
    simpa only [outerLabel,DiskCovering.N15.Lower.Classification.SiteLabels.shiftIndex_eq_dihedral,Fin.cast_refl,id_eq] using
      W.extend_outer hkI i
  actual_faces := W.full_faces hkI hweight hcore

/-- Select the original starting guard belonging to the actual III pivot.
The shift applies simultaneously to the full owner word and all faces. -/
theorem exists_pivot_start (W : D.MarkedWord hρ hB c) (pivot : Fin c.length) :
    ∃ V : D.MarkedWord hρ hB c,
      V.coarseWord ⟨0,DiskCovering.N15.Lower.Classification.Annulus.core_pos V.valid⟩ = Fin.cast V.length_eq pivot := by
  obtain ⟨s,hs,hn,hg,hzero⟩ := DiskCovering.N15.Lower.Classification.Annulus.normalize_at_pivot W.marking W.valid W.word
    W.noChange W.transitions (Fin.cast W.length_eq pivot)
  refine ⟨W.shifted s hs,?_⟩
  exact hzero

private theorem mapped_cast_fan {α : Type*} [DecidableEq α]
    {n m : ℕ} (h : n = m) (v : Fin n → α) (p : Fin n) :
    (DiskCovering.N15.Lower.Classification.Annulus.fanFrom (Fin.cast h p)).image
      (fun s => s.image (fun j => v (Fin.cast h.symm j))) =
      (DiskCovering.N15.Lower.Classification.Annulus.fanFrom p).image (fun s => s.image v) := by
  subst m
  rfl

/-- The first actual inner letter is the actual III pivot.  The full
two/three-face census core therefore maps to the full original III family,
including the case where the outer guard word traverses the core backwards.
-/
theorem core_faces_at_pivot (hkI : c.length = D.innerCount)
    (pivot : Fin c.length)
    (hfamily : D.innerFaceSites =
      (DiskCovering.N15.Lower.Classification.Annulus.fanFrom pivot).image (fun s => s.image c.vertex))
    (hzero : W.coarseWord ⟨0,DiskCovering.N15.Lower.Classification.Annulus.core_pos W.valid⟩ = Fin.cast W.length_eq pivot) :
    ((DiskCovering.N15.Lower.Classification.Census.coreFaces D.boundaryCount).map (labelFace (W.labels hkI))).toFinset =
      D.innerFaceSites := by
  let v : Fin (15-D.boundaryCount) → Fin D.prepared.m :=
    fun j => c.vertex (Fin.cast W.length_eq.symm j)
  have hm := DiskCovering.N15.Lower.Classification.CoreFanTransport.coreFaces_map_at_pivot
    D.boundaryCount hB (DiskCovering.N15.Lower.Classification.Annulus.core_pos W.valid) v W.coarseWord W.coarseWord_cycle
    (Fin.cast W.length_eq pivot) hzero (extendLabels (W.labels hkI))
    (fun i => W.extend_inner hkI i)
  calc
    _ = (DiskCovering.N15.Lower.Classification.Annulus.fanFrom (Fin.cast W.length_eq pivot)).image
        (fun s => s.image v) := hm
    _ = (DiskCovering.N15.Lower.Classification.Annulus.fanFrom pivot).image (fun s => s.image c.vertex) :=
      mapped_cast_fan W.length_eq c.vertex pivot
    _ = D.innerFaceSites := hfamily.symm

end ActualBoundaryData.MarkedWord

namespace ActualBoundaryData
open DiskCovering.Geometry.Basic (length)

/-- Every strict actual competitor produces an admissible census model,
with all fifteen original sites, the complete actual face family, and one
common original outer cyclic shift.  All core, ear, annular-order and fan
capacity statements are derived internally from the actual cover.
-/
theorem combinatorialNormalForm_exists {ρ : ℝ} (D : ActualBoundaryData ρ)
    (hρ : ρ < radiusMajorant) : Nonempty (CombinatorialNormalForm D) := by
  classical
  obtain ⟨c,hm,hkI,hcard,hcases,hweight,_hrays⟩ := D.actual_core_cycle_with_weight hρ
  have hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11 :=
    hcases.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hk45 : c.length = 4 ∨ c.length = 5 := by
    rcases hcases with h | h
    · exact Or.inr (hkI.trans h.2)
    · exact Or.inl (hkI.trans h.2)
  obtain ⟨pivot,hpivot⟩ := D.actual_innerFaces_fan_on_cycle c hkI hk45
  obtain ⟨W⟩ := D.markedWord_of_cycle hρ hB c hk45 hkI hweight hcard hm
  obtain ⟨V,hzero⟩ := W.exists_pivot_start pivot
  exact ⟨V.toNormalForm hkI hweight (V.core_faces_at_pivot hkI pivot hpivot hzero)⟩

end ActualBoundaryData
end
end DiskCovering.N15.Lower.Classification
