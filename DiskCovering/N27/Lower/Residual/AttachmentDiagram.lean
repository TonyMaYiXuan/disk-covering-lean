module

public import DiskCovering.N27.Lower.Residual.AttachmentOuterFaces
public import DiskCovering.N27.Lower.Residual.AttachmentConnectivity
public import DiskCovering.N27.Lower.Residual.ActiveDiagram

@[expose] public section

/-! The single-attachment collar in an arbitrary actual owner/shell
frame.  Global mixed connectivity is stated explicitly here; B15 proves
it from the complete actual attachment star in AttachmentB15Outer.
The collapsed color only chooses between a genuine shell face and a
genuine face containing the same outside label. -/
namespace DiskCovering.N27.Residual.AttachmentBoundary

open Classification UnitDiskVoronoi ActualFaceGeometry
open scoped Classical
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def wholeEdge (hconnected : (MixedIncidence.system C).graph.Connected)
    (e : MixedIncidence.Edge C) : Edge C :=
  let hex := C.actualLink_edge_has_face _ _ e.property.2.2
  let hspec : e.val.1∈hex.choose.val ∧ e.val.2∈hex.choose.val := by
    simpa only [Classification.ActualFaceGeometry.Face.linkTriangle_vertices] using hex.choose_spec
  ⟨e,⟨⟨⟨hex.choose,
    ⟨e.val.1,Finset.mem_inter.mpr ⟨hspec.1,e.property.1⟩⟩,
    ⟨e.val.2,Finset.mem_sdiff.mpr ⟨hspec.2,e.property.2.1⟩⟩⟩,
    hconnected.preconnected (root C) _⟩,
    (MixedIncidence.mem_incident C _ e).mpr hspec⟩⟩

theorem active_eq_global (hconnected : (MixedIncidence.system C).graph.Connected) :
    active C=MixedIncidence.active C := by
  ext a
  constructor
  · intro ha
    obtain ⟨e,_he,he⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨e.val,Finset.mem_univ _,he⟩
  · intro ha
    obtain ⟨e,_he,he⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨wholeEdge C hconnected e,Finset.mem_univ _,
      show outerIndex C (wholeEdge C hconnected e)=a from he⟩

def wholeFace (hconnected : (MixedIncidence.system C).graph.Connected)
    (f : MixedIncidence.Face C) : Face C :=
  ⟨f,hconnected.preconnected (root C) f⟩

theorem whole_owner_pair_unique (ha : C.outsideBlock.card=1)
    (hB : C.ownerCycle.count≤17) (hcount : 6≤(OwnerArcFilling.supporters C).card)
    (hconnected : (MixedIncidence.system C).graph.Connected)
    (u v : Fin C.ownerCycle.count) (huv : u≠v)
    (f g : MixedIncidence.Face C)
    (hfu : C.ownerCycle.owner u∈f.val.val) (hfv : C.ownerCycle.owner v∈f.val.val)
    (hgu : C.ownerCycle.owner u∈g.val.val) (hgv : C.ownerCycle.owner v∈g.val.val) : f=g := by
  have hadj := C.face_adjacency f.val hfu hfv
    (fun h => huv (C.ownerCycle.owner_injective h))
  have hadj' : (VoronoiInteriorLink.siteGraph C.centers).Adj
      (C.ownerCycle.owner u) (C.ownerCycle.owner v) := hadj
  have hspan : ShortPaths.cyclicSpan u v≤4 := by
    have h := C.owner_one_edge_span (SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil) (by simp)
    have hc := C.ownerCycle_count
    omega
  exact congrArg Subtype.val (mixed_owner_pair_unique C ha (by omega) hcount u v huv hspan
    (wholeFace C hconnected f) (wholeFace C hconnected g) hfu hfv hgu hgv)

theorem supportActive_index (ha : C.outsideBlock.card=1)
    (j : Fin C.actualBoundary.size) :
    activeOrder C (supportActive C ha j)=C.supportCycleIndex C.actualBoundary j := by
  apply C.ownerCycle.owner_injective
  exact (supportActive_site C ha j).trans (C.supportCycleIndex_label C.actualBoundary j).symm

end
end DiskCovering.N27.Residual.AttachmentBoundary

namespace DiskCovering.N27.Residual.AttachmentDiagram

open Classification UnitDiskVoronoi ActualFaceGeometry FiniteDirectedCycles
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} {b k : ℕ} {C : ActualCompetitor R} {u : Fin k → Fin b}
variable (D : ActualBoundaryDiagram C u)
variable (hconnected : (MixedIncidence.system C).graph.Connected)

section
include hconnected
theorem original_mem (i : Fin (ActiveDiagram.activeSet D).card) :
    (NoChordDiagram.ownerRing D).vertex (ActiveDiagram.embed D i)∈AttachmentBoundary.active C := by
  rw [AttachmentBoundary.active_eq_global C hconnected]
  exact ActiveDiagram.original_mem D i
end

def index (i : Fin (ActiveDiagram.activeSet D).card) : Fin (AttachmentBoundary.active C).card :=
  subsetRank (AttachmentBoundary.active C)
    ((NoChordDiagram.ownerRing D).vertex (ActiveDiagram.embed D i))
    (original_mem D hconnected i)

theorem index_binding (i : Fin (ActiveDiagram.activeSet D).card) :
    AttachmentBoundary.activeOrder C (index D hconnected i)=
      (NoChordDiagram.ownerRing D).vertex (ActiveDiagram.embed D i) :=
  subsetOrder_rank _ _ _

theorem index_bijective : Function.Bijective (index D hconnected) := by
  constructor
  · intro i j he
    apply (ActiveDiagram.embed D).injective
    apply (NoChordDiagram.ownerRing D).vertex.injective
    rw [← index_binding D hconnected,← index_binding D hconnected,he]
  · intro j
    let a := (NoChordDiagram.ownerRing D).vertex.symm (AttachmentBoundary.activeOrder C j)
    have ha : a∈ActiveDiagram.activeSet D := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp only [a,Equiv.apply_symm_apply]
      rw [← AttachmentBoundary.active_eq_global C hconnected]
      exact (AttachmentBoundary.active C).orderEmbOfFin_mem rfl j
    let i := subsetRank (ActiveDiagram.activeSet D) a ha
    refine ⟨i,?_⟩
    apply (AttachmentBoundary.activeOrder C).injective
    rw [index_binding]
    have hi : ActiveDiagram.embed D i=a := subsetOrder_rank _ _ _
    rw [hi]
    exact (NoChordDiagram.ownerRing D).vertex.apply_symm_apply _

def indexEquiv : Fin (ActiveDiagram.activeSet D).card ≃ Fin (AttachmentBoundary.active C).card :=
  Equiv.ofBijective (index D hconnected) (index_bijective D hconnected)

section
include hconnected
theorem activeSet_card : (ActiveDiagram.activeSet D).card=(AttachmentBoundary.active C).card := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (indexEquiv D hconnected)
end

variable (hb : b≤17) (hused : 6≤(Finset.univ.image u).card)

def activeRing : RingRelabel (ActiveDiagram.activeSet D).card (AttachmentBoundary.active C).card :=
  (NoChordDiagram.ownerRing D).onSubset (by have := NoChordDiagram.owner_size D;omega)
    hb (by have := ActiveDiagram.active_ge_six D hused;omega)
    (ActiveDiagram.embed D) (AttachmentBoundary.activeOrder C)
    (indexEquiv D hconnected) (index_binding D hconnected)

theorem activeRing_vertex : (activeRing D hconnected hb hused).vertex=indexEquiv D hconnected :=
  RingRelabel.onSubset_vertex _ _ _ _ _ _ _ _

theorem activeRing_binding (i : Fin (ActiveDiagram.activeSet D).card) :
    AttachmentBoundary.activeOrder C ((activeRing D hconnected hb hused).vertex i)=
      (NoChordDiagram.ownerRing D).vertex (ActiveDiagram.embed D i) := by
  rw [activeRing_vertex]
  exact index_binding D hconnected i

theorem active_owner_binding (i : Fin (ActiveDiagram.activeSet D).card) :
    D.owner (ActiveDiagram.embed D i)=C.ownerCycle.owner
      (AttachmentBoundary.activeOrder C ((activeRing D hconnected hb hused).vertex i)) := by
  rw [activeRing_binding,← NoChordDiagram.owner_binding]

variable (ha : C.outsideBlock.card=1)

theorem support_binding (j : Fin k) :
    AttachmentBoundary.supportActive C ha ((NoChordDiagram.shellRing D).edge j)=
      (activeRing D hconnected hb hused).vertex (ActiveDiagram.support D j) := by
  apply (AttachmentBoundary.activeOrder C).injective
  rw [AttachmentBoundary.supportActive_index,activeRing_binding,ActiveDiagram.support_label,
    NoChordDiagram.support_binding]

def physicalColor (color : Fin (ActiveDiagram.activeSet D).card → Fin k) :
    Fin (AttachmentBoundary.active C).card → Fin C.actualBoundary.size :=
  fun a => (NoChordDiagram.shellRing D).vertex
    (color ((activeRing D hconnected hb hused).edge.symm a))

theorem physicalColor_binding (color : Fin (ActiveDiagram.activeSet D).card → Fin k)
    (i : Fin (ActiveDiagram.activeSet D).card) :
    physicalColor D hconnected hb hused color ((activeRing D hconnected hb hused).edge i)=
      (NoChordDiagram.shellRing D).vertex (color i) := by
  simp only [physicalColor,Equiv.symm_apply_apply]

theorem physicalColor_check (color : Fin (ActiveDiagram.activeSet D).card → Fin k)
    (hc : collarBoundaryCheck (ActiveDiagram.support D) color=true) :
    collarBoundaryCheck (AttachmentBoundary.supportActive C ha)
      (physicalColor D hconnected hb hused color)=true := by
  apply collar_check_relabel (activeRing D hconnected hb hused) (NoChordDiagram.shellRing D)
    (by have := ActiveDiagram.active_ge_six D hused;omega) (by have := D.shell_size;omega)
    (by rw [← activeSet_card D hconnected];have := ActiveDiagram.active_ge_six D hused;omega)
    (by have := C.actualBoundary.size_ge_three;omega)
    (ActiveDiagram.support D) (AttachmentBoundary.supportActive C ha) color
    (physicalColor D hconnected hb hused color)
    (support_binding D hconnected hb hused ha) (physicalColor_binding D hconnected hb hused color) hc

def root : Fin k := (NoChordDiagram.shellRing D).vertex.symm (AttachmentBoundary.outsideRoot C ha)

include hconnected hb hused ha

/-- Full original-label outer faces after one collapse used only in the
finite color equation.  The outside alternative retains its actual X. -/
theorem outer_face (color : Fin (ActiveDiagram.activeSet D).card → Fin k)
    (hc : collarBoundaryCheck (ActiveDiagram.support D) color=true)
    (i : Fin (ActiveDiagram.activeSet D).card) :
    ∃ f : C.Face,
      f.val={D.owner (ActiveDiagram.embed D i),
        D.owner (ActiveDiagram.embed D (finRotate (ActiveDiagram.activeSet D).card i)),
        D.shell (color i)} ∨
      (f.val={D.owner (ActiveDiagram.embed D i),
        D.owner (ActiveDiagram.embed D (finRotate (ActiveDiagram.activeSet D).card i)),
        AttachmentBoundary.outside C ha} ∧ color i=root D ha) := by
  let r := activeRing D hconnected hb hused
  obtain ⟨f,hf⟩ := AttachmentBoundary.checked_outer_face C ha
    (ActiveDiagram.original_owner_bound D hb) (ActiveDiagram.original_support_bound D hused)
    (physicalColor D hconnected hb hused color)
    (physicalColor_check D hconnected hb hused ha color hc) (r.edge i)
  refine ⟨f,?_⟩
  rw [physicalColor_binding] at hf
  rw [active_owner_binding D hconnected hb hused,
    active_owner_binding D hconnected hb hused,NoChordDiagram.shell_binding]
  rcases hf with hS|⟨hX,hroot⟩
  · left
    rcases Sym2.eq_iff.mp (r.pair i) with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · dsimp only [r] at hS h₀ h₁
      rw [← h₁,← h₀] at hS
      exact hS
    · dsimp only [r] at hS h₀ h₁
      rw [← h₀,← h₁] at hS
      exact hS.trans (Finset.insert_comm _ _ _)
  · right
    refine ⟨?_,?_⟩
    · rcases Sym2.eq_iff.mp (r.pair i) with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
      · dsimp only [r] at hX h₀ h₁
        rw [← h₁,← h₀] at hX
        exact hX
      · dsimp only [r] at hX h₀ h₁
        rw [← h₀,← h₁] at hX
        exact hX.trans (Finset.insert_comm _ _ _)
    · apply (NoChordDiagram.shellRing D).vertex.injective
      simpa only [root,Equiv.apply_symm_apply] using hroot

end
end DiskCovering.N27.Residual.AttachmentDiagram
