module

public import DiskCovering.N27.Lower.Residual.NoChordDiagram
public import DiskCovering.N27.Lower.Geometry.FiniteSubsetCycle
public import DiskCovering.N27.Lower.Geometry.FiniteSubsetIndex

@[expose] public section

/-!
# The full actual outer collar in arbitrary diagram coordinates

The active owner set is taken from the actual OI edges.  Its sorted
subcircle is transported through the same owner frame as the rest of the
diagram.  Its support indices are literal finite subset ranks.  A pure
color-boundary gate then recovers every actual OOI face and the complete
OI adjacency relation.  Missing owner labels are retained for the actual
short-chord fillings; no geometric labels are contracted or merged.
-/
namespace DiskCovering.N27.Residual.ActiveDiagram

open Classification UnitDiskVoronoi ActualFaceGeometry FiniteDirectedCycles
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} {b k : ℕ} {C : ActualCompetitor R} {u : Fin k → Fin b}
variable (D : ActualBoundaryDiagram C u)

def activeSet : Finset (Fin b) := Finset.univ.filter
  (fun a => (NoChordDiagram.ownerRing D).vertex a∈MixedIncidence.active C)

def embed : Fin (activeSet D).card ↪o Fin b := subsetOrder (activeSet D)

theorem embed_mem (i : Fin (activeSet D).card) : embed D i∈activeSet D :=
  subsetOrder_mem (activeSet D) i

theorem embed_image : Finset.univ.image (embed D)=activeSet D := subsetOrder_image (activeSet D)

theorem original_mem (i : Fin (activeSet D).card) :
    (NoChordDiagram.ownerRing D).vertex (embed D i)∈MixedIncidence.active C :=
  (Finset.mem_filter.mp (embed_mem D i)).2

def index (i : Fin (activeSet D).card) : Fin (MixedIncidence.active C).card :=
  subsetRank (MixedIncidence.active C) ((NoChordDiagram.ownerRing D).vertex (embed D i))
    (original_mem D i)

theorem index_binding (i : Fin (activeSet D).card) :
    MixedIncidence.activeOrder C (index D i)=(NoChordDiagram.ownerRing D).vertex (embed D i) :=
  subsetOrder_rank _ _ _

theorem index_bijective : Function.Bijective (index D) := by
  constructor
  · intro i j he
    apply (embed D).injective
    apply (NoChordDiagram.ownerRing D).vertex.injective
    rw [← index_binding,← index_binding,he]
  · intro j
    let a := (NoChordDiagram.ownerRing D).vertex.symm (MixedIncidence.activeOrder C j)
    have ha : a∈activeSet D := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp only [a,Equiv.apply_symm_apply]
      exact (MixedIncidence.active C).orderEmbOfFin_mem rfl j
    let i := subsetRank (activeSet D) a ha
    refine ⟨i,?_⟩
    apply (MixedIncidence.activeOrder C).injective
    rw [index_binding]
    have hi : embed D i=a := subsetOrder_rank _ _ _
    rw [hi]
    exact (NoChordDiagram.ownerRing D).vertex.apply_symm_apply _

def indexEquiv : Fin (activeSet D).card ≃ Fin (MixedIncidence.active C).card :=
  Equiv.ofBijective (index D) (index_bijective D)

theorem activeSet_card : (activeSet D).card=(MixedIncidence.active C).card := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (indexEquiv D)

theorem support_mem (j : Fin k) : u j∈activeSet D := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have h := MixedIncidence.supportActive_index C ((NoChordDiagram.shellRing D).edge j)
  rw [NoChordDiagram.support_binding D] at h
  rw [← h]
  exact (MixedIncidence.active C).orderEmbOfFin_mem rfl _

def support (j : Fin k) : Fin (activeSet D).card :=
  subsetRank (activeSet D) (u j) (support_mem D j)

theorem support_label (j : Fin k) : embed D (support D j)=u j := subsetOrder_rank _ _ _

theorem used_le_active : (Finset.univ.image u).card≤(activeSet D).card := by
  apply Finset.card_le_card
  intro a ha
  obtain ⟨j,_hj,rfl⟩ := Finset.mem_image.mp ha
  exact support_mem D j

/-- This characterization has no `a = 0` premise.  It is the exact
physical set needed by global owner-ear theorems. -/
theorem activeSet_iff_nonowner (a : Fin b) : a∈activeSet D ↔
    ∃ v : Fin C.siteCount,v∉C.owners ∧ VoronoiAdjacent C.centers (D.owner a) v := by
  constructor
  · intro ha
    have hm := (Finset.mem_filter.mp ha).2
    obtain ⟨e,_he,he⟩ := Finset.mem_image.mp hm
    refine ⟨e.val.2,e.property.2.1,?_⟩
    have ho : D.owner a=e.val.1 := by
      rw [NoChordDiagram.owner_binding,← he,MixedIncidence.outerIndex_spec]
    rw [ho]
    exact e.property.2.2
  · rintro ⟨v,hv,hav⟩
    let e : MixedIncidence.Edge C := ⟨(D.owner a,v),D.owner_mem a,hv,hav⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩⟩
    apply C.ownerCycle.owner_injective
    rw [MixedIncidence.outerIndex_spec,← NoChordDiagram.owner_binding]

variable (hb : b≤17) (hused : 6≤(Finset.univ.image u).card)

section
include hused
theorem active_ge_six : 6≤(activeSet D).card := le_trans hused (used_le_active D)
end

def activeRing : RingRelabel (activeSet D).card (MixedIncidence.active C).card :=
  (NoChordDiagram.ownerRing D).onSubset (by have := NoChordDiagram.owner_size D; omega)
    hb (by have := active_ge_six D hused; omega) (embed D) (MixedIncidence.activeOrder C)
    (indexEquiv D) (index_binding D)

theorem activeRing_vertex : (activeRing D hb hused).vertex=indexEquiv D :=
  RingRelabel.onSubset_vertex _ _ _ _ _ _ _ _

theorem activeRing_binding (i : Fin (activeSet D).card) :
    MixedIncidence.activeOrder C ((activeRing D hb hused).vertex i)=
      (NoChordDiagram.ownerRing D).vertex (embed D i) := by
  rw [activeRing_vertex]
  exact index_binding D i

theorem active_owner_binding (i : Fin (activeSet D).card) :
    D.owner (embed D i)=C.ownerCycle.owner
      (MixedIncidence.activeOrder C ((activeRing D hb hused).vertex i)) := by
  rw [activeRing_binding,← NoChordDiagram.owner_binding]

theorem support_binding (j : Fin k) :
    MixedIncidence.supportActive C ((NoChordDiagram.shellRing D).edge j)=
      (activeRing D hb hused).vertex (support D j) := by
  apply (MixedIncidence.activeOrder C).injective
  rw [MixedIncidence.supportActive_index,activeRing_binding,support_label,
    NoChordDiagram.support_binding]

def physicalColor (color : Fin (activeSet D).card → Fin k) :
    Fin (MixedIncidence.active C).card → Fin C.actualBoundary.size :=
  fun a => (NoChordDiagram.shellRing D).vertex (color ((activeRing D hb hused).edge.symm a))

theorem physicalColor_binding (color : Fin (activeSet D).card → Fin k)
    (i : Fin (activeSet D).card) :
    physicalColor D hb hused color ((activeRing D hb hused).edge i)=
      (NoChordDiagram.shellRing D).vertex (color i) := by
  simp only [physicalColor,Equiv.symm_apply_apply]

theorem physicalColor_check (color : Fin (activeSet D).card → Fin k)
    (hc : collarBoundaryCheck (support D) color=true) :
    collarBoundaryCheck (MixedIncidence.supportActive C) (physicalColor D hb hused color)=true := by
  apply collar_check_relabel (activeRing D hb hused) (NoChordDiagram.shellRing D)
    (by have := active_ge_six D hused; omega) (by have := D.shell_size; omega)
    (by rw [← activeSet_card D]; have := active_ge_six D hused; omega)
    (by have := C.actualBoundary.size_ge_three; omega)
    (support D) (MixedIncidence.supportActive C) color (physicalColor D hb hused color)
    (support_binding D hb hused) (physicalColor_binding D hb hused color) hc

variable (ha : C.outsideBlock.card=0)

section
include D hb
theorem original_owner_bound : C.ownerCycle.count≤17 := by rw [D.count]; exact hb
end

section
include D hused
theorem original_support_bound : 6≤(OwnerArcFilling.supporters C).card := by
  rw [NoChordDiagram.supporters_card D]
  exact hused
end

include hb hused ha

/-- The actual edge exists before a proposed color table is selected.
This is what a finite outer-family classifier uses to constrain A. -/
theorem active_edge_adj (i : Fin (activeSet D).card) :
    VoronoiAdjacent C.centers (D.owner (embed D i))
      (D.owner (embed D (finRotate (activeSet D).card i))) := by
  let r := activeRing D hb hused
  let f := MixedIncidence.outerFace C ha (original_owner_bound D hb)
    (original_support_bound D hused) (r.edge i)
  have hf := MixedIncidence.outerFace_vertices C ha (original_owner_bound D hb)
    (original_support_bound D hused) (r.edge i)
  rw [active_owner_binding D hb hused,active_owner_binding D hb hused]
  have hne : C.ownerCycle.owner (MixedIncidence.activeOrder C (r.vertex i))≠
      C.ownerCycle.owner (MixedIncidence.activeOrder C (r.vertex
        (finRotate (activeSet D).card i))) := by
    intro he
    have hi := r.vertex.injective ((MixedIncidence.activeOrder C).injective
      (C.ownerCycle.owner_injective he))
    exact FiniteCyclicList.rotate_ne (by have := active_ge_six D hused; omega) i hi.symm
  apply C.face_adjacency f.val ?_ ?_ hne
  · rw [hf]
    rcases Sym2.eq_iff.mp (r.pair i) with ⟨h₀,h₁⟩|⟨h₀,h₁⟩ <;> rw [h₀] <;> simp
  · rw [hf]
    rcases Sym2.eq_iff.mp (r.pair i) with ⟨h₀,h₁⟩|⟨h₀,h₁⟩ <;> rw [h₁] <;> simp

/-- Every edge of the sorted actual active subset has the original OOI
face named by the finite color table. -/
theorem outer_face (color : Fin (activeSet D).card → Fin k)
    (hc : collarBoundaryCheck (support D) color=true) (i : Fin (activeSet D).card) :
    ∃ f : C.Face,f.val={D.owner (embed D i),
      D.owner (embed D (finRotate (activeSet D).card i)),D.shell (color i)} := by
  let r := activeRing D hb hused
  obtain ⟨f,hf⟩ := MixedIncidence.checked_outer_face C ha (original_owner_bound D hb)
    (original_support_bound D hused) (physicalColor D hb hused color)
    (physicalColor_check D hb hused color hc) (r.edge i)
  refine ⟨f,?_⟩
  rw [active_owner_binding D hb hused,active_owner_binding D hb hused,NoChordDiagram.shell_binding]
  rw [physicalColor_binding] at hf
  rcases Sym2.eq_iff.mp (r.pair i) with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · dsimp only [r] at hf h₀ h₁
    rw [← h₁,← h₀] at hf
    exact hf
  · dsimp only [r] at hf h₀ h₁
    rw [← h₀,← h₁] at hf
    exact hf.trans (Finset.insert_comm _ _ _)

theorem active_owner_shell_adj_iff (color : Fin (activeSet D).card → Fin k)
    (hc : collarBoundaryCheck (support D) color=true)
    (a : Fin (activeSet D).card) (j : Fin k) :
    VoronoiAdjacent C.centers (D.owner (embed D a)) (D.shell j) ↔
      collarRelated (support D) color a j := by
  rw [active_owner_binding D hb hused,NoChordDiagram.shell_binding,
    MixedIncidence.checked_owner_shell_adj_iff C ha (original_owner_bound D hb)
      (original_support_bound D hused) (physicalColor D hb hused color)
      (physicalColor_check D hb hused color hc)]
  exact (collar_related_relabel (activeRing D hb hused) (NoChordDiagram.shellRing D)
    (support D) (MixedIncidence.supportActive C) color (physicalColor D hb hused color)
    (support_binding D hb hused) (physicalColor_binding D hb hused color) a j).symm

/-- All OI neighbors, including exclusion of every inactive owner. -/
theorem owner_shell_adj_iff (color : Fin (activeSet D).card → Fin k)
    (hc : collarBoundaryCheck (support D) color=true) (a : Fin b) (j : Fin k) :
    VoronoiAdjacent C.centers (D.owner a) (D.shell j) ↔
      ∃ i : Fin (activeSet D).card,embed D i=a ∧ collarRelated (support D) color i j := by
  constructor
  · intro hadj
    have hm : a∈activeSet D := (activeSet_iff_nonowner D a).mpr
      ⟨D.shell j,by
        rw [NoChordDiagram.shell_binding]
        exact MixedIncidence.shell_not_owner C _,hadj⟩
    let i := subsetRank (activeSet D) a hm
    have hi : embed D i=a := subsetOrder_rank _ _ _
    refine ⟨i,hi,?_⟩
    apply (active_owner_shell_adj_iff D hb hused ha color hc i j).mp
    rw [hi]
    exact hadj
  · rintro ⟨i,hi,hij⟩
    rw [← hi]
    exact (active_owner_shell_adj_iff D hb hused ha color hc i j).mpr hij




end
end DiskCovering.N27.Residual.ActiveDiagram
