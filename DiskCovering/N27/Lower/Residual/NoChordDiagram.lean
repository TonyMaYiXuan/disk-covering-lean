module

public import DiskCovering.N27.Lower.Residual.NoChordOuter
public import DiskCovering.N27.Lower.Classification.Bundle07

@[expose] public section

/-!
# Complete no-chord outer fans in an actual boundary diagram

The two diagram frames may be independently reflected.  Their vertex
and edge permutations remain separate all the way through the finite
color gate.  Both actual face existence and exact OI adjacency are
exported, so central degree tests may consume the same full annulus.
-/
namespace DiskCovering.N27.Lower.Residual.NoChordDiagram

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.N27.Lower.Residual.MixedIncidence
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} {b k : ℕ} {C : ActualCompetitor R} {u : Fin k → Fin b}
variable (D : ActualBoundaryDiagram C u)
include D

theorem owner_size : 14≤b := by rw [← D.count]; exact C.ownerCycle_count_ge_fourteen

def ownerVertex : Fin b ≃ Fin C.ownerCycle.count :=
  D.relabel.owner.trans (finCongr D.count.symm)

def ownerEdge (i : Fin b) : Fin C.ownerCycle.count :=
  Classification.BoundaryLabels.ownerIndex C D.owner_count (D.relabel.frame.anchor i)

theorem owner_pair (i : Fin b) :
    s(ownerVertex D i,ownerVertex D (finRotate b i))=
      s(ownerEdge D i,finRotate C.ownerCycle.count (ownerEdge D i)) := by
  have hn := Classification.BoundaryLabels.ownerIndex_rotate C D.owner_count (D.relabel.frame.anchor i)
  rw [C.ownerNext_eq_rotate] at hn
  change s(Classification.BoundaryLabels.ownerIndex C D.owner_count (D.relabel.owner i),
      Classification.BoundaryLabels.ownerIndex C D.owner_count (D.relabel.owner (finRotate b i)))=
    s(Classification.BoundaryLabels.ownerIndex C D.owner_count (D.relabel.frame.anchor i),
      finRotate C.ownerCycle.count
        (Classification.BoundaryLabels.ownerIndex C D.owner_count (D.relabel.frame.anchor i)))
  rcases D.relabel.owner_edge i with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · rw [h₀,h₁,hn]
  · rw [h₀,h₁,hn,Sym2.eq_swap]

def ownerRing : RingRelabel b C.ownerCycle.count :=
  DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles.RingRelabel.ofEdge (by have := owner_size D; omega) (ownerVertex D) (ownerEdge D) (owner_pair D)

def shellRing : RingRelabel k C.actualBoundary.size where
  vertex := D.relabel.shell.trans (Classification.BoundaryLabels.shellEquiv C D.shell_count)
  edge := D.relabel.edge.trans (Classification.BoundaryLabels.shellEquiv C D.shell_count)
  pair := by
    intro j
    rcases D.relabel.shell_edge j with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · apply Sym2.eq_iff.mpr
      left
      constructor
      · simp only [Equiv.trans_apply,h₀]
      · simpa only [Equiv.trans_apply,h₁] using
          Classification.BoundaryLabels.shellEquiv_rotate C D.shell_count (D.relabel.edge j)
    · apply Sym2.eq_iff.mpr
      right
      constructor
      · simpa only [Equiv.trans_apply,h₀] using
          Classification.BoundaryLabels.shellEquiv_rotate C D.shell_count (D.relabel.edge j)
      · simp only [Equiv.trans_apply,h₁]

theorem owner_binding (i : Fin b) :
    D.owner i=C.ownerCycle.owner ((ownerRing D).vertex i) := by
  rw [D.owner_binding]
  rfl

theorem shell_binding (j : Fin k) :
    D.shell j=C.actualBoundary.vertex ((shellRing D).vertex j) := by
  rw [Classification.ActualBoundaryDiagram.shell,Classification.BoundaryLabels.center_shell]
  rfl

theorem support_binding (j : Fin k) :
    C.supportCycleIndex C.actualBoundary ((shellRing D).edge j)=
      (ownerRing D).vertex (u j) := by
  apply C.ownerCycle.owner_injective
  rw [C.supportCycleIndex_label]
  have h := Classification.BoundaryLabels.support_label C D.owner_count D.shell_count (D.relabel.edge j)
  rw [D.support_binding] at h
  exact h.symm

theorem supporters_card : (DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card=(Finset.univ.image u).card := by
  have h₀ : Finset.univ.image C.actualBoundary.support=
      (Finset.univ.image (C.supportCycleIndex C.actualBoundary)).image C.ownerCycle.owner := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro j _
    exact (C.supportCycleIndex_label C.actualBoundary j).symm
  change (Finset.univ.image C.actualBoundary.support).card=_
  rw [h₀,Finset.card_image_of_injective _ C.ownerCycle.owner_injective]
  exact image_card_relabel (ownerRing D).vertex (shellRing D).edge u
    (C.supportCycleIndex C.actualBoundary) (support_binding D)

def physicalColor (color : Fin b → Fin k) : Fin C.ownerCycle.count → Fin C.actualBoundary.size :=
  fun a => (shellRing D).vertex (color ((ownerRing D).edge.symm a))

theorem physicalColor_binding (color : Fin b → Fin k) (i : Fin b) :
    physicalColor D color ((ownerRing D).edge i)=(shellRing D).vertex (color i) := by
  simp only [physicalColor,Equiv.symm_apply_apply]

theorem physicalColor_check (color : Fin b → Fin k)
    (hc : collarBoundaryCheck u color=true) :
    collarBoundaryCheck (C.supportCycleIndex C.actualBoundary) (physicalColor D color)=true := by
  apply collar_check_relabel (ownerRing D) (shellRing D)
    (by have := owner_size D; omega) (by have := D.shell_size; omega)
    (by have := C.ownerCycle_count_ge_fourteen; omega)
    (by have := C.actualBoundary.size_ge_three; omega)
    u (C.supportCycleIndex C.actualBoundary) color (physicalColor D color)
    (support_binding D) (physicalColor_binding D color) hc

variable (ha : C.outsideBlock.card=0) (hb : b≤17)
variable (hused : 6≤(Finset.univ.image u).card) (hno : NoOwnerChord C)
include ha hb hused hno

/-- The canonical fan in the diagram consists of original actual faces. -/
theorem outer_face (color : Fin b → Fin k) (hc : collarBoundaryCheck u color=true)
    (i : Fin b) : ∃ f : C.Face,
    f.val={D.owner i,D.owner (finRotate b i),D.shell (color i)} := by
  have hcount : 6≤(DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card := by rw [supporters_card D]; exact hused
  have hB : C.ownerCycle.count≤17 := by rw [D.count]; exact hb
  obtain ⟨f,hf⟩ := checked_no_chord_outer_face C ha hB hcount hno (physicalColor D color)
    (physicalColor_check D color hc) ((ownerRing D).edge i)
  refine ⟨f,?_⟩
  rw [owner_binding,owner_binding,shell_binding]
  rw [physicalColor_binding] at hf
  rcases Sym2.eq_iff.mp ((ownerRing D).pair i) with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · simpa only [h₀,h₁] using hf
  · simpa only [h₀,h₁,Finset.insert_comm] using hf

/-- The complete owner-neighbor set of every actual shell point is the
one computed from the original OII supports and the checked OOI colors. -/
theorem owner_shell_adj_iff (color : Fin b → Fin k)
    (hc : collarBoundaryCheck u color=true) (a : Fin b) (j : Fin k) :
    VoronoiAdjacent C.centers (D.owner a) (D.shell j) ↔ collarRelated u color a j := by
  have hcount : 6≤(DiskCovering.N27.Lower.Residual.OwnerArcFilling.supporters C).card := by rw [supporters_card D]; exact hused
  have hB : C.ownerCycle.count≤17 := by rw [D.count]; exact hb
  rw [owner_binding,shell_binding,no_chord_owner_shell_adj_iff C ha hB hcount hno
    (physicalColor D color) (physicalColor_check D color hc)]
  exact (collar_related_relabel (ownerRing D) (shellRing D) u
    (C.supportCycleIndex C.actualBoundary) color (physicalColor D color)
    (support_binding D) (physicalColor_binding D color) a j).symm


end
end DiskCovering.N27.Lower.Residual.NoChordDiagram
